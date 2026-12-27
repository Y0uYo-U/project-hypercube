import Hypercube.SoftLaw

/-! Distribution-valued reports. At a partial input the report need not
be determined. A query moves a nonnegative mass from 'unknown' to a
uniform observation in expectation. -/
namespace Hypercube
open Function Finset

variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    [DecidableEq Y] [DecidableEq Z] {a b : ℚ}

structure Soft (I X Y : Type) [DecidableEq I] [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : (I → X) → Y) (a : ℚ) where
  report : (I → Option X) → Law (Option Y)
  p : (I → Option X) → ℚ
  zp : 0 ≤ a
  empty : report (fun _ => none) = Law.point none
  full : ∀ x, report (fun i => some (x i)) = Law.point (some (f x))
  initial : p (fun _ => none) = 0
  dom : ∀ r, (report r).E seen ≤ p r
  step : ∀ r i, r i = none →
    avg (fun x => p (update r i (some x))) ≤ p r + a
  reveal : ∀ r i, r i = none → ∃ q : ℚ, 0 ≤ q ∧
    ∀ F : Option Y → ℚ, avg (fun x => (report (update r i (some x))).E F) =
      (report r).E F + q * (avg (fun y => F (some y)) - F none)

def Flow.soft {f : (I → X) → Y} (A : Flow I X Y f a) : Soft I X Y f a where
  report r := Law.point (A.emit r)
  p := A.p
  zp := A.zp
  empty := by rw [A.empty]
  full x := by rw [A.full]
  initial := A.initial
  dom r := by rw [Law.E_point]; exact A.dom _
  step := A.step
  reveal r i hi := by
    obtain ⟨q,hq,_,he⟩ := A.reveal r i hi
    exact ⟨q,hq,fun F => by simpa only [Law.E_point] using he F⟩

namespace Soft
variable [Fintype J] [Nonempty J] {g : (I → Cube J) → Y}

def certificate (B : Soft I (Cube J) Y g a) (π : Y → Bool)
    (hπ : avg (fun y => sign (π y)) = 0) :
    Certificate (ReadWord.function g π) a where
  m := ReadWord.lift fun r => (B.report r).E (ReadWord.reward π)
  p := ReadWord.lift B.p
  rate_nonneg := B.zp
  m_blank := by rw [ReadWord.lift_blank,B.empty,Law.E_point]; rfl
  p_blank := by rw [ReadWord.lift_blank,B.initial]
  m_full x := by rw [ReadWord.lift_full,B.full,Law.E_point]; rfl
  bound r := by
    apply avg_abs_const
    intro x
    apply (Law.abs _ _).trans
    let L := B.report (ReadWord.mask r (fill r x))
    rw [← L.const 1]
    apply Law.mono
    intro y
    apply (ReadWord.reward_bdd π _).trans
    unfold seen
    split <;> norm_num
  dom r := by
    apply avg_abs
    intro x
    exact (Law.abs _ _).trans ((Law.mono _ (ReadWord.reward_bdd π)).trans (B.dom _))
  fair := by
    apply ReadWord.fair
    intro r i hi
    obtain ⟨q,_,hq⟩ := B.reveal r i hi
    simpa only [ReadWord.reward,hπ,sub_zero,mul_zero,add_zero] using hq (ReadWord.reward π)
  step := ReadWord.step B.zp B.step

end Soft
end Hypercube
