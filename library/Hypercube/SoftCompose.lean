import Hypercube.SoftProduct

namespace Hypercube.Soft
open Function Finset

variable {I J X Y Z : Type}
  [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  [DecidableEq Y] [DecidableEq Z] {a b : ℚ}
  {f : (I → Y) → Z} {g : (J → X) → Y} (A : Soft I Y Z f a) (B : Soft J X Y g b)

omit [Fintype I] [Nonempty Z] [Nonempty Y] [DecidableEq Y] in
theorem replace_le (i : I) (v : I → Option Y) :
    replaceAvg A.p i v ≤ a := by
  have h := A.step (update v i none) i (update_self ..)
  simp only [update_idem] at h
  unfold replaceAvg
  linarith

omit [Nonempty Y] [Nonempty Z] [DecidableEq Y] in
theorem replace_report (i : I) (R : Law (I → Option Y)) :
    ∃ d : ℚ, 0 ≤ d ∧ ∀ F : Option Z → ℚ,
      R.E (replaceAvg (fun u => (A.report u).E F) i) =
      d * (avg (fun z => F (some z)) - F none) := by
  have h (v : I → Option Y) := A.reveal (update v i none) i (update_self ..)
  choose p hp he using h
  refine ⟨R.E p,?_,?_⟩
  · rw [← R.const 0]
    exact R.mono hp
  intro F
  have hh (v : I → Option Y) :
      replaceAvg (fun u => (A.report u).E F) i v =
      p v * (avg (fun z => F (some z)) - F none) := by
    have hh := he v F
    simp only [update_idem] at hh
    unfold replaceAvg
    linarith
  rw [← Law.mul]
  exact congrArg R.E (funext hh)

def compose : Soft (I × J) X Z (compW f g) (a*b) where
  report r := (B.state r).mix A.report
  p r := (B.state r).E A.p + a * B.debt r
  zp := mul_nonneg A.zp B.zp
  empty := by
    apply Law.one_point
    intro F
    have he : B.status (fun _ : I × J => none) = fun _ => Law.point none :=
      funext fun _ => B.empty
    rw [Law.E_mix,state,he,Law.pi_point (fun _ => none),A.empty,Law.E_point]
  full x := by
    apply Law.one_point
    intro F
    have he : B.status (fun i => some (x i)) = fun i => Law.point (some (g (block x i))) :=
      funext fun i => B.full (block x i)
    rw [Law.E_mix,state,he,Law.pi_point (fun i => some (g (block x i))),A.full,Law.E_point]
    rfl
  initial := by
    have he : B.status (fun _ : I × J => none) = fun _ => Law.point none :=
      funext fun _ => B.empty
    have hz : B.debt (fun _ : I × J => none) = 0 := by
      unfold debt
      rw [he]
      apply sum_eq_zero
      intro i _
      rw [Law.E_point]
      exact sub_eq_zero.mpr B.initial
    rw [hz,mul_zero,add_zero,state,he,Law.pi_point (fun _ => none),A.initial]
  dom r := by
    rw [Law.E_mix]
    apply ((B.state r).mono A.dom).trans
    exact le_add_of_nonneg_right (mul_nonneg A.zp
      (sum_nonneg (fun _ _ => sub_nonneg.mpr (B.dom _))))
  step := by
    rintro r ⟨i,j⟩ hi
    obtain ⟨q,hq,hd,he⟩ := B.update_all r i j hi
    rw [avg_add,avg_scale,he]
    have hb : (B.state r).E (replaceAvg A.p i) ≤ a := by
      conv => rhs; rw [← (B.state r).const a]
      exact (B.state r).mono (A.replace_le i)
    linarith only [mul_le_mul_of_nonneg_left hd A.zp,mul_le_mul_of_nonneg_left hb hq]
  reveal := by
    rintro r ⟨i,j⟩ hi
    obtain ⟨q,hq,_,he⟩ := B.update_all r i j hi
    obtain ⟨d,hd,h⟩ := A.replace_report i (B.state r)
    refine ⟨q*d,mul_nonneg hq hd,fun F => ?_⟩
    simp only [Law.E_mix]
    rw [he,h,mul_assoc]

end Hypercube.Soft
