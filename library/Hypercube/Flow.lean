import Hypercube.Locate

/-! Exact one-step accounting for a finite alphabet. A query emitting a
new symbol has a uniform symbol conditional on that emission, even when
the emission probability is small. -/
namespace Hypercube
open Function Finset

variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
variable {a b : ℚ}

def seen (u : Option X) : ℚ := if u.isSome then 1 else 0

omit [Fintype X] [Nonempty X] in
@[simp] theorem seen_none : seen (none : Option X) = 0 := rfl
omit [Fintype X] [Nonempty X] in
@[simp] theorem seen_some (x : X) : seen (some x) = 1 := rfl

omit [Nonempty X] in
theorem avg_add (f g : X → ℚ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

omit [Nonempty X] [Nonempty Y] in
theorem avg_equiv (e : X ≃ Y) (f : Y → ℚ) :
    avg (fun x => f (e x)) = avg f := by
  rw [avg,avg,e.sum_comp f,Fintype.card_congr e]

/-- For every test function, the step is the mixture of staying put and
moving from the unknown state to a fresh uniform known value. -/
def Reveal (u : Option Y) (w : X → Option Y) (q : ℚ) : Prop :=
  0 ≤ q ∧ (u ≠ none → q = 0) ∧
    ∀ F : Option Y → ℚ, avg (fun x => F (w x)) =
      F u + q * (avg (fun y => F (some y)) - F none)

structure Flow (I X Y : Type) [DecidableEq I] [Fintype X] [Fintype Y]
    (f : (I → X) → Y) (a : ℚ) where
  emit : (I → Option X) → Option Y
  p : (I → Option X) → ℚ
  zp : 0 ≤ a
  empty : emit (fun _ => none) = none
  full : ∀ x, emit (fun i => some (x i)) = some (f x)
  initial : p (fun _ => none) = 0
  dom : ∀ r, seen (emit r) ≤ p r
  step : ∀ r i, r i = none →
    avg (fun x => p (update r i (some x))) ≤ p r + a
  reveal : ∀ r i, r i = none →
    ∃ q, Reveal (emit r) (fun x => emit (update r i (some x))) q

def compW (f : (I → Y) → Z) (g : (J → X) → Y) (x : I × J → X) : Z :=
  f (fun i => g (block x i))

namespace Flow

variable {f : (I → Y) → Z} {g : (J → X) → Y} (A : Flow I Y Z f a) (B : Flow J X Y g b)

def status (r : I × J → Option X) (i : I) : Option Y := B.emit (block r i)
def debt (r : I × J → Option X) : ℚ :=
  ∑ i, (B.p (block r i) - seen (B.status r i))

omit [Fintype I] [Nonempty X] [Nonempty Y] in
theorem status_update (r : I × J → Option X) (i : I) (j : J) (x : X) :
    B.status (update r (i,j) (some x)) =
      update (B.status r) i (B.emit (update (block r i) j (some x))) := by
  funext k
  by_cases hk : k = i
  · subst k; rw [status,block_self,update_self]
  · rw [status,block_other r hk,update_of_ne hk]; rfl

omit [Nonempty X] [Nonempty Y] in
theorem debt_update (r : I × J → Option X) (i : I) (j : J) (x : X) :
    B.debt (update r (i,j) (some x)) =
      B.debt r - (B.p (block r i) - seen (B.status r i)) +
      (B.p (update (block r i) j (some x)) - seen (B.emit (update (block r i) j (some x)))) := by
  unfold debt status
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _
    (fun l => B.p (block r l) - seen (B.emit (block r l))) (mem_univ i), block_self]
  rw [add_sub_cancel_right]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro l hl
  rw [block_other r (mem_erase.mp hl).1]

theorem debt_step (r : I × J → Option X) (i : I) (j : J) (h : r (i,j) = none)
    {q : ℚ} (hq : Reveal (B.status r i)
      (fun x => B.emit (update (block r i) j (some x))) q) :
    avg (fun x => B.debt (update r (i,j) (some x))) ≤ B.debt r + b - q := by
  have he := hq.2.2 seen
  simp only [seen_some,seen_none,avg_const,sub_zero,mul_one] at he
  simp only [debt_update]
  rw [avg_add,avg_const,avg_sub,he]
  linarith [B.step (block r i) j h]

omit [Fintype I] [Nonempty X] [Nonempty Y] in
theorem chain (r : I → Option Y) (i : I) (w : X → Option Y) (q : ℚ)
    (hq : Reveal (r i) w q) :
    (avg (fun x => A.p (update r i (w x))) ≤ A.p r + a*q) ∧
    (∃ d, Reveal (A.emit r) (fun x => A.emit (update r i (w x))) d) := by
  have hp (G : (I → Option Y) → ℚ) :
      avg (fun x => G (update r i (w x))) =
        G r + q * (avg (fun y => G (update r i (some y))) - G (update r i none)) := by
    simpa only [update_eq_self] using hq.2.2 (fun s => G (update r i s))
  by_cases hr : r i = none
  · have he : update r i none = r := by
      have h := update_eq_self i r
      rw [hr] at h
      exact h
    constructor
    · rw [hp, he]
      nlinarith [mul_le_mul_of_nonneg_left (A.step r i hr) hq.1]
    · obtain ⟨d,hd⟩ := A.reveal r i hr
      refine ⟨q*d,mul_nonneg hq.1 hd.1,fun h => by rw [hd.2.1 h,mul_zero],?_⟩
      intro F
      rw [hp (fun t => F (A.emit t)),he,hd.2.2 F]
      ring
  · have hz := hq.2.1 hr
    constructor
    · rw [hp,hz]; simp
    · refine ⟨0,le_refl _,fun _ => rfl,?_⟩
      intro F
      rw [hp (fun t => F (A.emit t)),hz]; ring

def compose : Flow (I × J) X Z (compW f g) (a*b) where
  emit r := A.emit (B.status r)
  p r := A.p (B.status r) + a*B.debt r
  zp := mul_nonneg A.zp B.zp
  empty := by
    have he : B.status (fun _ : I × J => none) = fun _ => none := funext fun _ => B.empty
    rw [he,A.empty]
  full x := by
    have he : B.status (fun i => some (x i)) = fun i => some (g (block x i)) :=
      funext fun _ => B.full _
    rw [he,A.full]; rfl
  initial := by
    have he : B.status (fun _ : I × J => none) = fun _ => none := funext fun _ => B.empty
    have hz : B.debt (fun _ : I × J => none) = 0 := by
      unfold debt
      rw [he]
      apply sum_eq_zero
      intro i _
      exact sub_eq_zero.mpr B.initial
    rw [he,A.initial,hz]; ring
  dom r := (A.dom _).trans (le_add_of_nonneg_right (mul_nonneg A.zp
    (sum_nonneg (fun _ _ => sub_nonneg.mpr (B.dom _)))))
  step := by
    rintro r ⟨i,j⟩ h
    obtain ⟨q,hq⟩ := B.reveal (block r i) j h
    have hl := (A.chain (B.status r) i _ q hq).1
    have hd := mul_le_mul_of_nonneg_left (B.debt_step r i j h hq) A.zp
    simp only [status_update,avg_add,avg_scale]
    linarith
  reveal := by
    rintro r ⟨i,j⟩ h
    obtain ⟨q,hq⟩ := B.reveal (block r i) j h
    simp only [status_update]
    exact (A.chain (B.status r) i _ q hq).2

end Flow
end Hypercube
