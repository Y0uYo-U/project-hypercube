import Hypercube.Mask

namespace Hypercube.Equal
open Function Tree

def triple {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | _ => c

theorem eta3 {α : Type} (r : Fin 3 → α) : triple (r 0) (r 1) (r 2) = r := by
  funext j; fin_cases j <;> rfl

def gate (x : Cube (Fin 3)) := decide (x 0 = x 1 ∧ x 1 = x 2)

def solve : Tree (Fin 3) Bool :=
  .ask 0 (.ask 1 (.ask 2 (.leaf true) (.leaf false)) (.leaf false))
    (.ask 1 (.leaf false) (useBit 2))

theorem solve_works : solve.eval = gate := by
  have h : ∀ a b c : Bool, solve.eval (triple a b c) = gate (triple a b c) := by
    decide +kernel
  funext x
  have he := h (x 0) (x 1) (x 2)
  rwa [eta3] at he

/-- Numerator of the probability of equality, over eight. -/
def prob8 (r : Face (Fin 3)) :=
  let x := Six.digit (r 0)
  let y := Six.digit (r 1)
  let z := Six.digit (r 2)
  x*y*z + (2-x)*(2-y)*(2-z)

/-- Twice the cost already paid, computed by the optimal residual
cost formula, not by the length of an arbitrary path. -/
def paid2 (r : Face (Fin 3)) :=
  if prob8 r = 0 ∨ prob8 r = 8 then 5
  else if prob8 r = 4 then 3
  else if r 0 = none ∧ r 1 = none ∧ r 2 = none then 0 else 2

def Valid (r : Face (Fin 3)) : Prop :=
  prob8 r ≤ 8 ∧ ((2 ≤ prob8 r ∧ prob8 r ≤ 6) ∨ 5 ≤ paid2 r) ∧
    ∀ i : Fin 3, r i = none →
      prob8 (update r i (some false)) + prob8 (update r i (some true)) = 2*prob8 r ∧
      paid2 (update r i (some false)) + paid2 (update r i (some true)) ≤ 2*(paid2 r+2)

instance (r : Face (Fin 3)) : Decidable (Valid r) := by unfold Valid; infer_instance

theorem valid (r : Face (Fin 3)) : Valid r := by
  have h : ∀ a b c : Option Bool, Valid (triple a b c) := by decide +kernel
  exact eta3 r ▸ h (r 0) (r 1) (r 2)

def bias (r : Face (Fin 3)) : ℚ := (prob8 r : ℚ)/4-1

theorem bias_mean (r : Face (Fin 3)) : mean gate r = bias r := by
  have hm : Harmonic bias := by
    intro s i hi
    have h : (prob8 (update s i (some false)) : ℚ) + prob8 (update s i (some true)) =
        2*prob8 s := by exact_mod_cast ((valid s).2.2 i hi).1
    unfold bias; linarith
  have ht : ∀ a b c : Bool, prob8 (full (triple a b c)) =
      if gate (triple a b c) then 8 else 0 := by decide +kernel
  have he (x : Cube (Fin 3)) : bias (full x) = sign (gate x) := by
    have h := ht (x 0) (x 1) (x 2)
    rw [eta3] at h
    rw [bias,h]
    cases gate x <;> norm_num [sign]
  simpa only [he] using harmonic_avg bias hm r

def profile : Profile gate (5/2) where
  p r := (paid2 r : ℚ)/2
  pos := by norm_num
  zero := by rw [show paid2 blank = 0 by decide +kernel]; norm_num
  nonneg r := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  step r i hi := by
    have h : (paid2 (update r i (some false)) : ℚ) + paid2 (update r i (some true)) ≤
        2*(paid2 r+2) := by exact_mod_cast ((valid r).2.2 i hi).2
    dsimp only; linarith
  t := solve
  clean := by simp [solve,useBit,Tree.once,Tree.avoids]
  exact := solve_works
  length := by norm_num [solve,useBit,expLen]

theorem enough (k : ℕ) (hk : 3 ≤ k) : profile.Enough k := by
  intro r
  have hk' : (3:ℚ) ≤ k := by exact_mod_cast hk
  rcases (valid r).2.1 with ⟨hl,hu⟩ | he
  · have hl' : (2:ℚ) ≤ prob8 r := by exact_mod_cast hl
    have hu' : (prob8 r : ℚ) ≤ 6 := by exact_mod_cast hu
    have hm : |mean gate r| ≤ 1/2 := by
      rw [bias_mean,bias,abs_le]
      constructor <;> linarith
    have hv := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℚ) ≤ 5/2 + k)
    linarith [profile.nonneg r]
  · have hc : (5:ℚ)/2 ≤ profile.p r := by
      exact div_le_div_of_nonneg_right (show (5:ℚ) ≤ paid2 r by exact_mod_cast he) (by norm_num)
    have hm : |mean gate r| ≤ 1 := mean_bound _ _
    have hv := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℚ) ≤ 5/2 + k)
    linarith

noncomputable def H (k : ℕ) : Cube (Fin 3 ⊕ Fin k) → Bool := masked gate

noncomputable def sharp (k : ℕ) (hk : 3 ≤ k) : Sharp (H k) (k+5/2) := by
  rw [add_comm]
  have he : Sharp (H k) (5/2 + (Fintype.card (Fin k) : ℚ)) :=
    profile.sharp (by rw [Fintype.card_fin]; exact enough k hk)
  rwa [Fintype.card_fin] at he

/-- The special gate in Question 8.1. One k works at all depths, and
in addition the average-error lower bound is sharp under mixing. -/
theorem all_depths (k : ℕ) (hk : 3 ≤ k) (h : ℕ) :
    IsA (H k) (k+5/2) ∧
    IsA (power (H k) h) ((k+5/2)^h) ∧
    ∀ u : Tree (Fin (Fintype.card (Fin 3 ⊕ Fin k)^h)) Bool,
      ((k:ℚ)+5/2)^h * (1-2*err (power (H k) h) u) ≤ cost u := by
  have he := profile.powers (J := Fin k) (by rw [Fintype.card_fin]; exact enough k hk) h
  rw [Fintype.card_fin,add_comm (5/2:ℚ)] at he
  exact ⟨(sharp k hk).exact_cost,he⟩

end Hypercube.Equal
