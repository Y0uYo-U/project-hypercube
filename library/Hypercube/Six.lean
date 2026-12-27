import Hypercube.Certificate

/-! A six-bit gadget. The residual values on the five possible absolute
biases are 16, 28, 24, 13, 0 in units of 1/16 of a query. The kernel
checks the arithmetic for every restriction and every legal query. -/
namespace Hypercube.Six
open Function
abbrev I := Fin 6

def gate (x : Cube I) : Bool :=
  if x 0 = x 1 ∧ x 1 = x 2 then x 0
  else if x 0 = true ∧ x 1 = false then x 3
  else if x 1 = true ∧ x 2 = false then x 4
  else x 5

def keep (x : Cube I) : Finset I :=
  if x 0 = x 1 ∧ x 1 = x 2 then {0,1,2}
  else if x 0 = true ∧ x 1 = false then {0,1,3}
  else if x 1 = true ∧ x 2 = false then {1,2,4}
  else {2,0,5}

def six {α : Type} (a b c d e f : α) : I → α := fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem eta6 {α : Type} (x : I → α) : six (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  funext i; fin_cases i <;> rfl


/-- Twice the conditional probability of a one. -/
def digit : Option Bool → ℕ
  | none => 1
  | some false => 0
  | some true => 2

def used : Option Bool → ℕ
  | none => 0
  | some _ => 1

def count (r : Face I) : ℕ :=
  used (r 0) + used (r 1) + used (r 2) + used (r 3) + used (r 4) + used (r 5)

/-- Positive probability in eighths. Four disjoint events suffice:
all heads one, or a specified descent and its payload one. -/
def pos (r : Face I) : ℕ :=
  let a := digit (r 0)
  let b := digit (r 1)
  let c := digit (r 2)
  a*b*c + a*(2-b)*digit (r 3) + b*(2-c)*digit (r 4) + c*(2-a)*digit (r 5)

/-- Normalized progress in units of 1/52. -/
def credit (r : Face I) : ℕ :=
  match count r with
  | 0 => 0
  | 1 => 16
  | _ => match pos r with
    | 1 | 7 => 39
    | 2 | 6 => 28
    | 3 | 5 => 24
    | 4 => 36
    | _ => 52

def Test (r : Face I) : Prop :=
  pos r ≤ 8 ∧ 13 * pos r ≤ 52 + credit r ∧ 52 ≤ 13 * pos r + credit r ∧
    ∀ i : I, r i = none →
      pos (update r i (some false)) + pos (update r i (some true)) = 2 * pos r ∧
      credit (update r i (some false)) + credit (update r i (some true)) ≤
        2 * (credit r + 16)

instance (r : Face I) : Decidable (Test r) := by unfold Test; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ a b c d e f : Option Bool, Test (six a b c d e f) := by
  decide +kernel

theorem valid (r : Face I) : Test r := by
  exact eta6 r ▸ table (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

theorem ends : ∀ a b c d e f : Bool,
    pos (full (six a b c d e f)) = if gate (six a b c d e f) then 8 else 0 := by
  decide +kernel

def bias (r : Face I) : ℚ := (pos r : ℚ) / 4 - 1
def pot (r : Face I) : ℚ := (credit r : ℚ) / 52

def certificate : Certificate gate (4/13) where
  m := bias
  p := pot
  rate_nonneg := by norm_num
  m_blank := by rw [bias,show pos blank = 4 by decide +kernel]; norm_num
  p_blank := by rw [pot,show credit blank = 0 by decide +kernel]; norm_num
  m_full := by
    intro x
    have h := ends (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [eta6] at h
    rw [bias,h]
    cases gate x <;> norm_num [sign]
  bound := by
    intro r
    have h : (pos r : ℚ) ≤ 8 := by exact_mod_cast (valid r).1
    rw [bias,abs_le]
    constructor <;> linarith [show (0:ℚ) ≤ pos r from Nat.cast_nonneg _]
  dom := by
    intro r
    have u : 13*(pos r : ℚ) ≤ 52 + credit r := by exact_mod_cast (valid r).2.1
    have v : (52 : ℚ) ≤ 13 * pos r + credit r := by exact_mod_cast (valid r).2.2.1
    rw [bias,pot,abs_le]
    constructor <;> linarith
  fair := by
    intro r i h
    have eq : (pos (update r i (some false)) : ℚ) + pos (update r i (some true)) =
        2 * pos r := by exact_mod_cast ((valid r).2.2.2 i h).1
    unfold bias
    linarith
  step := by
    intro r i h
    have he : (credit (update r i (some false)) : ℚ) + credit (update r i (some true)) ≤
        2 * ((credit r : ℚ) + 16) := by exact_mod_cast ((valid r).2.2.2 i h).2
    unfold pot
    linarith

end Hypercube.Six
