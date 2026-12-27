import Hypercube.Tree

/-! The eight edges from the manuscript. A report is either correct or absent.
Two opposite completions of a partially fixed face suffice to test if its
edge is known. We only need one direction of this test in the lower bound. -/
namespace Hypercube.Matching

open Function
abbrev I4 := Fin 4

def edge (x : Cube I4) : ℕ :=
  if x 1 = x 2 ∧ x 2 = x 3 then (if x 1 then 1 else 0)
  else if x 0 = x 2 ∧ x 2 ≠ x 3 then (if x 0 then 3 else 2)
  else if x 0 = x 3 ∧ x 0 ≠ x 1 then (if x 0 then 5 else 4)
  else if x 0 then 7 else 6

def used : Option Bool → ℕ
  | none => 0
  | some _ => 1

def credit (r : Face I4) : ℕ :=
  if edge (fill r (fun _ => false)) = edge (fill r (fun _ => true)) then 7
  else min 5 (2 * (used (r 0) + used (r 1) + used (r 2) + used (r 3)))

def four (a b c d : Option Bool) : Face I4 := fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def test (r : Face I4) (i : I4) : Prop :=
  r i = none →
    credit (update r i (some false)) + credit (update r i (some true)) ≤
      2 * (credit r + 2)

instance (r : Face I4) (i : I4) : Decidable (test r i) := by unfold test; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem checked : ∀ a b c d : Option Bool, ∀ i : Fin 4, test (four a b c d) i := by
  decide +kernel

theorem step4 : Step 2 (fun r => (credit r : ℚ)) := by
  intro r i hi
  have e : four (r 0) (r 1) (r 2) (r 3) = r := by funext j; fin_cases j <;> rfl
  have v := checked (r 0) (r 1) (r 2) (r 3) i
  rw [e] at v
  dsimp only
  exact_mod_cast v hi

def Correct (t : Tree I4 (Option ℕ)) : Prop :=
  ∀ x, ∀ a, t.eval x = some a → edge x = a

def success (t : Tree I4 (Option ℕ)) : ℚ :=
  avg fun x => if (t.eval x).isSome then 1 else 0

theorem locate (t : Tree I4 (Option ℕ)) (ht : Correct t) :
    7 * success t ≤ 2 * cost t := by
  let pay : Cube I4 → Option ℕ → ℚ := fun _ o => if o.isSome then 7 else 0
  let ok : Cube I4 → Option ℕ → Prop := fun x o => ∀ a, o = some a → edge x = a
  have hleaf : ∀ r o, (∀ x, ok (fill r x) o) →
      condAvg r (fun x => pay x o) ≤ (credit r : ℚ) := by
    intro r o ho
    cases o with
    | none => simp [pay,condAvg]
    | some a =>
      have e := (ho (fun _ => false) a rfl).trans (ho (fun _ => true) a rfl).symm
      simp [pay,condAvg,credit,e]
  have h := global_gain 2 (by norm_num) pay ok _ step4 hleaf t blank ht
  have zero : credit blank = 0 := by decide +kernel
  rw [condAvg_blank, zero, Nat.cast_zero] at h
  have e : gain 2 pay t = fun x => 7 * (if (t.eval x).isSome then (1:ℚ) else 0) -
      2 * (t.queries x : ℚ) := by
    funext x
    simp [gain,pay,mul_ite]
  rw [e,avg_sub,avg_scale,avg_scale] at h
  exact sub_nonpos.mp h

end Hypercube.Matching
