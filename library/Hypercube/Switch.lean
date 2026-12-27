import Hypercube.ExactData
import Hypercube.JoinTree

namespace Hypercube.Switch
open Tree Function

/-! Both factors in the conjectured multiplicative identity are
certified optima. The inner selector never depends on k. -/

def either (x : Cube Bool) := x false || x true
def orSolve : Tree Bool Bool := .ask false (useBit true) (.leaf true)

def orP (r : Face Bool) : ℚ :=
  if r false = some true ∨ r true = some true ∨
     (r false = some false ∧ r true = some false) then 3/2
  else if r false = none ∧ r true = none then 0 else 1/2

def orData : ExactData either (3/2) where
  p := orP
  zero := by simp [orP,blank]
  step r i hi := by
    have h : ∀ a b : Option Bool, ∀ i : Bool, let u : Face Bool := fun j => if j then b else a;
        u i = none → orP (update u i (some false)) + orP (update u i (some true)) ≤
          2*(orP u + 1) := by decide +kernel
    have he : (fun j : Bool => if j then r true else r false) = r := by
      funext b; cases b <;> rfl
    have hf := h (r false) (r true) i
    dsimp only at hf
    rw [he] at hf
    exact hf (by cases i <;> exact hi)
  done r h := by
    have hb : ∀ a b : Option Bool, let u : Face Bool := fun j => if j then b else a;
        either (fill u (fun _ => false)) = either (fill u (fun _ => true)) → 3/2 ≤ orP u := by
      decide +kernel
    have he : (fun j : Bool => if j then r true else r false) = r := by
      funext b; cases b <;> rfl
    have hf := hb (r false) (r true)
    dsimp only at hf
    rw [he] at hf
    exact hf (h _ _)
  t := orSolve
  clean := by simp [orSolve,once,useBit,avoids]
  exact := by
    funext x
    cases ha : x false <;> cases hb : x true <;>
      simp [orSolve,useBit,Tree.eval,either,ha,hb]
  length := by norm_num [orSolve,expLen,useBit]

abbrev I := Fin 4
def payload (x : Cube I) := xor (x 1) (xor (x 2) (x 3))
def gate (x : Cube I) := x 0 && payload x

def rest : Tree I Bool := (Tree.leaf false).scan [1,2,3]
def solve : Tree I Bool := .ask 0 (.leaf false) rest

theorem rest_correct (x : Cube I) : rest.eval x = payload x := by
  simp [rest,scan_eval,xorList,Tree.eval,payload]

theorem rest_once : rest.once := by
  apply scan_once
  · trivial
  · decide +kernel
  · simp [avoids]

theorem rest_avoids : rest.avoids 0 := scan_avoids _ _ _ (by trivial) (by decide)
theorem rest_len : rest.expLen = 3 := by norm_num [rest,scan_length,expLen]

/-- Twice the optimal remaining cost. -/
def remaining (r : Face I) : ℕ :=
  let q := 3 - (Matching.used (r 1) + Matching.used (r 2) + Matching.used (r 3))
  match r 0 with
  | some false => 0
  | some true => 2*q
  | none => if q = 0 then (if payload (fill r (fun _ => false)) then 2 else 0) else 2+q

def test (r : Face I) : Prop :=
  ((∀ a b c d : Bool,
     gate (fill r (Matching.input a b c d)) = gate (fill r (fun _ => false))) →
       remaining r = 0) ∧
  ∀ i : I, r i = none →
    2*remaining r ≤ 4+remaining (update r i (some false))+remaining (update r i (some true))

instance (r : Face I) : Decidable (test r) := by unfold test; infer_instance

set_option maxHeartbeats 3000000 in
theorem finite : ∀ a b c d : Option Bool, test (Matching.four a b c d) := by
  decide +kernel

theorem valid (r : Face I) : test r := by
  have he : Matching.four (r 0) (r 1) (r 2) (r 3) = r := by funext i; fin_cases i <;> rfl
  exact he ▸ finite (r 0) (r 1) (r 2) (r 3)

def baseData : ExactData gate (5/2) where
  p r := 5/2 - (remaining r : ℚ)/2
  zero := by rw [show remaining blank = 5 by decide +kernel]; norm_num
  step r i hi := by
    have h : 2*(remaining r : ℚ) ≤ 4 + remaining (update r i (some false)) +
        remaining (update r i (some true)) := by exact_mod_cast (valid r).2 i hi
    dsimp only; linarith
  done r h := by
    rw [(valid r).1 (fun _ _ _ _ => h _ _)]
    norm_num
  t := solve
  clean := by
    rw [solve,once]
    exact ⟨trivial,rest_avoids,trivial,rest_once⟩
  exact := by
    funext x
    cases h : x 0 <;> simp [solve,Tree.eval,gate,h,rest_correct]
  length := by norm_num [solve,expLen,rest_len]

noncomputable def H (k : ℕ) : Cube (I ⊕ Fin k) → Bool := masked gate

theorem factors (k : ℕ) : IsA either (3/2) ∧ IsA (H k) (5/2+k) := by
  have h := (baseData.mask (Fin k)).isA
  rw [Fintype.card_fin] at h
  exact ⟨orData.isA,h⟩

end Hypercube.Switch
