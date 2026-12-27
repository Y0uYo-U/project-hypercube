import Hypercube.VariableCut

/-! A stopping rule for completing the uncovered inputs with short faces.
The order is arbitrary, but it must be fixed before looking at the input. -/
namespace Hypercube.StopAt
open Finset

variable {I : Type} [DecidableEq I]

def takeTo (h : I → Bool) : List I → ℕ → Finset I
  | [], _ => ∅
  | _::_, 0 => ∅
  | i::l, m+1 => insert i (takeTo h l (if h i then m else m+1))

def red (h : I → Bool) (s : Finset I) := s.filter fun i => h i

theorem inside (h : I → Bool) (l : List I) (m : ℕ) :
    takeTo h l m ⊆ l.toFinset := by
  induction l generalizing m with
  | nil => simp [takeTo]
  | cons i l ih =>
    cases m with
    | zero => simp [takeTo]
    | succ n =>
      rw [takeTo,List.toFinset_cons]
      exact Finset.insert_subset_insert i (ih _)

theorem count (h : I → Bool) (l : List I) (hl : l.Nodup) (m : ℕ) :
    (red h (takeTo h l m)).card ≤ m ∧
      ((red h (takeTo h l m)).card = m ∨ takeTo h l m = l.toFinset) := by
  induction l generalizing m with
  | nil => simp [takeTo,red]
  | cons i l ih =>
    cases m with
    | zero => simp [takeTo,red]
    | succ m =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      have hn (n : ℕ) : i ∉ red h (takeTo h l n) := by
        intro h'
        exact hi (List.mem_toFinset.mp (inside h l n (mem_filter.mp h').1))
      rw [takeTo,List.toFinset_cons]
      by_cases hc : h i
      · rw [if_pos hc,show red h (insert i (takeTo h l m)) =
          insert i (red h (takeTo h l m)) by simp [red,filter_insert,hc],
          card_insert_of_notMem (hn m)]
        obtain ⟨h₁,h₂⟩ := ih hl m
        exact ⟨Nat.succ_le_succ h₁,h₂.imp (fun e => congrArg Nat.succ e)
          (fun e => congrArg (insert i) e)⟩
      · rw [if_neg hc,show red h (insert i (takeTo h l (m+1))) =
            red h (takeTo h l (m+1)) by simp [red,filter_insert,hc]]
        obtain ⟨h₁,h₂⟩ := ih hl (m+1)
        exact ⟨h₁,h₂.imp_right (fun e => congrArg (insert i) e)⟩

theorem stable (h g : I → Bool) (l : List I) (m : ℕ)
    (ha : ∀ i ∈ takeTo h l m, h i = g i) :
    takeTo h l m = takeTo g l m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [takeTo] at ha
      rw [takeTo,takeTo,← ha i (mem_insert_self ..)]
      exact congrArg (insert i) (ih _ (fun j hj => ha j (mem_insert_of_mem hj)))

end Hypercube.StopAt
