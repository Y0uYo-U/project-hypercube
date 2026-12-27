import Hypercube.Optimum
import Hypercube.ExactData

namespace Hypercube
open Finset Function
namespace Tree
variable {I : Type} [DecidableEq I] {O : Type}

/-- Cache every known answer, discarding unreachable branches. -/
def prune (r : Face I) : Tree I O → Tree I O
  | .leaf b => .leaf b
  | .ask i l t => match r i with
    | some true => t.prune r
    | some false => l.prune r
    | none => .ask i (l.prune (update r i (some false))) (t.prune (update r i (some true)))

theorem prune_avoids (r : Face I) (t : Tree I O) (i : I) (hi : r i ≠ none) :
    (t.prune r).avoids i := by
  induction t generalizing r with
  | leaf => trivial
  | ask j l t il it =>
    cases e : r j with
    | some b =>
      cases b
      · simpa only [prune,e] using il r hi
      · simpa only [prune,e] using it r hi
    | none =>
      have h : i ≠ j := fun h => hi (h ▸ e)
      simp only [prune,e,avoids]
      exact ⟨h,il _ (by rwa [update_of_ne h]),it _ (by rwa [update_of_ne h])⟩

theorem prune_once (r : Face I) (t : Tree I O) : (t.prune r).once := by
  induction t generalizing r with
  | leaf => trivial
  | ask j l t il it =>
    cases e : r j with
    | some b => cases b <;> simp [prune,e,il,it]
    | none =>
      simp only [prune,e,once]
      exact ⟨prune_avoids _ _ _ (by simp), prune_avoids _ _ _ (by simp),il _,it _⟩

theorem prune_ok (r : Face I) (t : Tree I O) (x : Cube I) (h : Mem r x) :
    (t.prune r).eval x = t.eval x ∧ (t.prune r).queries x ≤ t.queries x := by
  induction t generalizing r with
  | leaf b => simp [prune]
  | ask i l t il it =>
    cases e : r i with
    | some b =>
      have he := h i b e
      cases b
      · have hh := il r h
        simp only [prune,e,eval,queries,he,Bool.false_eq_true,if_false]
        exact ⟨hh.1,by omega⟩
      · have hh := it r h
        simp only [prune,e,eval,queries,he,if_true]
        exact ⟨hh.1,by omega⟩
    | none =>
      have he : Mem (update r i (some (x i))) x := by
        intro j b hj
        by_cases hji : j = i
        · subst j; simpa using hj
        · rw [update_of_ne hji] at hj
          exact h _ _ hj
      cases hx : x i
      · rw [hx] at he
        simpa [prune,e,eval,queries,hx] using il _ he
      · rw [hx] at he
        simpa [prune,e,eval,queries,hx] using it _ he

end Tree

open Optimum Tree
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool} {a : ℚ}

theorem clean_optimum (h : IsA f a) :
    ∃ t : Tree I Bool, t.once ∧ t.eval = f ∧ cost t = a := by
  obtain ⟨u,hu,ha⟩ := h.1
  have he (x : Cube I) := prune_ok blank u x (by simp [Mem,blank])
  have ht : (u.prune blank).eval = f := (funext fun x => (he x).1).trans hu
  refine ⟨_,prune_once _ _,ht, le_antisymm ?_ (h.2 _ ht)⟩
  rw [← ha]
  exact avg_mono fun x => by exact_mod_cast (he x).2

theorem exact_data (h : IsA f a) : Nonempty (ExactData f a) := by
  obtain ⟨t,ho,ht,ha⟩ := clean_optimum h
  refine ⟨⟨fun r => a - value f r, ?_, ?_, ?_, t, ho, ht, (cost_once t ho).symm.trans ha⟩⟩
  · simp only [value_eq h,sub_self]
  · intro r i hi
    dsimp only
    linarith [bellman f r i hi]
  · intro r hr
    simp only [stop (f := f) r hr,sub_zero,le_refl]

end Hypercube
