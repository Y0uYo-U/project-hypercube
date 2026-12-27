import Hypercube.Measures
import Mathlib.Data.Nat.Find

namespace Hypercube
open Function Finset
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}
namespace Optimum
def solves (f : Cube I → Bool) (r : Face I) (t : Tree I Bool) :=
  ∀ x, t.eval (fill r x) = f (fill r x)

def mono (f : Cube I → Bool) (r : Face I) :=
  ∀ x y, f (fill r x) = f (fill r y)

def queries (r : Face I) (t : Tree I Bool) := ∑ x, t.queries (fill r x)
def rest (r : Face I) (t : Tree I Bool) := condAvg r (fun x => (t.queries x : ℚ))

theorem ratio (r : Face I) (t : Tree I Bool) :
    rest r t = (queries r t : ℚ)/Fintype.card (Cube I) := by
  simp [rest,condAvg,avg,queries]

omit [Fintype I] in
theorem forks {r : Face I} {i : I} (hi : r i = none) (l t : Tree I Bool)
    (hl : solves f (update r i (some false)) l)
    (ht : solves f (update r i (some true)) t) :
    solves f r (.ask i l t) := by
  intro x
  have E (b : Bool) (hb : x i = b) :
      fill (update r i (some b)) x = fill r x := by
    rw [fill_update r x i hi, ← hb, update_eq_self]
  cases h : x i
  · have hh := hl x; rw [E _ h] at hh
    simp [Tree.eval,show fill r x i = false by simp [fill,hi,h],hh]
  · have hh := ht x; rw [E _ h] at hh
    simp [Tree.eval,show fill r x i = true by simp [fill,hi,h],hh]

theorem rest_ask (r : Face I) (i : I) (hi : r i = none) (l t : Tree I Bool) :
    rest r (.ask i l t) =
      1+(rest (update r i (some false)) l + rest (update r i (some true)) t)/2 := by
  have h := cond_split r i hi (fun x => ((Tree.ask i l t).queries x : ℚ))
  have E (b : Bool) : rest (update r i (some b)) (.ask i l t) =
      1 + rest (update r i (some b)) (if b then t else l) := by
    have he (x : Cube I) : fill (update r i (some b)) x i = b := by simp [fill]
    have hz := avg_sub (fun x => ((Tree.ask i l t).queries (fill (update r i (some b)) x) : ℚ))
      (fun _ => 1)
    rw [avg_const] at hz
    unfold rest condAvg
    cases b <;> simp only [Tree.queries,he,Bool.false_eq_true,if_false,if_true,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at hz ⊢ <;> linarith
  change rest (update r i (some false)) (.ask i l t) +
    rest (update r i (some true)) (.ask i l t) = 2*rest r (.ask i l t) at h
  rw [E,E] at h
  simp only [Bool.false_eq_true,if_false,if_true] at h
  linarith

theorem possible (f : Cube I → Bool) (r : Face I) :
    ∃ t, solves f r t := by
  by_cases h : ∃ i, r i = none
  · obtain ⟨i,hi⟩ := h
    have lt (b : Bool) : (univ.filter fun j => update r i (some b) j = none).card <
        (univ.filter fun j => r j = none).card := by
      apply card_lt_card
      constructor
      · intro j hj
        by_cases e : j = i
        · subst j; simp at hj
        · simpa [e] using hj
      · intro hx
        have he := hx (show i ∈ univ.filter fun j => r j = none by simp [hi])
        simp at he
    obtain ⟨l,hl⟩ := possible f (update r i (some false))
    obtain ⟨t,ht⟩ := possible f (update r i (some true))
    exact ⟨_,forks hi l t hl ht⟩
  · have hv (x : Cube I) : fill r x = fill r (fun _ => false) := by
      funext i
      cases hi : r i
      · exact (h ⟨i,hi⟩).elim
      · simp [fill,hi]
    exact ⟨.leaf (f (fill r (fun _ => false))), fun x => congrArg f (hv x).symm⟩
termination_by (univ.filter fun i => r i = none).card
decreasing_by all_goals exact lt _

theorem best (f : Cube I → Bool) (r : Face I) :
    ∃ t, solves f r t ∧ ∀ u, solves f r u → rest r t ≤ rest r u := by
  classical
  have h : ∃ n : ℕ, ∃ t, solves f r t ∧ queries r t = n := by
    obtain ⟨t,ht⟩ := possible f r
    exact ⟨_,t,ht,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec h
  refine ⟨t,ht,fun u hu => ?_⟩
  rw [ratio, ratio, he]
  have hle : Nat.find h ≤ queries r u := Nat.find_min' h ⟨u,hu,rfl⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

noncomputable def tree (f : Cube I → Bool) (r : Face I) := Classical.choose (best f r)
noncomputable def value (f : Cube I → Bool) (r : Face I) := rest r (tree f r)

theorem correct (f : Cube I → Bool) (r : Face I) : solves f r (tree f r) :=
  (Classical.choose_spec (best f r)).1

theorem lower (r : Face I) (t : Tree I Bool) (h : solves f r t) : value f r ≤ rest r t :=
  (Classical.choose_spec (best f r)).2 _ h

theorem attained (f : Cube I → Bool) : IsA f (value f blank) := by
  refine ⟨⟨tree f blank,funext (correct f blank),rfl⟩,?_⟩
  intro t ht
  exact lower blank t (fun x => congrFun ht x)

theorem value_eq {c : ℚ} (h : IsA f c) : value f blank = c := by
  obtain ⟨t,ht,hv⟩ := h.1
  exact le_antisymm (hv ▸ (attained f).2 t ht) (h.2 _ (funext (correct f blank)))

theorem nonneg (f : Cube I → Bool) (r : Face I) : 0 ≤ value f r := by
  rw [value,ratio]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem stop (r : Face I) (h : mono f r) : value f r = 0 := by
  have hu := lower (f := f) r (.leaf (f (fill r (fun _ => false))))
    (fun x => h _ x)
  rw [ratio] at hu
  simp only [queries,Tree.queries,sum_const_zero,Nat.cast_zero,zero_div] at hu
  exact le_antisymm hu (nonneg _ _)

theorem bellman (f : Cube I → Bool) (r : Face I) (i : I) (hi : r i = none) :
    value f r ≤ 1+(value f (update r i (some false))+value f (update r i (some true)))/2 := by
  have hu := lower r _ (forks hi _ _ (correct f _) (correct f _))
  rwa [rest_ask _ _ hi] at hu

end Optimum
end Hypercube
