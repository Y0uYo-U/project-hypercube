import Hypercube.Veil

/-! Short residual cells. All one-symbol cells at the same restriction
are decided by the same query, regardless of the size of the alphabet. -/
namespace Hypercube.Veil
open Finset Function
variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [Nonempty X] [DecidableEq X] {f : (I → X) → Y}

def left (P : VariableCut f) (r : I → Option X) (x : I → X) :=
  (P.keep x).filter (fun i => r i = none)

omit [Fintype I] [Fintype X] [Nonempty X] [DecidableEq I] [DecidableEq X] in
theorem forced {r : I → Option X} {i : I} (h : r i ≠ none) (x y : I → X) :
    view r x i = view r y i := by
  cases hi : r i with
  | none => exact (h hi).elim
  | some => simp [view,hi]

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem last_same (P : VariableCut f) (r : I → Option X) (x y : I → X)
    (i j : I) (hx : left P r (view r x) = {i}) (hy : left P r (view r y) = {j}) : i = j := by
  by_contra hn
  let z : I → X := fun k => if k = i then view r x k else view r y k
  have ha : P.keep (view r x) = P.keep z := by
    apply (P.stable _ _ ?_).1
    intro k hk
    by_cases he : k = i
    · simp [z,he]
    have hh : r k ≠ none := by
      intro h
      have hm : k ∈ left P r (view r x) := mem_filter.mpr ⟨hk,h⟩
      simp [hx,he] at hm
    simp [z,he,forced hh x y]
  have hb : P.keep (view r y) = P.keep z := by
    apply (P.stable _ _ ?_).1
    intro k hk
    by_cases he : k = i
    · subst k
      have hh : r i ≠ none := by
        intro h
        have hm : i ∈ left P r (view r y) := mem_filter.mpr ⟨hk,h⟩
        simp [hy,hn] at hm
      simp [z,forced hh y x]
    simp [z,he]
  unfold left at hx hy
  rw [ha] at hx
  rw [hb] at hy
  exact hn (singleton_inj.mp (hx.symm.trans hy))

omit [Fintype I] [Fintype X] [Nonempty X] [DecidableEq I] in
theorem done_at (P : VariableCut f) (r : I → Option X) (x : I → X)
    (hx : left P r (view r x) = ∅) : ∀ y z, f (view r y) = f (view r z) := by
  have he (y : I → X) : f (view r x) = f (view r y) := by
    apply (P.stable _ _ ?_).2
    intro i hi
    apply forced
    intro he
    have hz : i ∈ left P r (view r x) := mem_filter.mpr ⟨hi,he⟩
    simp [hx] at hz
  exact fun y z => (he y).symm.trans (he z)

def short (P : VariableCut f) (r : I → Option X) (x : I → X) : ℚ :=
  if (left P r x).card ≤ 1 then 1 else 0

theorem verify_last (P : VariableCut f) (p : (I → Option X) → ℚ) (a : ℚ)
    (hn : 0 ≤ a) (hp : ∀ v, 0 ≤ p v)
    (hd : ∀ v x, left P v (view v x) = ∅ → 1 ≤ p v)
    (hs : ∀ v i, v i = none → avg (fun x => p (update v i (some x))) ≤ p v + a)
    (r : I → Option X) : cond r (short P r) ≤ p r + a := by
  by_cases h : ∃ x i, left P r (view r x) = {i}
  · obtain ⟨x,i,hx⟩ := h
    have hi : r i = none := (mem_filter.mp (show i ∈ left P r (view r x) by simp [hx])).2
    rw [← avg_split r i hi]
    apply le_trans _ (hs r i hi)
    apply avg_mono
    intro z
    unfold cond
    conv => rhs; rw [← avg_const (X := I → X) (p _)]
    apply avg_mono
    intro y
    unfold short
    split
    · rename_i hy
      apply hd _ y
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; simp at h2
      rw [update_of_ne ne] at h2
      have hz : j ∈ left P r (view (update r i (some z)) y) := mem_filter.mpr ⟨h1,h2⟩
      have he := eq_singleton_iff_unique_mem.mpr
        ⟨hz,fun k hk => card_le_one.mp hy k hk j hz⟩
      rw [after r i hi] at he
      exact ne (last_same P r _ _ i j hx he).symm
    exact hp _
  · unfold cond
    conv => rhs; rw [← avg_const (X := I → X) (p r + a)]
    apply avg_mono
    intro x
    unfold short
    split
    · rename_i hx
      have he : left P r (view r x) = ∅ := by
        by_contra hn
        have hz := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
        obtain ⟨i,hi⟩ := card_eq_one.mp (show (left P r (view r x)).card = 1 by omega)
        exact h ⟨x,i,hi⟩
      exact le_add_of_le_of_nonneg (hd _ _ he) hn
    exact add_nonneg (hp _) hn

end Hypercube.Veil
