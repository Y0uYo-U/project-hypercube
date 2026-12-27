import Hypercube.Preview
namespace Hypercube.Preview
open Function Finset Optimum
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {S : ℝ → Prop} {C : ℝ → ℝ}

def place (r : Face I) : I → ℝ := fun i => (center (r i) : ℝ)

omit [Fintype I] [DecidableEq I] in
theorem confirmed_place (r : Face I) : confirmed (place r) = r := by
  funext i
  rcases h : r i with _|(_|_) <;> norm_num [confirmed,place,center,sign,h]

omit [Fintype I] in
theorem place_insert (r : Face I) (i : I) (b : Bool) :
    place (update r i (some b)) = update (place r) i (if b then 1 else -1) := by
  funext j
  by_cases hj : j = i
  · subst j; cases b <;> norm_num [place,center,sign]
  · simp [place,hj]

theorem rest_again (r : Face I) (i : I) (b : Bool) (hi : r i = some b) (l t : Tree I Bool) :
    rest r (.ask i l t) = 1 + rest r (if b then t else l) := by
  have he (x : Cube I) : fill r x i = b := by simp [fill,hi]
  have hz := avg_sub (fun x => ((Tree.ask i l t).queries (fill r x) : ℚ)) (fun _ => 1)
  rw [avg_const] at hz
  unfold rest condAvg
  cases b <;> simp only [Tree.queries,he,Bool.false_eq_true,if_false,if_true,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at hz ⊢ <;> linarith

theorem from_tree (h0 : C 0 = 0) (h1 : C 1 = 1) (hs : S 1)
    {f : Cube I → Bool} (t : Tree I Bool) (r : Face I) (h : solves f r t) :
    ∃ c, Expense f S C (place r) c ∧ c ≤ spent (place r) + (rest r t : ℝ) := by
  induction t generalizing r with
  | leaf b =>
    have he : mono f (confirmed (place r)) := by
      rw [confirmed_place]
      exact fun x y => (h x).symm.trans (h y)
    refine ⟨_,.stop _ he,?_⟩
    rw [ratio]
    simp only [queries,Tree.queries,sum_const_zero,Nat.cast_zero,zero_div,Rat.cast_zero,add_zero]
    apply le_of_eq; apply sum_congr rfl
    intro i _
    rcases hx : r i with _|(_|_) <;> norm_num [place,center,sign,hx,h0,h1]
  | ask i l t ih it =>
    cases hi : r i with
    | some b =>
      have hh : solves f r (if b then t else l) := by
        intro x
        have h1 := h x
        rw [Tree.eval,show fill r x i = b by simp [fill,hi]] at h1
        cases b <;> exact h1
      rw [rest_again _ _ b hi]
      cases b
      · obtain ⟨c,hc,hb⟩ := ih r hh
        refine ⟨c,hc,?_⟩
        simp only [Rat.cast_add,Rat.cast_one,Bool.false_eq_true,if_false]; linarith
      · obtain ⟨c,hc,hb⟩ := it r hh
        refine ⟨c,hc,?_⟩
        simp only [Rat.cast_add,Rat.cast_one,if_true]; linarith
    | none =>
      have hh (b : Bool) : solves f (update r i (some b)) (if b then t else l) := by
        intro x
        have h1 := h (update x i b)
        rw [← fill_update r x i hi,Tree.eval,
          show fill (update r i (some b)) x i = b by simp [fill]] at h1
        cases b <;> exact h1
      obtain ⟨a,ha,hl⟩ := ih _ (hh false)
      obtain ⟨b,hb,hr⟩ := it _ (hh true)
      have hz : place r i = 0 := by simp [place,hi,center]
      simp only [place_insert,Bool.false_eq_true,if_false,if_true] at ha hb hl hr
      refine ⟨_,.ask _ i 1 (1/2) _ _ (by norm_num [hz]) le_rfl hs
        (by norm_num) (by norm_num) (by norm_num [hz]) ha hb,?_⟩
      rw [rest_ask _ _ hi]
      rw [spent_change] at hl hr
      norm_num [hz] at hl hr
      push_cast
      linarith

theorem available (f : Cube I → Bool) (h0 : C 0 = 0) (h1 : C 1 = 1) (hs : S 1) :
    ∃ c, free f S C c ∧ c ≤ (value f blank : ℝ) := by
  obtain ⟨c,hc,hv⟩ := from_tree h0 h1 hs _ _ (correct f blank)
  refine ⟨c,?_,?_⟩
  · have hx : place (blank : Face I) = fun _ => 0 := by funext j; simp [place,blank,center]
    rw [hx] at hc
    exact hc
  · change c ≤ spent (place blank) + (value f blank : ℝ) at hv
    simpa [spent,place,blank,center] using hv

theorem is_minimum (f : Cube I → Bool) (h0 : C 0 = 0) (h1 : C 1 = 1)
    (hs : S 1) (h : noGain f S C) :
    free f S C (value f blank) ∧ noGain f S C := by
  obtain ⟨c,hc,hv⟩ := available f h0 h1 hs
  exact ⟨le_antisymm hv (h _ hc) ▸ hc,h⟩

end
end Hypercube.Preview
