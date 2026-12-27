import Hypercube.Parameters

namespace Hypercube.M

/-- The partition at an intermediate level carries only a search
certificate. No assumption of Boolean hardness for its dummy label. -/
theorem locate_level {F : ℕ} (hf : 2^400000 ≤ F) (h : ℕ) :
    ∃ (f : Cube (Fin (n F h)) → Bool) (P : Cuts f (d h)), Nonempty (Locator P (rate h)) := by
  induction h with
  | zero =>
    have he : n F 0 = base := by simp [n,limit]
    rw [he]
    letI : NeZero base := ⟨pos.ne'⟩
    have hm : d 0 = Fintype.card (Fin base) := by simp [d]
    rw [hm]
    have hr : rate 0 = 1 / (Fintype.card (Fin base) : ℚ) := by simp [rate]
    rw [hr]
    exact ⟨_,points (Fin base),⟨pointLocator (Fin base)⟩⟩
  | succ h ih =>
    obtain ⟨f,P,⟨L⟩⟩ := ih
    obtain ⟨A,_⟩ := admits hf h P
    let e : Matching.I4 × (Fin (n F h) ⊕ Fin (data F h)) ≃ Fin (n F (h+1)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Matching.I4,card_layer])
    rw [d_succ,← rate_succ]
    exact ⟨_, (Matching.cuts.compose A.cuts).renameBy e,
      ⟨(Matching.locator.compose A.cuts (A.certificate L)).renameBy e⟩⟩

theorem boolean_level {F : ℕ} (hf : 2^400000 ≤ F) (h : ℕ) :
    ∃ f : Cube (Fin (N F h)) → Bool, Nonempty (Cuts f (D h)) ∧
      Nonempty (Certificate f (rate h)) := by
  obtain ⟨f,P,⟨L⟩⟩ := locate_level hf h
  obtain ⟨A,_⟩ := admits hf h P
  let e : (Fin (n F h) ⊕ Fin (data F h)) ≃ Fin (N F h) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,card_final])
  exact ⟨_, ⟨A.cuts.renameBy e⟩,⟨(A.certificate L).renameBy e⟩⟩

theorem scalar_bound (h : ℕ) (x y : ℚ) (hy : y ≤ rate h * x) :
    price h * y ≤ x := by
  have hs := mul_le_mul_of_nonneg_left hy (price_pos h).le
  rwa [← mul_assoc,price_rate,one_mul] at hs

/-- The strengthened lower bound at precisely the manuscript width
and dimension, simultaneously for deterministic and randomized trees. -/
theorem uniform_hard (h : ℕ) :
    ∃ f : Cube (Fin (N (2^400000) h)) → Bool,
      Balanced f ∧ Nonempty (Partition f (D h)) ∧
      (∀ t : Tree (Fin (N (2^400000) h)) Bool,
        price h * (1 - 2 * err f t) ≤ cost t) ∧
      (∀ r : RandomTree (Fin (N (2^400000) h)),
        price h * (1 - 2 * r.err f) ≤ r.cost) := by
  obtain ⟨f,⟨P⟩,⟨C⟩⟩ := boolean_level (le_refl _) h
  exact ⟨f,C.balanced,⟨P.partition⟩,fun t => scalar_bound h _ _ (C.deterministic t),
    fun r => scalar_bound h _ _ (C.randomized r)⟩

end Hypercube.M
