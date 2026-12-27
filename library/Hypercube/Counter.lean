import Hypercube.Switch

namespace Hypercube.Switch
open Tree Function

abbrev Index (k : ℕ) := Bool × (I ⊕ Fin k)
def zero : Tree I Bool := .leaf false

noncomputable def cheap (k : ℕ) : Tree (Index k) Bool :=
  ((zero.maskTree (Fin k)).onBlock false).orNext ((solve.maskTree (Fin k)).onBlock true)

noncomputable def expensive (k : ℕ) : Tree (Index k) Bool :=
  ((solve.maskTree (Fin k)).onBlock true).orNext ((rest.maskTree (Fin k)).onBlock false)

noncomputable def strategy (k : ℕ) : Tree (Index k) Bool :=
  .ask (false,Sum.inl 0) (cheap k) (expensive k)

theorem strategy_once (k : ℕ) : (strategy k).once := by
  have hs : (solve.maskTree (Fin k)).once := mask_once _ _ baseData.clean
  have hz : (zero.maskTree (Fin k)).once := mask_once _ _ (by trivial)
  have hr := Tree.mask_once (Fin k) _ rest_once
  rw [strategy,Tree.once]
  refine ⟨?_,?_,?_,?_⟩
  · apply or_avoids
    · exact block_avoids _ _ _ (mask_avoids _ _ _ (by trivial))
    · exact block_external _ _ (by decide)
  · apply or_avoids
    · exact block_external _ _ (by decide)
    · exact block_avoids _ _ _ (mask_avoids _ _ _ rest_avoids)
  · exact or_once _ _ (block_once _ _ hz) (block_once _ _ hs)
      (blocks_disjoint _ _ (by decide))
  · exact or_once _ _ (block_once _ _ hs) (block_once _ _ hr)
      (blocks_disjoint _ _ (by decide))

theorem solve_correct : solve.eval = gate := baseData.exact

theorem strategy_computes (k : ℕ) : (strategy k).eval = comp either (H k) := by
  funext x
  rw [strategy,Tree.eval,comp,either]
  cases he : x (false,Sum.inl 0)
  · rw [if_neg (by decide),cheap,or_eval,block_eval,block_eval,mask_eval,mask_eval,
      solve_correct]
    have he' : gate (block x false ∘ Sum.inl) = false := by simp [gate,block,he]
    simp only [H,masked,he',zero,Tree.eval]
  · rw [if_pos rfl,expensive,or_eval,block_eval,block_eval,mask_eval,mask_eval,
      solve_correct,Bool.or_comm]
    have he' : gate (block x false ∘ Sum.inl) = payload (block x false ∘ Sum.inl) := by
      simp [gate,block,he]
    simp only [H,masked,he',rest_correct]

theorem saving (k : ℕ) (hk : 1 ≤ k) :
    cost (strategy k) = (3/2:ℚ)*(5/2+k)-1/8 := by
  letI : NeZero k := ⟨by omega⟩
  have hs : solve.expLen = 5/2 := baseData.length
  rw [cost_once _ (strategy_once k),strategy,expLen,cheap,expensive,or_length,or_length]
  simp only [block_len,block_mass,mask_mass,mask_len,Fintype.card_fin,zero,expLen,hs,rest_len]
  ring

/-- Fixed arities two and four. The exhibited tree is cheaper than
the product of the true optima at every positive number of parity bits. -/
theorem counterexample (k : ℕ) (hk : 1 ≤ k) :
    IsA either (3/2) ∧ IsA (H k) (5/2+k) ∧
      (∃ t : Tree (Index k) Bool, t.eval = comp either (H k) ∧
        cost t = (3/2:ℚ)*(5/2+k) - 1/8) ∧
      ¬ IsA (comp either (H k)) ((3/2:ℚ)*(5/2+k)) := by
  obtain ⟨ho,hg⟩ := factors k
  refine ⟨ho,hg,⟨strategy k,strategy_computes k,saving k hk⟩,?_⟩
  intro ha
  have h := ha.2 _ (strategy_computes k)
  rw [saving k hk] at h
  linarith

theorem no_threshold :
    ¬∃ k₀ : ℕ, ∀ k ≥ k₀, IsA (comp either (H k)) ((3/2:ℚ)*(5/2+k)) := by
  rintro ⟨k,h⟩
  exact (counterexample (k+1) (by omega)).2.2.2 (h _ (by omega))

end Hypercube.Switch
