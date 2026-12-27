import Hypercube.Savings

/-! A fixed inner function and every outer arity. The quantifier on the
mask length can move across *all* outer functions. If the property fails,
a single fixed disjunction witnesses failure for all positive lengths. -/

namespace Hypercube.Abstain
open Function Finset Tree Disjoin Optimum
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Cube J → Bool} {c : ℚ}

theorem exact_mask (ha : IsA g c) (k : ℕ) :
    IsA (masked g : Cube (J ⊕ Fin k) → Bool) (c+k) := by
  obtain ⟨d⟩ := exact_data ha
  simpa using (d.mask (Fin k)).isA

noncomputable def mask_only (g : Cube J → Bool) (k : ℕ) (hk : 0 < k) :
    Certificate (masked g : Cube (J ⊕ Fin k) → Bool) (1/k) where
  m := mean (masked g)
  p r := ((fixed (r ∘ Sum.inr)).card : ℚ) / k
  rate_nonneg := by positivity
  m_blank := by
    letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
    exact masked_fair g
  p_blank := by
    change ((fixed (blank : Face (Fin k))).card : ℚ) / k = 0
    simp
  m_full x := by simp [mean,condAvg]
  bound r := mean_bound _ _
  dom r := by
    by_cases hs : (univ : Finset (Fin k)) ⊆ fixed (r ∘ Sum.inr)
    · rw [Subset.antisymm (subset_univ _) hs,card_univ,Fintype.card_fin,div_self (by positivity)]
      exact mean_bound _ _
    · rw [mask_mean_zero _ _ hs,abs_zero]
      positivity
  fair r i hi := cond_split r i hi _
  step := by
    rintro r (i|j) h
    · simp only [left_right]
      linarith [show (0:ℚ) ≤ 1/k by positivity]
    · simp only [right_right,fixed_card (r ∘ Sum.inr) j h,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

theorem free (ha : IsA g 0) (k : ℕ) (hk : 0 < k) (f : Cube I → Bool) :
    IsA (comp f (masked g : Cube (J ⊕ Fin k) → Bool)) (value f blank * (0+k)) := by
  have he := exact_mask ha k
  rw [zero_add] at he ⊢
  obtain ⟨v,hv,hc⟩ := he.1
  let B : Sharp (masked g : Cube (J ⊕ Fin k) → Bool) (k : ℚ) :=
    ⟨mask_only g k hk,by positivity,v,hv,hc⟩
  exact B.any_outer (attained f)

def multiplies (g : Cube J → Bool) (k : ℕ) (f : Cube I → Bool) : Prop :=
  IsA (comp f (masked g : Cube (J ⊕ Fin k) → Bool))
    (value f blank * value (masked g : Cube (J ⊕ Fin k) → Bool) blank)

def uniform (g : Cube J → Bool) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (I : Type) [Fintype I] [DecidableEq I] (f : Cube I → Bool),
    multiplies g k f

def pointwise (g : Cube J → Bool) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : Cube I → Bool),
    ∃ k₀ : ℕ, ∀ k ≥ k₀, multiplies g k f

theorem eventually (ha : IsA g c) (h : fairPrice g c) : uniform g := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card (Cube J) : ℚ) * c)
  refine ⟨n+1,?_⟩
  intro k hk I _ _ f
  rw [multiplies,value_eq (exact_mask ha k)]
  have hc : 0 ≤ c := (value_eq ha) ▸ nonneg g blank
  rcases hc.eq_or_lt with h0|hp
  · subst c; exact free ha k (by omega) f
  · apply all_outer ha hp h k _ f
    have hv : (n:ℚ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
    linarith

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem gap {a b : ℚ} (hb : 0 ≤ b) (h : b < a) :
    ∃ n : ℕ, b < (1 - zeroProb n) * a := by
  have hp : 0 < a := hb.trans_lt h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr h) hp) (show (1/2:ℚ) < 1 by norm_num)
  refine ⟨n,?_⟩
  unfold zeroProb
  linarith [(lt_div_iff₀ hp).mp hn]

theorem obstruction (ha : IsA g c) (h : ¬fairPrice g c) :
    ∃ n : ℕ, ∀ k : ℕ, 1 ≤ k →
        value (comp (disj : Cube (Unit ⊕ Fin n) → Bool)
          (masked g : Cube (J ⊕ Fin k) → Bool)) blank <
        value (disj : Cube (Unit ⊕ Fin n) → Bool) blank *
          value (masked g : Cube (J ⊕ Fin k) → Bool) blank := by
  unfold fairPrice at h
  push Not at h
  obtain ⟨t,ht,he⟩ := h
  have hh : 0 ≤ cost t := by
    rw [← avg_const (X := Cube J) 0]
    exact avg_mono fun _ => Nat.cast_nonneg _
  obtain ⟨n,hn⟩ := gap hh he
  obtain ⟨v,hv,hc⟩ := ha.1
  refine ⟨n,?_⟩
  intro k hk
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨u,hu,hle⟩ := witness (Fin n) (Fin k) t v (by rwa [hv])
  rw [hv] at hu
  rw [hc,Fintype.card_fin,Fintype.card_fin] at hle
  rw [value_eq (Disjoin.exact_cost _),value_eq (exact_mask ha k)]
  apply lt_of_le_of_lt ((attained _).2 _ hu)
  apply lt_of_le_of_lt hle
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Nat.add_comm]
  unfold zeroProb at *
  rw [pow_succ]
  linarith

theorem necessary (ha : IsA g c) (h : pointwise g) : fairPrice g c := by
  by_contra hf
  obtain ⟨n,hn⟩ := obstruction ha hf
  obtain ⟨k,hk⟩ := h (Unit ⊕ Fin n) disj
  exact (hn (k+1) (by omega)).ne (value_eq (hk (k+1) (by omega)))

theorem criterion (g : Cube J → Bool) :
    (fairPrice g (value g blank) ↔ uniform g) ∧
    (uniform g ↔ pointwise g) := by
  have go (h : uniform g) : pointwise g := by
    obtain ⟨k,hk⟩ := h
    intro I _ _ f
    exact ⟨k,fun n hn => hk n hn I f⟩
  have up := eventually (attained g)
  have down := necessary (attained g)
  exact ⟨⟨up,fun h => down (go h)⟩,⟨go,fun h => up (down h)⟩⟩

end Hypercube.Abstain
