import Hypercube.Scan

namespace Hypercube
open Finset Function Tree
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {g : Cube I → Bool} {c : ℚ}

def mean (g : Cube I → Bool) (r : Face I) := condAvg r (fun x => sign (g x))

theorem masked_mean (g : Cube I → Bool) (r : Face (I ⊕ J)) :
    |mean (masked g) r| = |mean g (r ∘ Sum.inl)| * |mean xorAll (r ∘ Sum.inr)| := by
  unfold mean
  rw [fubini]
  have h (x : Cube I) : condAvg (r ∘ Sum.inr)
      (fun y => sign (masked g (Sum.elim x y))) =
        (-condAvg (r ∘ Sum.inr) (fun y => sign (xorAll y))) * sign (g x) := by
    change avg (fun y => sign (xor (g x) (xorAll (fill (r ∘ Sum.inr) y)))) = _
    simp only [sign_xor,avg_scale,condAvg]
    ring
  simp only [h]
  simp only [condAvg,avg_scale,abs_mul,abs_neg]
  exact mul_comm _ _

theorem mask_mean_zero (g : Cube I → Bool) (r : Face (I ⊕ J))
    (hn : ¬ (univ : Finset J) ⊆ fixed (r ∘ Sum.inr)) :
    mean (masked g) r = 0 := by
  apply abs_eq_zero.mp
  have hz : mean xorAll (r ∘ Sum.inr) = 0 := xor_unseen _ hn
  rw [masked_mean,hz,abs_zero,mul_zero]

theorem masked_fair [Nonempty J] (g : Cube I → Bool) :
    avg (fun x : Cube (I ⊕ J) => sign (masked g x)) = 0 := by
  apply mask_mean_zero g blank
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  intro h
  have hx := (fixed_iff ..).mp (h (mem_univ j))
  contradiction

/-- Ungated progress is measured in raw cost units. Below it is
augmented by one unit for each revealed parity coordinate. -/
structure Profile (g : Cube I → Bool) (c : ℚ) where
  p : Face I → ℚ
  pos : 0 < c
  zero : p blank = 0
  nonneg : ∀ r, 0 ≤ p r
  step : Step 1 p
  t : Tree I Bool
  clean : t.once
  exact : t.eval = g
  length : t.expLen = c

namespace Profile

variable (P : Profile g c)

def total (r : Face (I ⊕ J)) :=
  P.p (r ∘ Sum.inl) + ((fixed (r ∘ Sum.inr)).card : ℚ)

omit [Fintype I] [DecidableEq J] in
theorem total_blank : P.total (blank : Face (I ⊕ J)) = 0 := by
  change P.p blank + ((fixed (blank : Face J)).card : ℚ) = 0
  simp [P.zero]

omit [Fintype I] in
theorem total_step : Step 1 (P.total (J := J)) := by
  rintro r (i|j) h
  · simp only [total,left_left,left_right]
    linarith [P.step (r ∘ Sum.inl) i h]
  · simp only [total,right_left,right_right,fixed_card (r ∘ Sum.inr) j h,
      Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

def Enough (k : ℕ) : Prop :=
  ∀ r : Face I, |mean g r| * (c+k) ≤ P.p r + k

include P in
omit [Fintype I] in
theorem positive (J : Type) [Fintype J] : 0 < c + (Fintype.card J : ℚ) := by
  exact add_pos_of_pos_of_nonneg P.pos (Nat.cast_nonneg _)

theorem paid (h : P.Enough (Fintype.card J)) (r : Face (I ⊕ J)) :
    |mean (masked g) r| * (c + (Fintype.card J : ℚ)) ≤ P.total r := by
  by_cases hs : (univ : Finset J) ⊆ fixed (r ∘ Sum.inr)
  · have he := Subset.antisymm (subset_univ _) hs
    have hm : |mean (masked g) r| ≤ |mean g (r ∘ Sum.inl)| := by
      rw [masked_mean]
      exact mul_le_of_le_one_right (abs_nonneg _) (mean_bound _ _)
    rw [total,he,card_univ]
    exact (mul_le_mul_of_nonneg_right hm (P.positive J).le).trans (h _)
  · rw [mask_mean_zero _ _ hs,abs_zero,zero_mul]
    exact add_nonneg (P.nonneg _) (Nat.cast_nonneg _)

noncomputable def cert (h : P.Enough (Fintype.card J)) :
    Certificate (masked g : Cube (I ⊕ J) → Bool) (1 / (c + Fintype.card J)) where
  m := mean (masked g)
  p r := P.total r / (c + Fintype.card J)
  rate_nonneg := div_nonneg (by norm_num) (P.positive J).le
  m_blank := by
    have he := P.paid h blank
    rw [P.total_blank] at he
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left he (P.positive J)) (abs_nonneg _))
  p_blank := by rw [P.total_blank,zero_div]
  m_full x := by simp [mean,condAvg]
  bound r := mean_bound _ _
  dom r := (le_div_iff₀ (P.positive J)).mpr (P.paid h r)
  fair r i hi := cond_split r i hi _
  step r i hi := by
    have he := div_le_div_of_nonneg_right (P.total_step r i hi) (P.positive J).le
    rw [add_div,mul_div_assoc,add_div] at he
    exact he

noncomputable def sharp (h : P.Enough (Fintype.card J)) :
    Sharp (masked g : Cube (I ⊕ J) → Bool) (c + Fintype.card J) where
  low := P.cert h
  positive := P.positive J
  tree := P.t.maskTree J
  computes := by
    funext x
    rw [Tree.mask_eval,P.exact]
  value := by
    rw [cost_once _ (Tree.mask_once _ _ P.clean),Tree.mask_len,P.length]

theorem powers (h : P.Enough (Fintype.card J)) (t : ℕ) :
    IsA (power (masked g : Cube (I ⊕ J) → Bool) t) ((c + Fintype.card J)^t) ∧
    ∀ u : Tree (Fin (Fintype.card (I ⊕ J)^t)) Bool,
      (c + (Fintype.card J : ℚ))^t *
        (1-2*err (power (masked g : Cube (I ⊕ J) → Bool) t) u) ≤ cost u := by
  let A := (P.sharp h).powered (Tree.mask_once _ _ P.clean) t
  exact ⟨A.exact_cost,A.lower⟩

end Profile
end Hypercube
