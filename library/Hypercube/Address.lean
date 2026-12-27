import Hypercube.Parity
import Mathlib.Data.Finset.Sum

namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D b : ℕ} {a : ℚ} {f : Cube I → Bool} {P : Cuts f D}

omit [Fintype I] in
theorem Cuts.agree_cell (P : Cuts f D) (x y : Cube I)
    (h : ∀ i ∈ P.keep x, x i = y i) : P.cell x = P.cell y := by
  refine (P.cell_eq x y ?_).1
  intro i z he
  unfold cell at he
  split at he
  · rename_i hi; exact (h i hi).symm.trans (Option.some.inj he)
  · contradiction

/-- The data addresses can overlap. Only small sets of data queries
are required to cover at most half as many entire addresses. -/
structure Addresses (P : Cuts f D) (J : Type) [DecidableEq J] (b : ℕ) (a : ℚ) where
  bits : Face I → Finset J
  size : ∀ c, (bits c).card = b
  sparse : ∀ Q : Finset J, a * Q.card < 1 →
    2 * (P.partition.cells.filter fun c => bits c ⊆ Q).card ≤ Q.card

namespace Addresses

variable (A : Addresses P J b a)

noncomputable def output (x : Cube (I ⊕ J)) : Bool :=
  addressParity (A.bits (P.cell (x ∘ Sum.inl))) (x ∘ Sum.inr)

noncomputable def cuts : Cuts A.output (D+b) where
  keep x := (P.keep (x ∘ Sum.inl)).disjSum (A.bits (P.cell (x ∘ Sum.inl)))
  size x := by rw [card_disjSum,P.size,A.size]
  stable x y h := by
    have h1 (i : I) (hi : i ∈ P.keep (x ∘ Sum.inl)) :
        (x ∘ Sum.inl) i = (y ∘ Sum.inl) i := h (Sum.inl i) (inl_mem_disjSum.mpr hi)
    have he := P.agree_cell _ _ h1
    constructor
    · rw [he,(P.stable _ _ h1).1]
    · unfold output
      rw [← he]
      exact address_same _ _ _ (fun j hj => h (Sum.inr j) (inr_mem_disjSum.mpr hj))

def listOf (Q : Finset J) : Finset (Face I) :=
  P.partition.cells.filter fun c => A.bits c ⊆ Q

theorem bias (r : Face (I ⊕ J)) :
    |condAvg r (fun x => sign (A.output x))| ≤
      massOf P (A.listOf (fixed (r ∘ Sum.inr))) (r ∘ Sum.inl) := by
  rw [fubini,massOf]
  apply avg_abs
  intro x
  let u := fill (r ∘ Sum.inl) x
  change |condAvg (r ∘ Sum.inr) (fun y =>
    sign (addressParity (A.bits (P.cell u)) y))| ≤
    if P.cell u ∈ A.listOf (fixed (r ∘ Sum.inr)) then 1 else 0
  split
  · exact mean_bound _ (addressParity _)
  · rename_i hn
    have hs : ¬ A.bits (P.cell u) ⊆ fixed (r ∘ Sum.inr) := by
      intro h
      exact hn (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ u),h⟩)
    rw [address_zero _ _ hs,abs_zero]

variable (L : Locator P a)

def progress (L : Locator P a) (r : Face (I ⊕ J)) : ℚ :=
  L.p (r ∘ Sum.inl) + a * (fixed (r ∘ Sum.inr)).card

theorem paid (r : Face (I ⊕ J)) :
    |condAvg r (fun x => sign (A.output x))| ≤ progress L r := by
  let Q := fixed (r ∘ Sum.inr)
  by_cases h : a * Q.card < 1
  · have hc : 2 * ((A.listOf Q).card : ℚ) ≤ Q.card := by
      exact_mod_cast A.sparse Q h
    have hc' := mul_le_mul_of_nonneg_left hc L.rate_nonneg
    apply (A.bias r).trans
    apply (verify L _ _).trans
    unfold progress
    change L.p (r ∘ Sum.inl) + 2*a*(A.listOf Q).card ≤ L.p (r ∘ Sum.inl) + a*Q.card
    linarith
  · exact (mean_bound r A.output).trans ((not_lt.mp h).trans
      (le_add_of_nonneg_left (L.nonneg (r ∘ Sum.inl))))

omit [Fintype I] [DecidableEq J] in
theorem start : progress (J := J) L blank = 0 := by
  change L.p blank + a * (fixed (blank : Face J)).card = 0
  simp [L.start]

omit [Fintype I] in
theorem step : Step a (progress (J := J) L) := by
  rintro r (i|j) h
  · simp only [progress,left_left,left_right]
    linarith [L.step (r ∘ Sum.inl) i h]
  · simp only [progress,right_left,right_right,fixed_card (r ∘ Sum.inr) j h,
      Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

/-- No loss in the rate in converting a multi-valued search problem
into a balanced Boolean problem, even with early stopping. -/
noncomputable def certificate : Certificate A.output a where
  m r := condAvg r (fun x => sign (A.output x))
  p := progress L
  rate_nonneg := L.rate_nonneg
  m_blank := by
    have h := A.paid L blank
    rw [start L] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  p_blank := start L
  m_full x := by simp [condAvg]
  bound r := mean_bound _ _
  dom := A.paid L
  fair r i hi := cond_split r i hi _
  step := step L

end Addresses
end Hypercube
