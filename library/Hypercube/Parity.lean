import Hypercube.Verify

namespace Hypercube
open Function Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Parity up to the fixed sign convention. -/
def parity (S : Finset J) (x : Cube J) : Bool :=
  decide ((∏ i ∈ S, sign (x i)) = 1)

omit [Fintype J] [DecidableEq J] in
theorem sign_parity (S : Finset J) (x : Cube J) :
    sign (parity S x) = ∏ i ∈ S, sign (x i) := by
  classical
  have h : (∏ i ∈ S, sign (x i)) = 1 ∨ (∏ i ∈ S, sign (x i)) = -1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      rcases ih with h|h <;> rw [h] <;> cases x i <;> norm_num [sign]
  unfold parity
  rcases h with h|h <;> rw [h] <;> norm_num [sign]

omit [Fintype J] [DecidableEq J] in
theorem parity_same (S : Finset J) (x y : Cube J)
    (he : ∀ i ∈ S, x i = y i) : parity S x = parity S y := by
  have h := prod_congr (s₁ := S) (s₂ := S) rfl (fun i hi => congrArg sign (he i hi))
  unfold parity
  simp only [h]

theorem parity_zero (S : Finset J) (r : Face J) (hn : ¬ S ⊆ fixed r) :
    condAvg r (fun y => sign (parity S y)) = 0 := by
  obtain ⟨i,his,hi⟩ := Finset.not_subset.mp hn
  have none : r i = Option.none := by
    cases e : r i
    · rfl
    · exact (hi (by simp [e])).elim
  let g : Cube J → ℚ := fun y => ∏ j ∈ S.erase i, sign (fill r y j)
  have hs (b : Bool) (y : Cube J) :
      sign (parity S (fill (update r i (some b)) y)) = sign b * g y := by
    rw [sign_parity, ← mul_prod_erase _ _ his]
    refine congrArg₂ (· * ·) (by simp [fill]) ?_
    apply prod_congr rfl
    intro j hj
    simp [fill, (mem_erase.mp hj).1]
  have h := cond_split r i none (fun y => sign (parity S y))
  unfold condAvg at h ⊢
  simp only [hs,avg_scale] at h
  norm_num [sign] at h ⊢
  linarith

omit [Fintype I] [Fintype J] in
@[simp] theorem left_left (r : Face (I ⊕ J)) (i : I) (z : Bool) :
    update r (Sum.inl i) (some z) ∘ Sum.inl =
    update (r ∘ Sum.inl) i (some z) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

omit [Fintype I] [Fintype J] in
@[simp] theorem right_right (r : Face (I ⊕ J)) (j : J) (z : Bool) :
    update r (Sum.inr j) (some z) ∘ Sum.inr =
    update (r ∘ Sum.inr) j (some z) := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [h]

omit [Fintype I] [Fintype J] in
@[simp] theorem left_right (r : Face (I ⊕ J)) (i : I) (z : Bool) :
    update r (Sum.inl i) (some z) ∘ Sum.inr = r ∘ Sum.inr := by
  funext j; simp

omit [Fintype I] [Fintype J] in
@[simp] theorem right_left (r : Face (I ⊕ J)) (j : J) (z : Bool) :
    update r (Sum.inr j) (some z) ∘ Sum.inl = r ∘ Sum.inl := by
  funext i; simp

omit [DecidableEq J] in
@[simp] theorem fixed_blank : fixed (blank : Face J) = ∅ := by
  ext; simp [fixed,blank]

/-- This is the odd-parity convention used in the paper. -/
def xorList (x : Cube J) : List J → Bool
  | [] => false
  | i :: l => xor (x i) (xorList x l)

noncomputable def xorAll (x : Cube J) := xorList x univ.toList

theorem sign_xor (x y : Bool) : sign (xor x y) = -sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

omit [Fintype J] in
theorem list_character (x : Cube J) (l : List J) (h : l.Nodup) :
    sign (xorList x l) = (-1:ℚ)^(l.length+1) * ∏ i ∈ l.toFinset, sign (x i) := by
  induction l with
  | nil => norm_num [xorList,sign]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp h
    rw [xorList,sign_xor,ih hl,List.toFinset_cons,prod_insert (by simpa using hj),
      List.length_cons,pow_succ _ (l.length+1)]
    ring


noncomputable def addressParity (S : Finset J) (x : Cube J) := xorList x S.toList

omit [Fintype J] in
theorem address_sign (S : Finset J) (x : Cube J) :
    sign (addressParity S x) = (-1:ℚ)^(S.card+1) * sign (parity S x) := by
  simpa [addressParity,sign_parity] using list_character x S.toList (nodup_toList _)

omit [Fintype J] in
theorem address_same (S : Finset J) (x y : Cube J)
    (he : ∀ i ∈ S, x i = y i) : addressParity S x = addressParity S y := by
  have heq : sign (addressParity S x) = sign (addressParity S y) := by
    rw [address_sign,address_sign,parity_same S x y he]
  have inj : Function.Injective sign := by
    rintro (_|_) (_|_) h <;> norm_num [sign] at *
  exact inj heq

theorem address_zero (S : Finset J) (r : Face J) (hn : ¬ S ⊆ fixed r) :
    condAvg r (fun y => sign (addressParity S y)) = 0 := by
  have hz := parity_zero S r hn
  unfold condAvg at *
  simp only [address_sign,avg_scale,hz,mul_zero]

end Hypercube
