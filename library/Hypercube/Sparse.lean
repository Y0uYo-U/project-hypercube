import Hypercube.Bounds
import Hypercube.Compress

/-! Finite counting proof of the manuscript's strong address condition.
The sole numerical condition on overhead K is 2(d+b+1) ≤ K b.
Samples may repeat. Expanding each image to b different positions can
only decrease the number of addresses completely covered by any Q. -/
namespace Hypercube.Sparse
open Finset

variable {C : Type} [Fintype C] [DecidableEq C] {M K L d b : ℕ}

def positions (b : ℕ) (S : Finset C) : Finset (C × Fin b) := S ×ˢ univ

omit [Fintype C] [DecidableEq C] in
@[simp] theorem positions_card (b : ℕ) (S : Finset C) :
    (positions b S).card = S.card * b := by
  simp [positions]

def bad (C : Type) [Fintype C] [DecidableEq C] (b M L t : ℕ) :
    Finset (C × Fin b → Fin M) :=
  (univ.powersetCard t).biUnion (fun S =>
    few (Fin M) (positions b S) (min L (t*b/2)))

theorem bad_card (hc : Fintype.card C ≤ 2^d) (hk : 2 * (d+b+1) ≤ K*b)
    (hm : 2^K * L ≤ M) (t : ℕ) :
    (bad C b M L t).card * 2^t ≤ Fintype.card (C × Fin b → Fin M) := by
  let q := min L (t*b/2)
  let N := Fintype.card C
  let H := N*b
  have hH : Fintype.card (C × Fin b) = H := by simp [H,N]
  rw [Fintype.card_fun,hH,Fintype.card_fin]
  by_cases ht : t ≤ N
  · have hv : (bad C b M L t).card ≤ (N.choose t) *
        (2^(t*b) * (M^(H - (t*b-q)) * q^(t*b-q))) := by
      unfold bad
      have hN : (univ.powersetCard t : Finset (Finset C)).card = N.choose t := by
        rw [card_powersetCard,card_univ]
      rw [← hN]
      apply card_biUnion_le_card_mul
      intro S hS
      have h := few_bound (Fin M) (positions b S) q
      rw [positions_card,(mem_powersetCard.mp hS).2,Fintype.card_fin,hH] at h
      exact h
    apply le_trans (Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_right _ (choose_bound N t))))
    apply encoding_bound hc hk hm (min_le_left ..) _ (Nat.mul_le_mul_right b ht)
    omega
  · have he : (univ.powersetCard t : Finset (Finset C)) = ∅ := by
      rw [← card_eq_zero,card_powersetCard, card_univ, Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]
    simp [bad,he]

theorem exists_word (hc : Fintype.card C ≤ 2^d) (hk : 2 * (d+b+1) ≤ K*b)
    (hm : 2^K * L ≤ M) (hp : 0 < M) :
    ∃ x : C × Fin b → Fin M, ∀ S : Finset C, ∀ Q : Finset (Fin M), Q.card ≤ L →
      (∀ c ∈ S, ∀ j, x (c,j) ∈ Q) → b*S.card ≤ 2*Q.card := by
  letI : Nonempty (Fin M) := ⟨⟨0,hp⟩⟩
  have hl := union_small (bad C b M L) (fun k => bad_card hc hk hm (k+1)) (Fintype.card C)
  rw [← card_univ (α := C × Fin b → Fin M)] at hl
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨x,?_⟩
  intro S Q hQ hs
  by_contra! h
  have ht : 0 < S.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
    omega
  have hb : (positions b S).image x ⊆ Q := by
    intro y hy
    obtain ⟨⟨c,j⟩,hcj,rfl⟩ := mem_image.mp hy
    exact hs c (mem_product.mp hcj).1 j
  have he : ∀ t : ℕ, t = S.card → x ∈ bad C b M L t := by
    rintro _ rfl
    unfold bad
    apply mem_biUnion.mpr
    refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,few_mem _ _ ?_ ?_⟩
    · have hv := card_le_card hb
      rw [Nat.mul_comm b S.card] at h
      omega
    · rw [positions_card]; omega
  apply hx
  exact mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by have := card_le_univ S; omega),
    he _ (by omega)⟩

theorem exists_dense (hc : Fintype.card C ≤ 2^d) (hk : 2 * (d+b+1) ≤ K*b)
    (hm : 2^K * L ≤ M) (hp : 0 < M) (hb : b ≤ M) :
    ∃ B : C → Finset (Fin M), (∀ c, (B c).card = b) ∧
      ∀ Q : Finset (Fin M), Q.card ≤ L →
        b*(univ.filter fun c => B c ⊆ Q).card ≤ 2*Q.card := by
  obtain ⟨x,h⟩ := exists_word hc hk hm hp
  have he (c : C) : ∃ T : Finset (Fin M), (∀ j, x (c,j) ∈ T) ∧ T.card = b := by
    let R := univ.image (fun j => x (c,j))
    have hr : R.card ≤ b := card_image_le.trans (by simp)
    obtain ⟨T,hs,_,ht⟩ := exists_subsuperset_card_eq (subset_univ R) hr (by simpa using hb)
    exact ⟨T,fun j => hs (mem_image_of_mem (fun j => x (c,j)) (mem_univ j)),ht⟩
  let B := fun c => Classical.choose (he c)
  refine ⟨B,fun c => (Classical.choose_spec (he c)).2,?_⟩
  intro Q hq
  apply h _ Q hq
  intro c hc' j
  exact (mem_filter.mp hc').2 ((Classical.choose_spec (he c)).1 j)

end Hypercube.Sparse
