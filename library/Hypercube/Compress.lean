import Hypercube.Count
import Mathlib.Data.Set.Finite.Basic

/-! Counting words with few distinct letters, without logarithms or
estimates on factorials. A set of representatives specifies every other
letter by references into the set. -/
namespace Hypercube.Sparse
open Finset

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem reps (x : I → X) (W : Finset I) {q : ℕ}
    (hs : (W.image x).card ≤ q) (hb : q ≤ W.card) :
    ∃ R ∈ W.powersetCard q, ∀ i ∈ W, ∃ j ∈ R, x j = x i := by
  have hf : (W : Set I).SurjOn x (W.image x) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨i,hi,rfl⟩
  obtain ⟨T,hT,hinj,himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hf
  have hc : T.card ≤ q := by
    rw [← card_image_of_injOn hinj,himg]
    exact hs
  obtain ⟨R,ht,hw,hq⟩ := exists_subsuperset_card_eq (show T ⊆ W from hT) hc hb
  refine ⟨R,mem_powersetCard.mpr ⟨hw,hq⟩,?_⟩
  intro i hi
  have hxi : x i ∈ T.image x := by rw [himg]; exact mem_image_of_mem _ hi
  obtain ⟨j,hj,he⟩ := mem_image.mp hxi
  exact ⟨j,ht hj,he⟩

/-- Inside U, a word is encoded by references to R. Everywhere
outside U we write out the actual values, including the letters on R. -/
def decode (X : Type) (U R : Finset I) (hr : ∀ i ∈ R, i ∉ U)
    (z : (↥(Uᶜ) → X) × (↥U → ↥R)) (i : I) : X :=
  if hi : i ∈ U then
    let j := z.2 ⟨i,hi⟩
    z.1 ⟨j.val,mem_compl.mpr (hr _ j.property)⟩
  else z.1 ⟨i,mem_compl.mpr hi⟩

def packed (X : Type) [DecidableEq X] [Fintype X] (W R : Finset I) : Finset (I → X) :=
  univ.image (decode X (W \ R) R (fun _ hi he => (mem_sdiff.mp he).2 hi))

theorem packed_mem (W R : Finset I) (x : I → X)
    (h : ∀ i ∈ W, ∃ j ∈ R, x j = x i) : x ∈ packed X W R := by
  let u := W \ R
  have hu (i : ↥u) : ∃ j : ↥R, x j.val = x i.val := by
    obtain ⟨j,hj,he⟩ := h i (mem_sdiff.mp i.property).1
    exact ⟨⟨j,hj⟩,he⟩
  let z : (↥(uᶜ) → X) × (↥u → ↥R) :=
    ⟨fun j => x j.val, fun i => Classical.choose (hu i)⟩
  refine mem_image.mpr ⟨z,mem_univ _,?_⟩
  funext i
  by_cases hi : i ∈ W \ R
  · rw [decode,dif_pos hi]
    exact Classical.choose_spec (hu ⟨i,hi⟩)
  · rw [decode,dif_neg hi]

theorem packed_bound (X : Type) [Fintype X] [DecidableEq X]
    (W R : Finset I) (h : R ⊆ W) :
    (packed X W R).card ≤ (Fintype.card X)^(Fintype.card I - (W.card - R.card)) *
      R.card ^ (W.card - R.card) := by
  unfold packed
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun]
  simp only [Fintype.card_coe,card_compl,card_sdiff_of_subset h,le_refl]

def few (X : Type) [Fintype X] [DecidableEq X] (W : Finset I) (q : ℕ) :
    Finset (I → X) := (W.powersetCard q).biUnion (packed X W)

theorem few_mem (W : Finset I) (x : I → X) {q : ℕ}
    (hs : (W.image x).card ≤ q) (hb : q ≤ W.card) : x ∈ few X W q := by
  obtain ⟨R,hR,hx⟩ := reps x W hs hb
  exact mem_biUnion.mpr ⟨R,hR,packed_mem W R x hx⟩

theorem few_bound (X : Type) [Fintype X] [DecidableEq X] (W : Finset I) (q : ℕ) :
    (few X W q).card ≤ 2^W.card * ((Fintype.card X)^(Fintype.card I - (W.card-q)) *
        q^(W.card-q)) := by
  have hh : (W.powersetCard q).card ≤ 2 ^ W.card := by
    rw [← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  apply le_trans _ (Nat.mul_le_mul_right _ hh)
  apply card_biUnion_le_card_mul
  intro R hR
  obtain ⟨hw,hq⟩ := mem_powersetCard.mp hR
  rw [← hq]
  exact packed_bound X W R hw

end Hypercube.Sparse
