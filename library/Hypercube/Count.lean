import Hypercube.Address
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Hypercube
open Finset
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- A product where the allowed values may be restricted on S. -/
def box (S : Finset I) (A : I → Finset X) : Finset (I → X) :=
  Fintype.piFinset (fun i => if i ∈ S then A i else univ)

theorem box_mem (S : Finset I) (A : I → Finset X) (x : I → X) :
    x ∈ box S A ↔ ∀ i ∈ S, x i ∈ A i := by
  simp only [box,Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simp [hi]

theorem box_count (S : Finset I) (A : I → Finset X) {u : ℕ}
    (h : ∀ i, (A i).card = u) :
    (box S A).card = u ^ S.card * (Fintype.card X) ^ (Fintype.card I - S.card) := by
  have he (i : I) : (if i ∈ S then A i else univ).card =
      if i ∈ S then u else Fintype.card X := by
    by_cases hi : i ∈ S <;> simp [hi,h]
  simp only [box,Fintype.card_piFinset,he]
  rw [prod_ite (fun _ => u) (fun _ => Fintype.card X)]
  simp only [filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_const,
    card_sdiff_of_subset (subset_univ _),card_univ]

def fiber (r : Face I) : Finset (Cube I) := box (fixed r) (fun i => {(r i).getD false})

theorem fiber_iff (r : Face I) (x : Cube I) : x ∈ fiber r ↔ Mem r x := by
  rw [fiber,box_mem]
  constructor
  · intro h i b hi; simpa [hi] using h i (by simp [hi])
  · intro h i hi
    cases e : r i with
    | none => simp [e] at hi
    | some b => simp [h i b e]

theorem fiber_card (r : Face I) : (fiber r).card = 2^(Fintype.card I - width r) := by
  rw [fiber,box_count _ _ (u := 1) (fun _ => card_singleton _),one_pow,one_mul,
    Fintype.card_bool]
  rfl

variable {f : Cube I → Bool} {D : ℕ}

theorem cell_count (P : Partition f D) : P.cells.card = 2 ^ D := by
  have hw : D ≤ Fintype.card I := by
    obtain ⟨c,hc,_⟩ := P.covers (fun _ => false)
    rw [← P.sameWidth c hc]
    exact card_le_univ _
  have hf : P.cells.biUnion fiber = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨c,hc,hx⟩ := P.covers x
    exact mem_biUnion.mpr ⟨c,hc,(fiber_iff _ _).mpr hx⟩
  have hd : (P.cells : Set (Face I)).PairwiseDisjoint fiber := by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (P.disjoint r hr s hs x ((fiber_iff _ _).mp hx) ((fiber_iff _ _).mp hy))
  have h := congrArg Finset.card hf
  rw [card_biUnion hd,card_univ,show Fintype.card (Cube I) = 2^Fintype.card I by
    simp [Cube]] at h
  have he : P.cells.card * 2^(Fintype.card I - D) = 2^Fintype.card I := by
    rw [← h]
    symm
    calc
      _ = ∑ _ ∈ P.cells, 2^(Fintype.card I - D) := by
        exact sum_congr rfl (fun r hr => by rw [fiber_card,P.sameWidth r hr])
      _ = _ := by simp
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(Fintype.card I - D))
  rw [he, ← pow_add, Nat.add_sub_of_le hw]

end Hypercube
