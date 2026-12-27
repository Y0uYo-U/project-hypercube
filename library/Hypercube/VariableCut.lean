import Hypercube.WordCut
import Hypercube.Measures
import Hypercube.ProbeCost

/-! Variable-width partitions of word inputs. Selection of an index
does not depend on the contents of the selected block, since failure
to select a block persists under arbitrary changes to that block. -/
namespace Hypercube
open Finset Function

structure VariableCut {I X Y : Type} (f : (I → X) → Y) where
  keep : (I → X) → Finset I
  stable : ∀ x y, (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ f x = f y

namespace VariableCut
variable {I J K X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [Nonempty X] {f : (I → Y) → Z} {g : (J → X) → Y}

def compose (A : VariableCut f) (B : VariableCut g) : VariableCut (compW f g) where
  keep x := joined (A.keep fun i => g (block x i)) (fun i => B.keep (block x i))
  stable := by
    intro x y h
    let u : I → Y := fun i => g (block x i)
    let v : I → Y := fun i => g (block y i)
    have hb (i : I) (hi : i ∈ A.keep u) :
        B.keep (block x i) = B.keep (block y i) ∧ u i = v i := by
      apply B.stable
      intro j hj
      exact h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
    obtain ⟨ha,hf⟩ := A.stable u v (fun i hi => (hb i hi).2)
    refine ⟨?_,hf⟩
    ext ⟨i,j⟩
    change (i,j) ∈ joined (A.keep u) _ ↔ (i,j) ∈ joined (A.keep v) _
    rw [joined_mem,joined_mem,← ha]
    by_cases hi : i ∈ A.keep u
    · simp only [(hb i hi).1]
    · simp [hi]

omit [Fintype I] [DecidableEq I] in
theorem outside (A : VariableCut f) (x y : I → Y) (i : I)
    (h : ∀ j, j ≠ i → x j = y j) :
    i ∈ A.keep x ↔ i ∈ A.keep y := by
  have hn (a b : I → Y) (h : ∀ j, j ≠ i → a j = b j) (hi : i ∉ A.keep a) :
      i ∉ A.keep b := by
    rw [← (A.stable a b (fun j hj => h j (by rintro rfl; contradiction))).1]
    exact hi
  exact ⟨fun ha => by_contra fun hb => hn _ _ (fun j hj => (h j hj).symm) hb ha,
    fun hb => by_contra fun ha => hn _ _ h ha hb⟩

def size {h : (I → X) → Z} (A : VariableCut h) := avg fun x => ((A.keep x).card : ℚ)

omit [Fintype I] [Fintype J] in
theorem joined_total (S : Finset I) (T : I → Finset J) :
    ((joined S T).card : ℚ) = ∑ i ∈ S, ((T i).card : ℚ) := by
  rw [joined,card_biUnion]
  · rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    rintro ⟨k,l⟩ hx hy
    simp only [mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨_,_,rfl,_⟩ := hx
    obtain ⟨_,_,rfl,_⟩ := hy
    exact hij rfl

omit [Nonempty X] [DecidableEq I] in
theorem sum_avg (F : I → X → ℚ) :
    avg (fun x => ∑ i, F i x) = ∑ i, avg (F i) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem charge (A : VariableCut f) (B : VariableCut g) (i : I) :
    avg (fun x : I → J → X =>
      if i ∈ A.keep (g ∘ x) then ((B.keep (x i)).card : ℚ) else 0) =
      avg (fun x : I → J → X => if i ∈ A.keep (g ∘ x) then B.size else 0) := by
  rw [resample_avg i]
  congr 1
  funext x
  have he (z : J → X) : i ∈ A.keep (g ∘ update x i z) ↔ i ∈ A.keep (g ∘ x) :=
    A.outside _ _ i (by intro j hj; simp [hj])
  simp only [he,update_self]
  by_cases h : i ∈ A.keep (g ∘ x)
  · simp only [if_pos h]; rfl
  · simp [h]

theorem size_compose (A : VariableCut f) (B : VariableCut g) :
    (A.compose B).size =
      avg (fun x : I → J → X => ((A.keep (g ∘ x)).card : ℚ)) * B.size := by
  let e : (I → J → X) ≃ (I × J → X) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [size,← avg_equiv e]
  change avg (fun x : I → J → X =>
    ((joined (A.keep (g ∘ x)) (fun i => B.keep (x i))).card : ℚ)) = _
  have he (x : I → J → X) :
      ((joined (A.keep (g ∘ x)) (fun i => B.keep (x i))).card : ℚ) =
      ∑ i, if i ∈ A.keep (g ∘ x) then ((B.keep (x i)).card : ℚ) else 0 := by
    rw [joined_total,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hv (x : I → J → X) : ((A.keep (g ∘ x)).card : ℚ)*B.size =
      ∑ i, if i ∈ A.keep (g ∘ x) then B.size else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [← Probe.scale_right]
  simp only [he,hv]
  rw [sum_avg (fun i (x : I → J → X) =>
    if i ∈ A.keep (g ∘ x) then ((B.keep (x i)).card : ℚ) else 0),
    sum_avg (fun i (x : I → J → X) =>
    if i ∈ A.keep (g ∘ x) then B.size else 0)]
  exact sum_congr rfl fun i _ => charge A B i

end VariableCut
end Hypercube
