import Hypercube.Tracking
import Hypercube.ReserveLaw
namespace Hypercube.Renew
open Finset Function
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] [Nonempty X]

abbrev Input (I J X : Type) := (I ⊕ Bool) × J → X
def reg (i : I × J) : (I ⊕ Bool) × J := (.inl i.1,i.2)
def aux (b : Bool) (j : J) : (I ⊕ Bool) × J := (.inr b,j)
def bundle (S : Finset (I × J)) (T U : Finset J) :=
  S.image reg ∪ T.image (aux false) ∪ U.image (aux true)

omit [Fintype I] [Fintype J] in
@[simp] theorem in_reg (S : Finset (I × J)) (T U : Finset J) (i : I × J) :
    reg i ∈ bundle S T U ↔ i ∈ S := by
  rcases i with ⟨i,j⟩
  simp [bundle,aux,reg]

omit [Fintype I] [Fintype J] in
@[simp] theorem in_f (S : Finset (I × J)) (T U : Finset J) (j : J) :
    aux false j ∈ bundle S T U ↔ j ∈ T := by simp [bundle,aux,reg]

omit [Fintype I] [Fintype J] in
@[simp] theorem in_t (S : Finset (I × J)) (T U : Finset J) (j : J) :
    aux true j ∈ bundle S T U ↔ j ∈ U := by simp [bundle,aux,reg]

omit [Fintype I] [Fintype J] in
theorem bundle_size (S : Finset (I × J)) (T U : Finset J) :
    (bundle S T U).card = S.card + T.card + U.card := by
  have he : Injective (@reg I J) := by
    rintro ⟨i,j⟩ ⟨l,m⟩ h
    simpa [reg] using h
  have ha (b : Bool) : Injective (@aux I J b) := by intro i j h; simpa [aux] using h
  rw [bundle,card_union_of_disjoint,card_union_of_disjoint,card_image_of_injective _ he,
     card_image_of_injective _ (ha _),card_image_of_injective _ (ha _)]
  · simp [disjoint_left,reg,aux]
  · simp [disjoint_left,reg,aux]

def glue (U : Blank (I × J) X) (V : Blank J X) : Blank ((I ⊕ Bool) × J) X where
  keep x := bundle (U.keep (x ∘ reg)) (V.keep (x ∘ aux false)) (V.keep (x ∘ aux true))
  stable x y h := by
    have hr := (U.stable (x ∘ reg) (y ∘ reg) (fun i hi => h _ ((in_reg ..).mpr hi))).1
    have hf := (V.stable (x ∘ aux false) (y ∘ aux false) (fun i hi => h _ ((in_f ..).mpr hi))).1
    have ht := (V.stable (x ∘ aux true) (y ∘ aux true) (fun i hi => h _ ((in_t ..).mpr hi))).1
    exact ⟨by rw [hr,hf,ht],rfl⟩

def split3 : Input I J X ≃ ((I × J → X) × (J → X) × (J → X)) where
  toFun x := (x ∘ reg,x ∘ aux false,x ∘ aux true)
  invFun y := fun
    | (.inl i,j) => y.1 (i,j)
    | (.inr false,j) => y.2.1 j
    | (.inr true,j) => y.2.2 j
  left_inv x := by funext p; rcases p with ⟨i|(_|_),j⟩ <;> rfl
  right_inv y := rfl

theorem three (F : (I × J → X) → ℚ) (G : (J → X) → ℚ) :
    avg (fun x : Input I J X => F (x ∘ reg) + G (x ∘ aux false) + G (x ∘ aux true)) =
      avg F + 2*avg G := by
  rw [←avg_reindex split3,avg_pair]
  change avg (fun x => avg (fun y : (J → X) × (J → X) => F x + G y.1 + G y.2)) = _
  simp only [avg_pair,avg_add,avg_const]
  ring

variable {H T Y Z : Type} [AddCommGroup T] [AddCommGroup Z]
    {f : (I → H) → Y} (P : VariableCut f) (C : Code I T Z)
    {g : (J → X) → H × T} (B : VariableCut g)

omit [Fintype I] [Fintype J] [Fintype X] [Nonempty X] in
theorem decomposes (x : Input I J X) :
    ((partition P C).compose B).keep x =
      bundle ((P.compose (B.map Prod.fst)).keep (x ∘ reg))
        (B.keep (x ∘ aux false)) (B.keep (x ∘ aux true)) := by
  ext p
  rcases p with ⟨i|(_|_),j⟩
  · change reg (i,j) ∈ _ ↔ reg (i,j) ∈ _
    rw [in_reg]
    simp only [reg,VariableCut.compose,partition,joined_mem,mem_left]
    rfl
  · change aux false j ∈ _ ↔ aux false j ∈ _
    rw [in_f]
    simp only [aux,VariableCut.compose,partition,joined_mem,mem_extra,true_and]
    rfl
  · change aux true j ∈ _ ↔ aux true j ∈ _
    rw [in_t]
    simp only [aux,VariableCut.compose,partition,joined_mem,mem_extra,true_and]
    rfl

end Hypercube.Renew
