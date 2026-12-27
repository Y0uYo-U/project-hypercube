import Hypercube.VariableCut

namespace Hypercube.VariableCut
open Finset Function
variable {I J K Y : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def mask (A : VariableCut (I := I) (X := Bool) (Y := Y) f) (x : Cube I) : Face I :=
  fun i => if i ∈ A.keep x then some (x i) else none

variable {g : (I → Cube J) → Y} {f : Cube I → Bool}

def cover (A : VariableCut f) : Cover f where
  atInput := A.mask
  contains x := by
    intro i b hb
    unfold mask at hb
    split at hb
    · exact Option.some.inj hb
    · contradiction
  constant x y h := by
    have he (i : I) (hi : i ∈ A.keep x) : x i = y i :=
      (h i (x i) (by simp [mask,hi])).symm
    obtain ⟨hs,hf⟩ := A.stable x y he
    refine ⟨?_,hf⟩
    funext i
    unfold mask
    rw [← hs]
    by_cases hi : i ∈ A.keep x
    · simp [hi,he i hi]
    · simp [hi]

theorem size_cover (A : VariableCut f) : scCost A.cover = A.size := by
  have he (x : Cube I) : width (A.cover.atInput x) = (A.keep x).card := by
    show (univ.filter fun i => (A.mask x i).isSome).card = _
    congr 1
    ext i
    by_cases hi : i ∈ A.keep x <;> simp [mask,hi]
  simp only [scCost,he,size]

def renameBy (A : VariableCut f) (e : I ≃ K) : VariableCut (rename e f) where
  keep x := (A.keep (x ∘ e)).image e
  stable x y h := by
    obtain ⟨hs,hf⟩ := A.stable (x ∘ e) (y ∘ e) (fun i hi => h _ (mem_image_of_mem e hi))
    exact ⟨congrArg (fun s => image e s) hs,hf⟩

theorem size_rename (A : VariableCut f) (e : I ≃ K) : (A.renameBy e).size = A.size := by
  let t : Cube K ≃ Cube I := ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
    fun x => by funext i; simp,fun y => by funext i; simp⟩
  simp only [size,renameBy,card_image_of_injective _ e.injective]
  exact avg_equiv t (fun x => ((A.keep x).card : ℚ))

def expand (A : VariableCut g) (π : Y → Bool) : VariableCut (ReadWord.function g π) where
  keep x := joined (A.keep (fun i => block x i)) (fun _ => univ)
  stable x y h := by
    obtain ⟨hs,he⟩ := A.stable (fun i => block x i) (fun i => block y i)
      (fun i hi => funext fun j => h (i,j) ((joined_mem ..).mpr ⟨hi,mem_univ j⟩))
    exact ⟨by rw [hs],congrArg π he⟩

theorem size_expand (A : VariableCut g) (π : Y → Bool) :
    (A.expand π).size = A.size * Fintype.card J := by
  let t : Cube (I × J) ≃ (I → Cube J) := ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  simp only [size,expand,joined_size _ _ (fun _ => card_univ),Nat.cast_mul,Probe.scale_right]
  rw [← avg_equiv t (fun x => ((A.keep x).card : ℚ))]
  rfl

end Hypercube.VariableCut
