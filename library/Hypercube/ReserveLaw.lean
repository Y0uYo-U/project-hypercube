import Hypercube.Marked
import Hypercube.PairCode

namespace Hypercube.Renew
open Function Finset
variable {I H T Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [Nonempty H] [DecidableEq H] [AddCommGroup T] [Fintype T]
  [AddCommGroup Z] [Fintype Z] [DecidableEq Z]
  {f : (I → H) → Y} (P : VariableCut f) (C : Code I T Z)

omit [Fintype I] [Fintype H] [Nonempty H] [DecidableEq H] in
theorem count (x : I → H) : (used P x).card = (P.keep x).card + 2 := by
  rw [used,card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_bool]
  simp [disjoint_left]

omit [DecidableEq H] [DecidableEq Z] [Fintype Z] in
theorem pg (t : ℚ) : pgf (partition P C) t = pgf P t * t^2 := by
  simp only [pgf,partition,count,pow_add,Probe.scale_right]
  rw [forget (T := T) (fun y => t^(P.keep y).card)]

omit [DecidableEq H] [DecidableEq Z] [Fintype Z] in
theorem mean : (partition P C).size = P.size + 2 := by
  simp only [VariableCut.size,partition,count,Nat.cast_add,Nat.cast_ofNat,avg_add,avg_const]
  rw [forget (T := T) (fun y => ((P.keep y).card:ℚ))]

omit [DecidableEq Z] [Nonempty H] in
theorem uniform : UniformWord (partition P C) := by
  intro t F
  let k := fun h : I ⊕ Bool → H => t^(used P (h ∘ Sum.inl)).card
  have he (h : I ⊕ Bool → H) : avg (fun v => F (output P C (pair h v))) = avg F :=
    guarded P C (fun _ => none) h (by rfl) F
  rw [avg_parts,pgf,avg_parts (fun x => t^((partition P C).keep x).card)]
  change avg (fun h => avg (fun v => k h * F (output P C (pair h v)))) =
    avg (fun h => avg (fun _ : I ⊕ Bool → T => k h)) * avg F
  simp only [avg_scale,he,Probe.scale_right,avg_const]

noncomputable def cert [Fintype Y] [DecidableEq Y] {a : ℚ} (A : Flow I H Y f a)
    (h : Marked P A) : Soft (I ⊕ Bool) (H × T) Z (output P C) a :=
  upgrade P A.soft (mark_hard P A h) (guarded P C)

end Hypercube.Renew
