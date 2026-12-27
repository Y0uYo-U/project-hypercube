import Hypercube.Tiles
import Hypercube.Law
import Hypercube.VariableCover

/-! A symmetric pair of opposite outputs can lower-bound the width
of a partition, even when the partition need not compute a function. -/
namespace Hypercube
open Function Finset

variable {I J Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Ω] {f : Cube I → Bool} {g : Cube J → Bool} {v : ℚ}

def SCLower (f : Cube I → Bool) (c : ℚ) := ∀ P : Cover f, c ≤ scCost P

structure Opposite (g : Cube J → Bool) (v : ℚ) (Ω : Type) [Fintype Ω] where
  law : Law Ω
  endpt : Ω → Bool → Cube J
  value : ∀ a b, g (endpt a b) = b
  pos : 0 ≤ v
  uniform : ∀ F : Cube J → ℚ, (law.pair (Law.fair Bool)).E
    (fun u => F (endpt u.1 u.2)) = avg F
  bound : ∀ P : Cover (fun _ : Cube J => false),
    v * (law.pair (Law.fair Bool)).E
      (fun u => exits (P.atInput (endpt u.1 u.2)) (endpt u.1 (!u.2))) ≤ scCost P

namespace Opposite
variable (B : Opposite g v Ω) (P : Cover (comp f g))

def raw (w : I → Ω) (z : Cube I) : Cube (I × J) :=
  fun i => B.endpt (w i.1) (z i.1) i.2

def keep (w : I → Ω) (z : Cube I) : Finset I :=
  univ.filter fun i => B.endpt (w i) (!(z i)) ∉ fiber (block (P.atInput (B.raw w z)) i)

omit [Fintype I] [DecidableEq I] in
theorem raw_mem (w : I → Ω) (z : Cube I) (i : I) :
    Mem (block (P.atInput (B.raw w z)) i) (B.endpt (w i) (z i)) :=
  fun j b hj => P.contains (B.raw w z) (i,j) b hj

def pull (w : I → Ω) : VariableCut f where
  keep := B.keep P w
  stable z y h := by
    have hm : Mem (P.atInput (B.raw w z)) (B.raw w y) := by
      apply (mem_blocks _ (fun i => B.endpt (w i) (y i))).mpr
      intro i
      by_cases he : z i = y i
      · rw [← he]; exact B.raw_mem P w z i
      · have hy : y i = !(z i) := (show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ he
        rw [hy]
        apply (fiber_iff ..).mp
        exact by_contra fun hf => he (h i (mem_filter.mpr ⟨mem_univ i,hf⟩))
    obtain ⟨ha,hf⟩ := P.constant _ _ hm
    have hu (u : Cube I) : comp f g (B.raw w u) = f u := by
      change f (fun i => g (B.endpt (w i) (u i))) = f u
      simp only [B.value]
    refine ⟨?_,by rwa [hu,hu] at hf⟩
    ext i
    simp only [keep,mem_filter,mem_univ,true_and,← ha]
    by_cases he : z i = y i
    · rw [he]
    · have hy : y i = !(z i) := (show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ he
      rw [hy,Bool.not_not]
      have h₁ := (fiber_iff ..).mpr (B.raw_mem P w y i)
      rw [← ha,hy] at h₁
      simp only [h₁,(fiber_iff ..).mpr (B.raw_mem P w z i)]

omit [DecidableEq I] in
theorem pull_price (w : I → Ω) (z : Cube I) :
    (((B.pull P w).keep z).card:ℚ) =
      ∑ i, exits (block (P.atInput (B.raw w z)) i) (B.endpt (w i) (!(z i))) := by
  change ((B.keep P w z).card : ℚ) = _
  unfold keep
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  simp only [exits,ite_not]

end Opposite
end Hypercube
