import Hypercube.OddFace

namespace Hypercube
open Function Finset

variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

def Cover.cells (P : Cover f) := univ.image P.atInput

theorem Cover.sum_cells {X : Type} [AddCommMonoid X] (P : Cover f)
    (F : Face I → Cube I → X) :
    ∑ z ∈ P.cells, ∑ x ∈ fiber z, F z x = ∑ x, F (P.atInput x) x := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := P.cells) (g := P.atInput)
    (fun _ hx => mem_image_of_mem P.atInput hx) (fun x => F (P.atInput x) x)
  apply Eq.trans _ h
  apply sum_congr rfl
  intro z hz
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  have he : fiber (P.atInput y) = univ.filter fun x => P.atInput x = P.atInput y := by
    ext x
    simp only [fiber_iff,mem_filter,mem_univ,true_and]
    exact ⟨fun h => (P.constant _ _ h).1.symm, fun h => by rw [← h]; exact P.contains x⟩
  rw [he]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

namespace LocalGap

theorem odd_total {f : A → Bool} (P : Cover f) :
    (∑ x, load (P.atInput x) x) ≤ ∑ x, width (P.atInput x) := by
  let M (z : Face U) := ∑ x ∈ fiber z, mark x
  have hc : (∑ z ∈ P.cells, M z) = 5 := (P.sum_cells (fun _ x => mark x)).trans mark_sum
  have hfloor : (∑ z ∈ P.cells, M z/2) ≤ 2 := by
    have h₁ : 2 * (∑ z ∈ P.cells, M z/2) ≤ 5 := by
      rw [mul_sum,← hc]
      exact sum_le_sum fun z _ => by omega
    omega
  have h := sum_le_sum (s := P.cells) (fun z _ => odd_bound z)
  rw [P.sum_cells (fun z x => 4 + load z x),sum_add_distrib,sum_add_distrib,
      P.sum_cells (fun z x => width z + deg x + 2*mark x),← mul_sum] at h
  simp only [sum_add_distrib,← mul_sum,deg_sum,mark_sum,sum_const,
     card_univ,card,smul_eq_mul] at h
  unfold M at hfloor
  omega

theorem cuts_bound {f : A → Bool} (P : Cover f) :
    avg (fun x => ∑ y, W x y * exits (P.atInput x) y) ≤ scCost P := by
  simp only [scCost,avg,← load_eq,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast odd_total P) (by positivity)

end LocalGap
end Hypercube
