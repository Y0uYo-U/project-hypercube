import Hypercube.PreviewWeights

namespace Hypercube.Preview
open Function Finset Optimum
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem line_bound (f : Cube I → Bool) (r : Face I) (i : I) {m u t : ℝ}
    (hu : |m| ≤ u) (ht : (1-t)*(-u) + t*u = m) :
    line f r i m ≤ (1-t)*line f r i (-u)+t*line f r i u+(u-|m|) := by
  let v0 := (value f (update r i none) : ℝ)
  let a := (value f (update r i (some false)) : ℝ)
  let b := (value f (update r i (some true)) : ℝ)
  have hb : v0 ≤ 1+(a+b)/2 := by
    have z := bellman f (update r i none) i (update_self ..)
    simp only [update_idem] at z
    dsimp only [v0,a,b]
    exact_mod_cast z
  have hyp := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)
  have hq : 0 ≤ u := (abs_nonneg m).trans hu
  have he (x : ℝ) :
      line f r i x = v0 + x*(b-a)/2 + |x| * ((a+b)/2-v0) := by
    simp only [line,Fintype.sum_option,Fintype.sum_bool,weight,v0,a,b]
    ring
  rw [he,he,he,abs_neg,abs_of_nonneg hq]
  linear_combination hyp + (a-b)/2 * ht

theorem one_step (f : Cube I → Bool) (v : I → ℝ) (i : I) {u t : ℝ}
    (hv : ∀ j, |v j| ≤ 1) (hu : |v i| ≤ u) (ht : (1-t)*(-u)+t*u=v i) :
    remaining f v + spent v ≤
      (1-t)*(remaining f (update v i (-u)) + spent (update v i (-u)))+
      t*(remaining f (update v i u) + spent (update v i u)) := by
  have hh : (∑ r, law v r * line f r i (v i)) ≤
      ∑ r, law v r * ((1-t)*line f r i (-u)+t*line f r i u+(u-|v i|)) :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (line_bound f r i hu ht) (lawpos hv r)
  have hz : remaining f v = ∑ r, law v r * line f r i (v i) := by
    simpa only [update_eq_self] using change f v i (v i)
  have hu0 := (abs_nonneg _).trans hu
  rw [spent_change,spent_change,abs_neg,abs_of_nonneg hu0,change f v i (-u),change f v i u,hz]
  have he (r : Face I) :
      law v r * ((1-t)*line f r i (-u)+t*line f r i u+(u-|v i|)) =
      (1-t)*(law v r * line f r i (-u))+t*(law v r*line f r i u)+
        law v r*(u-|v i|) := by ring
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul,lawsum,one_mul] at hh
  linarith

end
end Hypercube.Preview
