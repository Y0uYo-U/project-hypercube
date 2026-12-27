import Hypercube.SevenEqual

namespace Hypercube
open Finset MeasureTheory

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool} {v c : ℚ}

def coinBound (f : Cube I → Bool) (v c : ℚ) : Prop :=
  ∀ {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (t : S → Tree I Bool),
    Integrable (fun w => (err f (t w) : ℝ)) ν →
    Integrable (fun w => (cost (t w) : ℝ)) ν →
    (v : ℝ) * ((c:ℝ) - 2 * ∫ w, (err f (t w) : ℝ) ∂ν) ≤
      ∫ w, (cost (t w) : ℝ) ∂ν

theorem integrate_affine (h : ∀ t : Tree I Bool, v*(c-2*err f t) ≤ cost t) :
    coinBound f v c := by
  intro S _ ν _ t he ht
  have h₁ : Integrable (fun _ : S => (c:ℝ)) ν := integrable_const _
  have h₂ := he.const_mul (2:ℝ)
  have h₃ : Integrable (fun w => (c:ℝ)-2*(err f (t w) : ℝ)) ν := h₁.sub h₂
  have hlo (w : S) : (v : ℝ) * ((c:ℝ)-2*(err f (t w) : ℝ)) ≤ (cost (t w) : ℝ) := by
    exact_mod_cast h (t w)
  have hz := integral_mono (h₃.const_mul (v:ℝ)) ht hlo
  rw [integral_const_mul,integral_sub h₁ h₂,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at hz
  exact hz

theorem average_affine (h : ∀ t : Tree I Bool, v*(c-2*err f t) ≤ cost t)
    (r : RandomTree I) : v*(c-2*r.err f) ≤ r.cost := by
  have hr := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (h (r.t j)) (r.nonneg j))
  have hc (j : Fin r.n) : r.p j * (v * (c - 2 * err f (r.t j))) =
      v*(c * r.p j - 2*(r.p j * err f (r.t j))) := by ring
  simp only [hc,← mul_sum,sum_sub_distrib,r.total,mul_one] at hr
  exact hr

namespace Seven

theorem hard (h d : ℕ) :
    ∃ g : Cube (Fin (N h)) → Bool,
      Balanced g ∧ Nonempty (Partition g (D h d)) ∧
      coinBound g ((11/2)^h) (1-2*budget d) ∧
      (∀ t : Tree (Fin (N h)) Bool, (11/2:ℚ)^h*(1-2*budget d-2*err g t) ≤ cost t) ∧
      ∀ r : RandomTree (Fin (N h)), (11/2:ℚ)^h*(1-2*budget d-2*r.err g) ≤ r.cost := by
  obtain ⟨f,g,⟨C⟩,hb,hP,hg⟩ := paired h d
  have ht (t : Tree (Fin (N h)) Bool) :
      (11/2:ℚ)^h*(1-2*budget d-2*err g t) ≤ cost t := by
    apply cost_lower
    linarith only [C.deterministic t,hg,err_triangle f g t]
  exact ⟨g,hb,hP,integrate_affine ht,ht,average_affine ht⟩

end Seven
end
end Hypercube
