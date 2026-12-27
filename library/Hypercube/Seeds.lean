import Hypercube.Exponent
import Hypercube.Words
import Hypercube.Equal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Each seed selects a finite deterministic query tree. Uniform input is averaged
inside cost and error, then the seed is integrated independently. A finite mean
for both quantities is explicit, since the Bochner integral alone is zero for
non-integrable functions. Unbounded but integrable query counts are allowed.
-/
namespace Hypercube
open MeasureTheory Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : Cube I → Bool} {v : ℚ}

def avgCoins (f : Cube I → Bool) (v : ℚ) : Prop :=
  ∀ {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (t : S → Tree I Bool),
    Integrable (fun w => (err f (t w) : ℝ)) ν →
    Integrable (fun w => (cost (t w) : ℝ)) ν →
    (v : ℝ) * (1 - 2 * ∫ w, (err f (t w) : ℝ) ∂ν) ≤
      ∫ w, (cost (t w) : ℝ) ∂ν

theorem integrate_bound (h : ∀ t : Tree I Bool, v*(1-2*err f t) ≤ cost t)
    (t : Ω → Tree I Bool) (he : Integrable (fun w => (err f (t w) : ℝ)) μ)
    (ht : Integrable (fun w => (cost (t w) : ℝ)) μ) :
    (v : ℝ) * (1 - 2 * ∫ w, (err f (t w) : ℝ) ∂μ) ≤
      ∫ w, (cost (t w) : ℝ) ∂μ := by
  have h₁ : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have h₂ := he.const_mul (2:ℝ)
  have h₃ : Integrable (fun w => 1-2*(err f (t w) : ℝ)) μ := h₁.sub h₂
  have hlo (w : Ω) : (v : ℝ) * (1-2*(err f (t w) : ℝ)) ≤ (cost (t w) : ℝ) := by
    exact_mod_cast h (t w)
  have hz := integral_mono (h₃.const_mul (v:ℝ)) ht hlo
  rw [integral_const_mul,integral_sub h₁ h₂,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at hz
  exact hz

theorem coins_of_tree (h : ∀ t : Tree I Bool, v*(1-2*err f t) ≤ cost t) :
    avgCoins f v := by
  intro S _ ν _ t he ht
  exact integrate_bound h t he ht

/-- A mixture of two trees with an arbitrary real mixing parameter. -/
def attained (f : Cube I → Bool) (ε z : ℝ) : Prop :=
  ∃ (p : ℝ) (t u : Tree I Bool), 0 ≤ p ∧ p ≤ 1 ∧
    p * (err f t : ℝ) + (1-p) * (err f u : ℝ) = ε ∧
    p * (cost t : ℝ) + (1-p) * (cost u : ℝ) = z

theorem err_guess (hf : Balanced f) : err f (.leaf false) = 1/2 := by
  have hv : (0:ℚ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  have he (x : Cube I) : (if Tree.eval (.leaf false) x = f x then (0:ℚ) else 1) =
      (if f x then 1 else 0) := by
    cases h : f x <;> rfl
  have hz : (2:ℚ) * (univ.filter fun x => f x = true).card = Fintype.card (Cube I) := by
    exact_mod_cast hf
  simp only [err,avg,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply (div_eq_iff hv.ne').mpr
  linarith

theorem mix_guess (hf : Balanced f) (ha : IsA f v) {ε : ℝ} (he : 0 ≤ ε)
    (hh : ε ≤ 1/2) : attained f ε ((v:ℝ)*(1-2*ε)) := by
  obtain ⟨t,ht,hc⟩ := ha.1
  have h0 : cost (Tree.leaf (I := I) false) = 0 := by simp [cost,Tree.queries]
  refine ⟨1-2*ε,t,.leaf false, by linarith, by linarith,?_,?_⟩
  · rw [err_zero ht,err_guess hf]; push_cast; ring
  · rw [hc,h0]; push_cast; ring

def sharpCoins (f : Cube I → Bool) (v : ℚ) : Prop :=
  avgCoins f v ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/2 → attained f ε ((v:ℝ)*(1-2*ε))

theorem Six.random_curve (h : ℕ) :
    sharpCoins (power Six.gate h) ((13/4)^h) := by
  obtain ⟨hb,_,_,_,ha,hl⟩ := Six.exact_powers h
  exact ⟨coins_of_tree hl,fun _ he hh => mix_guess hb ha he hh⟩

theorem Equal.random_curve (k : ℕ) (hk : 3 ≤ k) (h : ℕ) :
    sharpCoins (power (Equal.H k) h) ((k+5/2)^h) := by
  obtain ⟨_,ha,hl⟩ := Equal.all_depths k hk h
  have hq : Equal.profile.Enough (Fintype.card (Fin k)) := by
    rw [Fintype.card_fin]; exact Equal.enough k hk
  have hc : Balanced (power (Equal.H k) h) :=
    ((Equal.profile.sharp (J := Fin k) hq).powered
      (Tree.mask_once _ _ Equal.profile.clean) h).low.balanced
  exact ⟨coins_of_tree hl,fun _ he hh => mix_guess hc ha he hh⟩

theorem M.seeds (h : ℕ) :
    ∃ f : Cube (Fin (M.N (2^400000) h)) → Bool,
      Balanced f ∧ Nonempty (Partition f (M.D h)) ∧ avgCoins f (M.price h) := by
  obtain ⟨f,hb,hp,ht,_⟩ := M.uniform_hard h
  exact ⟨f,hb,hp,coins_of_tree ht⟩

theorem Word.seeds (h : ℕ) :
    ∃ f : Cube (Fin ((h+1)*4^h)) → Bool,
      Balanced f ∧ Nonempty (Partition f ((h+1)*3^h)) ∧ avgCoins f ((7/2)^h) := by
  obtain ⟨f,hb,hp,ht,_⟩ := Word.explicit_hard h
  exact ⟨f,hb,hp,coins_of_tree ht⟩

end
end Hypercube
