import Hypercube.SevenLaw

/-! A rational second-order majorant for an iterated generating function. -/
namespace Hypercube.Seven

theorem branch_mono {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) : branchPG x ≤ branchPG y := by
  unfold branchPG
  linarith only [pow_le_pow_left₀ hx h 4,pow_le_pow_left₀ hx h 7]

theorem branch_bound {u : ℚ} (hu : 0 ≤ u) (hw : u ≤ 1/16) :
    branchPG (1+u) ≤ 1 + (35/8)*u + 10*u^2 := by
  have hs {a b : ℚ} (ha : a ≤ 63) (hb : b ≤ 80) : a + u*b ≤ 80 := by
    linarith only [ha,hw,mul_le_mul_of_nonneg_left hb hu]
  have he : 63+u*(63+u*(42+u*(21+u*(7+u*1)))) ≤ 80 :=
    hs (by norm_num) (hs (by norm_num) (hs (by norm_num)
        (hs (by norm_num) (hs (by norm_num) (by norm_num)))))
  unfold branchPG
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg u)]

theorem scale_bound (t : ℚ) (ht : 0 ≤ t) (hw : t ≤ 1/4) :
    branchPG (1 + t/(35/8) + (t/(35/8))^2) ≤ 1 + t + t^2 := by
  let u := t/(35/8)+(t/(35/8))^2
  have hu : 0 ≤ u := by unfold u; positivity
  have ht' : u ≤ (1/4)*t := by
    unfold u
    linarith only [ht,mul_le_mul_of_nonneg_left hw ht]
  rw [add_assoc]
  apply (branch_bound hu (by linarith)).trans
  have hp := pow_le_pow_left₀ hu ht' 2
  unfold u at *
  linarith only [hp,sq_nonneg t]

variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    {f : (J → X) → Y}

def Small (A : VariableCut f) (j : ℕ) :=
  ∀ t : ℚ, 0 ≤ t → t ≤ 1/4 → pgf A (1+t/(35/8)^j) ≤ 1+t+t^2

theorem small_step {k : ℕ} {g : (J → X) → Word.W (k+1)} {A : VariableCut g}
    {j : ℕ} (H : UniformWord A) (h : Small A j) :
    Small ((cuts k).compose A) (j+1) := by
  intro t ht hw
  rw [pgf_compose _ H,gate_pgf,pow_succ',← div_div]
  have hm := h (t/(35/8)) (by positivity) (by linarith)
  apply (branch_mono _ hm).trans (scale_bound _ ht hw)
  rw [← avg_const (X := J → X) (0:ℚ),pgf]
  exact avg_mono fun x => by positivity

end Hypercube.Seven
