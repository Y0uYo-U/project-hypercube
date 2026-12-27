import Hypercube.Quarter
import Mathlib.Data.Real.Basic

/-! An elementary quadratic supporting bound for the price sequence. -/
namespace Hypercube.Spread

theorem square_aux (n : ℕ) :
    (n:ℚ)^2 + 4 ≤ 2 * (2:ℚ)^n + 2/(2:ℚ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 1 ≤ (2:ℚ)^n := le_trans (by simp) (binom n)
    have he : 1 / (2:ℚ)^n ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa)
    rw [pow_succ (2:ℚ) n]
    push_cast
    have hz : 2 / ((2:ℚ)^n * 2) = 1 / (2:ℚ)^n := by ring
    rw [hz]
    rw [show 2/(2:ℚ)^n = 2*(1/(2:ℚ)^n) by ring] at ih
    linarith only [ih,he,binom n]

theorem price_error {n : ℕ} (hn : 0 < n) :
    4 * (price n)^2 - 2 * n * price n ≤ 2 := by
  let u := (2:ℚ)^n
  have hu : (1:ℚ) < u := by
    have hp : (0:ℚ) < n := by exact_mod_cast hn
    unfold u
    linarith [binom n]
  have he : price n = n*u/(2*(u-1)) := by
    change (n:ℚ)/(2*(1-1/u)) = _
    have h : 0 < u := by linarith
    rw [show 2*(1-1/u) = 2*(u-1)/u by field_simp]
    rw [div_div_eq_mul_div]
  have h : (n:ℚ)^2 + 4 ≤ 2*u + 2/u := square_aux n
  have hz : (n:ℚ)^2*u ≤ 2*(u-1)^2 := by
    have hp : 0 < u := by linarith
    have hx := mul_le_mul_of_nonneg_right h hp.le
    rw [add_mul _ (2/u),div_mul_cancel₀ _ hp.ne'] at hx
    linarith
  have hp : 0 < u-1 := by linarith
  rw [he]
  field_simp
  linarith

theorem envelope (n : ℕ) (hn : 0 < n) (S η : ℝ) (hη : 0 < η) :
    (price n : ℝ) * (S-2*n*η) ≤ S^2/(16*η)+2*η := by
  have he : 4 * (price n : ℝ)^2 - 2 * n * (price n : ℝ) ≤ 2 := by
    exact_mod_cast price_error hn
  apply sub_le_iff_le_add.mp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (S-8*η*(price n:ℝ)),
    mul_le_mul_of_nonneg_left he (sq_nonneg η)]

end Hypercube.Spread
