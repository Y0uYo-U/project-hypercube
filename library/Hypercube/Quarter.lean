import Hypercube.Optimum

namespace Hypercube.Spread
open Finset Function

/-- Marginal charge assigned to a cell with j remaining positions. -/
def price (j : ℕ) := (j:ℚ) / (2 * (1 - 1 / (2:ℚ)^j))

def charge : ℕ → ℚ
  | 0 => 0
  | j+1 => charge j + price (j+1)

theorem binom (j : ℕ) : (j:ℚ)+1 ≤ (2:ℚ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    push_cast
    linarith [show (0:ℚ) ≤ j by positivity]

theorem denom {j : ℕ} (hj : 0 < j) : (0:ℚ) < 2 * (1 - 1 / (2:ℚ)^j) := by
  have h : (1:ℚ) < 2^j := by
    have hn : (0:ℚ) < j := by exact_mod_cast hj
    linarith [binom j]
  exact mul_pos (by norm_num) (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by rwa [one_mul])))

theorem price_pos {j : ℕ} (hj : 0 < j) : 0 < price j :=
  div_pos (by exact_mod_cast hj) (denom hj)

theorem half {j : ℕ} (hj : 0 < j) : (j:ℚ)/2 ≤ price j := by
  unfold price
  rw [le_div_iff₀ (denom hj)]
  have h : 0 ≤ (j:ℚ) * (1/2^j) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (by positivity))
  linarith

theorem small {j : ℕ} (hj : 0 < j) : price j ≤ ((j:ℚ)+1)/2 := by
  unfold price
  rw [div_le_iff₀ (denom hj)]
  have h : ((j:ℚ)+1)/2^j ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact binom j)
  rw [show ((j:ℚ)+1)/2 * (2*(1-1/2^j)) = j+1 - (j+1)/2^j by ring]
  linarith

theorem price_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : price a ≤ price b := by
  rcases hab.eq_or_lt with h|h
  · rw [h]
  · apply (small ha).trans
    apply le_trans _ (half (ha.trans h))
    have hz : (a:ℚ)+1 ≤ (b:ℚ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

theorem charge_nonneg (j : ℕ) : 0 ≤ charge j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [charge]; exact add_nonneg ih (price_pos (Nat.succ_pos j)).le

theorem incr {j : ℕ} (hj : 0 < j) : price j ≤ (j:ℚ)/2 + j/2^j := by
  have hc : (2:ℚ) ≤ 2^j := le_trans (by
    have : (1:ℚ) ≤ j := by exact_mod_cast hj
    linarith) (binom j)
  unfold price
  rw [div_le_iff₀ (denom hj)]
  have he : ((j:ℚ)/2 + j/2^j)*(2*(1-1/2^j)) =
      j + (j:ℚ)*(2^j-2)/(2^j)^2 := by field_simp; ring
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc)) (by positivity))

theorem charge_bound (j : ℕ) :
    charge j ≤ (j:ℚ)*(j+1)/4 + 2 - ((j:ℚ)+2)/2^j := by
  induction j with
  | zero => norm_num [charge]
  | succ j ih =>
    rw [charge]
    have h := add_le_add ih (incr (Nat.succ_pos j))
    apply h.trans_eq
    rw [pow_succ]
    push_cast
    ring

end Hypercube.Spread
