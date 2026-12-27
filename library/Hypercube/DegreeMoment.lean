import Hypercube.FourCore
import Hypercube.Moment

namespace Hypercube.LocalGap
open Finset Function

def q : ℚ := 2049/2048
def moment (x : A) : ℚ := q^45 / q^(16 * deg x)
def replicas := 17 * 4096

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem test_moment : avg moment ≤ 4096/4097 := by
  rw [avg,list_sum,card,Nat.cast_ofNat]
  decide +kernel

theorem tensor_decay : (avg moment)^replicas ≤ (1/2:ℚ)^17 := by
  have hp : 0 ≤ avg moment := by
    rw [← avg_const (X := A) (0:ℚ)]
    exact avg_mono fun x => by unfold moment q; positivity
  have ht : (4096/4097:ℚ)^4096 ≤ 1/2 := by
    have h := one_add_mul_le_pow (show -(2:ℚ) ≤ 1/4096 by norm_num) 4096
    have he : (2:ℚ) ≤ (1+1/4096:ℚ)^4096 := by
      exact le_trans (by norm_num) h
    rw [show (4096/4097:ℚ) = (1+1/4096:ℚ)⁻¹ by norm_num,inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply le_trans (pow_le_pow_left₀ hp test_moment _)
  rw [replicas,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) ht _

theorem penalty (m n : ℕ) :
    (m:ℚ) - n ≤ 2048 * (q^m/q^n) := by
  have hn : 0 < q^n := by unfold q; positivity
  by_cases h : n ≤ m
  · rw [div_eq_mul_inv,← pow_sub₀ q (by unfold q; norm_num) h]
    have hb := one_add_mul_le_pow (show -(2:ℚ) ≤ 1/2048 by norm_num) (m-n)
    rw [Nat.cast_sub h,show (1+1/2048:ℚ) = q by unfold q; norm_num] at hb
    linarith
  · apply le_trans (b := 0) (by exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))
    unfold q; positivity


variable {T : Type} [Fintype T] [DecidableEq T]

def degreeSum (x : T → A) := ∑ i, r (x i)
def allowance (x : T → A) : ℚ := 128 * ∏ i, moment (x i)

omit [DecidableEq T] in
theorem allowance_nn (x : T → A) : 0 ≤ allowance x := by
  unfold allowance
  exact mul_nonneg (by norm_num) (prod_nonneg fun _ _ => by unfold moment q; positivity)

omit [DecidableEq T] in
theorem gap_bound (x : T → A) :
    45*(Fintype.card T:ℚ)/16 - degreeSum x ≤ allowance x := by
  have h := penalty (45 * Fintype.card T) (∑ i, 16 * deg (x i))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h
  simp only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum] at h
  unfold allowance degreeSum moment r
  rw [prod_div_distrib,prod_const,card_univ,← pow_mul,prod_pow_eq_pow_sum,← mul_sum]
  linarith only [h]

theorem small_allowance (ht : Fintype.card T = replicas) :
    avg (allowance (T := T)) ≤ 1/1024 := by
  unfold allowance
  rw [avg_scale,avg_pi_product (fun _ => moment),prod_const,card_univ,ht]
  linarith only [tensor_decay]

end Hypercube.LocalGap
