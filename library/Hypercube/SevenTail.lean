import Hypercube.SevenMoment

namespace Hypercube.Seven

def threshold (j d : ℕ) : ℚ := 40*((d:ℚ)+32)*(35/8)^j
def budget (d : ℕ) : ℚ := 1/12*(1/8)^d

theorem threshold_one (j d : ℕ) : 1 ≤ threshold j d := by
  have hp : (1:ℚ) ≤ (35/8:ℚ)^j := one_le_pow₀ (by norm_num)
  have hd : (0:ℚ) ≤ d := Nat.cast_nonneg _
  unfold threshold
  linarith only [hp, mul_nonneg hd (zero_le_one.trans hp)]

theorem threshold_step (j d : ℕ) :
    67*threshold j (d+1) ≤ 16*threshold (j+1) d := by
  unfold threshold
  rw [Nat.cast_succ,pow_succ]
  linarith only [show 0 ≤ (35/8:ℚ)^j by positivity,
    show 0 ≤ (d:ℚ)*(35/8)^j by positivity]

theorem power_large {j d n : ℕ} (h : threshold j d < n) :
    (256:ℚ)^(d+1) ≤ (1+(1/4)/(35/8)^j)^n := by
  let z := (35/8:ℚ)^j
  let m := ⌈4*z⌉₊
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hm : (m:ℚ) ≤ 5*z := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*z by positivity),hz]
  have hc : 4*z ≤ (m:ℚ) := Nat.le_ceil _
  have hi : 2 ≤ (1+(1/4)/z)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < (1/4)/z by positivity]) _)
    have hh : 1 ≤ (m:ℚ)*((1/4)/z) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith
    linarith
  have hn : m * (8*(d+1)) ≤ n := by
    apply Nat.cast_le (α := ℚ) |>.mp
    push_cast
    change 40*((d:ℚ)+32)*z < (n:ℚ) at h
    linarith only [h,hp,mul_le_mul_of_nonneg_right hm
      (show (0:ℚ) ≤ 8*((d:ℚ)+1) by positivity)]
  rw [show (256:ℚ) = 2^8 by norm_num,← pow_mul]
  apply (pow_le_pow_left₀ (by norm_num) hi _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [show 0 ≤ (1/4)/z by positivity]) hn

theorem tail_allowance (d : ℕ) :
    2 / (256:ℚ)^(d+1) + 7*budget (d+1) ≤ budget d := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/256)
    (show (1:ℚ)/256 ≤ 1/8 by norm_num) d
  have hp : (0:ℚ) ≤ (1/8:ℚ)^d := by positivity
  unfold budget
  rw [pow_succ,pow_succ,show (2:ℚ)/(256^d*256) = (2/256)*(1/256)^d by
    rw [div_pow,one_pow]; ring]
  linarith

variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X]
    {f : (J → X) → Y}

def overflow (A : VariableCut f) (j d : ℕ) (x : J → X) : ℚ :=
  if threshold j d < (A.keep x).card then 1 else 0

theorem tail {A : VariableCut f} {j : ℕ} (h : Small A j) (d : ℕ) :
    avg (overflow A j d) + 7*budget (d+1) ≤ budget d := by
  apply le_trans _ (tail_allowance d)
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity),← Probe.scale_right]
  apply le_trans (b := pgf A (1+(1/4)/(35/8)^j))
  · apply avg_mono
    intro x
    unfold overflow
    split
    · rename_i h
      rw [one_mul]
      exact power_large h
    · rw [zero_mul]; positivity
  · linarith [h (1/4) (by norm_num) (le_refl _)]

end Hypercube.Seven
