import Hypercube.SevenSpill
namespace Hypercube.Renew
open Finset Seven

abbrev s : ℚ := 35/8
def R (t : ℚ) := 1+t+t^2

theorem R_mono {t v : ℚ} (ht : 0 ≤ t) (hv : t ≤ v) : R t ≤ R v :=
  add_le_add (by linarith) (pow_le_pow_left₀ ht hv _)

theorem R_merge {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y ≤ 1/4) :
    R x * R y ≤ R (x+y) := by
  have hh : 0 ≤ 1-x-y-x*y := by nlinarith
  unfold R
  linarith only [mul_nonneg (mul_nonneg hx hy) hh]

def cap (L : ℚ) (d : ℕ) : ℚ := 40*((d:ℚ)+32)*L
def tax (d : ℕ) : ℚ := 1/12*(1/16)^d
def extend (L U : ℚ) (b : ℕ) := L+2*((b:ℚ)+1)*U

theorem cap_one {L : ℚ} (h : 1 ≤ L) (d : ℕ) : 1 ≤ cap L d := by
  unfold cap
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (zero_le_one.trans h)]

theorem cap_step {L : ℚ} (h : 1 ≤ L) (d : ℕ) :
    67*cap L (d+1) ≤ 16*cap (s*L) d := by
  unfold cap s
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (zero_le_one.trans h)]

theorem cap_add (L U : ℚ) (hu : 1 ≤ U) (b d : ℕ) :
    cap L d + 2*cap U (d+b) ≤ cap (extend L U b) d := by
  unfold cap extend
  push_cast
  have hb : 0 ≤ (b:ℚ)*U := by exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hu)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) hb]

theorem tax_pos (d : ℕ) : 0 ≤ tax d := by unfold tax; positivity

theorem tax_step (d : ℕ) : 2/256^(d+1)+7*tax (d+1) ≤ (3/4)*tax d := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/256)
    (show (1:ℚ)/256 ≤ 1/16 by norm_num) d
  have hp : (0:ℚ) ≤ (1/16:ℚ)^d := by positivity
  unfold tax
  rw [pow_succ,pow_succ,show (2:ℚ)/(256^d*256) = (2/256)*(1/256)^d by
    rw [div_pow,one_pow]; ring]
  linarith

theorem tax_add (b d : ℕ) (hb : 1 ≤ b) :
    (3/4)*tax d+2*tax (d+b) ≤ tax d := by
  have hm : (1/16:ℚ)^(d+b) ≤ (1/16:ℚ)^(d+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hm
  unfold tax
  linarith [(show (0:ℚ) ≤ (1/16:ℚ)^d by positivity)]

theorem small_growth {n d : ℕ} {L : ℚ} (hL : 1 ≤ L) (h : cap L d < n) :
    (256:ℚ)^(d+1) ≤ (1+(1/4)/L)^n := by
  let m := ⌈4*L⌉₊
  have hp : 0 < L := by linarith
  have hm : (m:ℚ) ≤ 5*L := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*L by positivity),hL]
  have hc : 4*L ≤ (m:ℚ) := Nat.le_ceil _
  have hi : 2 ≤ (1+(1/4)/L)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < (1/4)/L by positivity]) _)
    have hh : 1 ≤ (m:ℚ)*((1/4)/L) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith
    linarith
  have hn : m * (8*(d+1)) ≤ n := by
    apply Nat.cast_le (α := ℚ) |>.mp
    push_cast
    unfold cap at h
    linarith only [h,hp,mul_le_mul_of_nonneg_right hm
      (show (0:ℚ) ≤ 8*((d:ℚ)+1) by positivity)]
  rw [show (256:ℚ) = 2^8 by norm_num,← pow_mul]
  apply (pow_le_pow_left₀ (by norm_num) hi _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [show 0 < (1/4)/L by positivity]) hn

end Hypercube.Renew
