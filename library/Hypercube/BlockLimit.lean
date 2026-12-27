import Hypercube.Crown

namespace Hypercube.Renew

def F (l : ℕ) : ℚ := 6-5*(3/4)^l

theorem F_upper (l : ℕ) : F l ≤ 6 := by
  unfold F
  linarith [(show (0:ℚ) ≤ (3/4)^l by positivity)]

theorem F_lower (l : ℕ) : 1 ≤ F l := by
  have h : (3/4:ℚ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold F; linarith

theorem F_step (l : ℕ) : F (l+1) = F l + 5/4*(3/4)^l := by
  unfold F; rw [pow_succ]; ring

theorem half (l : ℕ) :
    2*F l ≤ (3:ℚ)^(l+1)*(5/4*(3/4)^l) := by
  rcases l with _|(_|l)
  · norm_num [F]
  · norm_num [F]
  have h : (9/4:ℚ)^2 ≤ (9/4:ℚ)^(l+2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he (n : ℕ) : (3:ℚ)^(n+1)*(5/4*(3/4)^n) = 15/4*(9/4)^n := by
    rw [pow_succ,show (9/4:ℚ) = 3*(3/4) by norm_num,mul_pow]; ring
  rw [he]
  linarith only [h,F_upper (l+2)]

theorem extras (l : ℕ) :
    2*((l:ℚ)+2)*F l ≤ s^(l+1)*(5/4*(3/4)^l) := by
  rcases l with _|(_|l)
  · norm_num [F,s]
  · norm_num [F,s]
  have ht (m : ℕ) : 12*((m:ℚ)+4) ≤ (175/32:ℚ)*(105/32)^(m+2) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ,show m+1+2 = m+2+1 by omega,pow_succ _ (m+2)]
      linarith [Nat.cast_nonneg (α := ℚ) m]
  have he (n : ℕ) : s^(n+1)*(5/4*(3/4)^n) = 175/32*(105/32)^n := by
    rw [pow_succ,show (105/32:ℚ) = s*(3/4) by norm_num [s],mul_pow]
    unfold s; ring
  rw [he]
  push_cast
  linarith only [ht l,mul_le_mul_of_nonneg_left (F_upper (l+2))
    (by positivity : 0 ≤ (l:ℚ)+4)]

def tri : ℕ → ℕ
  | 0 => 0
  | l+1 => (l+1)+tri l

theorem tri_le {h : ℕ} : ∃ l t, t+tri l = h ∧ t ≤ l := by
  induction h with
  | zero => exact ⟨0,0,rfl,le_rfl⟩
  | succ h ih =>
    obtain ⟨l,t,he,hl⟩ := ih
    by_cases hz : t = l
    · exact ⟨l+1,0,by rw [tri]; omega,Nat.zero_le _⟩
    exact ⟨l,t+1,by omega,by omega⟩

def groups (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => (n^(l+1)+2)*groups n l

theorem groups_low (n l : ℕ) : n^(tri l) ≤ groups n l := by
  induction l with
  | zero => simp [tri,groups]
  | succ l ih =>
    rw [tri,groups,pow_add]
    exact Nat.mul_le_mul (by omega) ih

theorem size_step {p : ℚ} (hp : 3 ≤ p) (l : ℕ) :
    (p^(l+1)+2)*F l ≤ F (l+1)*p^(l+1) := by
  rw [F_step]
  have hh := (half l).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hp (l+1)) (by positivity))
  linarith only [hh]

theorem groups_high (n l : ℕ) (hn : 3 ≤ n) :
    (groups n l:ℚ) ≤ F l*(n:ℚ)^tri l := by
  induction l with
  | zero => norm_num [F,tri,groups]
  | succ l ih =>
    rw [tri,groups,pow_add _ (l+1) (tri l),Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (n:ℚ)^(l+1)+2)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_step (by exact_mod_cast hn) _) (by positivity)

def scale : ℕ → ℚ
  | 0 => 1
  | l+1 => extend (s^(l+1)*scale l) (scale l) (l+1)

theorem scale_eq (l : ℕ) :
    scale (l+1) = (s^(l+1)+2*((l:ℚ)+2))*scale l := by
  rw [scale,extend,Nat.cast_succ]; ring

theorem scale_low (l : ℕ) : s^tri l ≤ scale l := by
  induction l with
  | zero => simp [tri,scale]
  | succ l ih =>
    rw [tri,scale_eq,pow_add]
    have hl := (power_one _).trans ih
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) ih
      (by unfold s; positivity) (by unfold s; positivity)

theorem scale_high (l : ℕ) : scale l ≤ F l*s^tri l := by
  induction l with
  | zero => norm_num [F,tri,scale]
  | succ l ih =>
    rw [tri,scale_eq,pow_add _ (l+1) (tri l)]
    apply (mul_le_mul_of_nonneg_left ih (by unfold s; positivity :
      0 ≤ s^(l+1)+2*((l:ℚ)+2))).trans
    rw [← mul_assoc,← mul_assoc,F_step]
    exact mul_le_mul_of_nonneg_right (by linarith only [extras l]) (by unfold s; positivity)

end Hypercube.Renew
