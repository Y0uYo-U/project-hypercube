import Hypercube.Scheme
import Hypercube.MatchLocator

namespace Hypercube.M
open Finset

/-- Manuscript parameters. The common array factor F stays symbolic
until the final statement so no gigantic powers have to be evaluated. -/
def base : ℕ := 100000000000
def blockSize (w : ℕ) := (w + 99999) / 100000
def d : ℕ → ℕ
  | 0 => base
  | h+1 => 3 * (d h + blockSize (d h))
def b (h : ℕ) := blockSize (d h)
def D (h : ℕ) := d h + b h
def limit (h : ℕ) := base * 4^h
def data (F h : ℕ) := F * limit h
def n (F h : ℕ) := (1+h*F) * limit h
def N (F h : ℕ) := (1+(h+1)*F) * limit h
def rate (h : ℕ) := (2/7 : ℚ)^h / base
def price (h : ℕ) := (base : ℚ) * (7/2)^h

theorem pos : 0 < base := by decide
theorem limit_succ (h : ℕ) : limit (h+1) = 4 * limit h := by
  unfold limit; rw [pow_succ]; ring
theorem d_succ (h : ℕ) : d (h+1) = 3*D h := rfl
theorem card_final (F h : ℕ) : n F h + data F h = N F h := by
  unfold n data N; ring
theorem card_layer (F h : ℕ) : 4 * (n F h + data F h) = n F (h+1) := by
  rw [card_final]
  unfold N n; rw [limit_succ]; ring

theorem d_low (h : ℕ) : base * 3^h ≤ d h := by
  induction h with
  | zero => simp [d]
  | succ h ih =>
    rw [pow_succ,← mul_assoc,d_succ,D]
    omega

theorem d_big (h : ℕ) : 100000000000 ≤ d h :=
  (Nat.le_mul_of_pos_right base (by positivity)).trans (d_low h)

theorem block_bounds (h : ℕ) :
    1000000 ≤ b h ∧ b h ≤ d h ∧
    2 * (d h+b h+1) ≤ 400000 * b h ∧ 100000 * d (h+1) ≤ 300004 * d h := by
  have he := d_big h
  rw [d_succ,D]
  unfold b blockSize
  omega

theorem d_limit (h : ℕ) : d h ≤ limit h := by
  induction h with
  | zero => simp [d,limit]
  | succ h ih =>
    rw [limit_succ]
    have he := (block_bounds h).2.2.2
    omega

theorem rate_succ (h : ℕ) : 2/7 * rate h = rate (h+1) := by
  unfold rate; rw [pow_succ]; ring

theorem price_pos (h : ℕ) : 0 < price h := by
  have h0 := pos
  unfold price; positivity

theorem price_rate (h : ℕ) : price h * rate h = 1 := by
  have hb : (base : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold price rate
  rw [mul_div_assoc',mul_assoc,← mul_pow]
  norm_num
  exact div_self hb

theorem price_limit (h : ℕ) : price h ≤ limit h := by
  unfold price limit
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) h)
    (Nat.cast_nonneg _)

theorem rate_pos (h : ℕ) : 0 < rate h := by
  exact div_pos (pow_pos (by norm_num) _) (by exact_mod_cast pos)

theorem admits {F : ℕ} (hf : 2^400000 ≤ F) (h : ℕ)
    {I : Type} [Fintype I] [DecidableEq I]
    {f : Cube I → Bool} (P : Cuts f (d h)) :
    ∃ A : Addresses P (Fin (data F h)) (b h) (rate h),
      ∀ Q : Finset (Fin (data F h)), Q.card ≤ limit h →
        b h * (A.listOf Q).card ≤ 2 * Q.card := by
  obtain ⟨hw,hb,hk,_⟩ := block_bounds h
  have hp : 0 < F := lt_of_lt_of_le (Nat.pow_pos (by decide)) hf
  have hM : b h ≤ data F h :=
    (hb.trans (d_limit h)).trans (Nat.le_mul_of_pos_left _ hp)
  have h1 : 1 ≤ rate h * (limit h : ℚ) := by
    rw [mul_comm,← price_rate h]
    exact mul_le_mul_of_nonneg_right (price_limit h) (rate_pos h).le
  exact dense_scheme P hk (Nat.mul_le_mul_right (limit h) hf)
    (lt_of_lt_of_le (by omega) hM) hM (by omega) h1 (rate_pos h).le

end Hypercube.M
