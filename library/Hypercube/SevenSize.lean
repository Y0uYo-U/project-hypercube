import Hypercube.SevenTail
import Hypercube.SevenExponent

namespace Hypercube.Seven

def N (h : ℕ) := inputSize h + 1
def scale (d : ℕ) : ℚ := 640*((d:ℚ)+32)
def D (h d : ℕ) := min (N h) (⌈scale d * average h⌉₊ + 1)

theorem scale_one (d : ℕ) : 1 ≤ scale d := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℚ) d]

theorem scale_id (h d : ℕ) :
    16*threshold h d*(1+(h:ℚ)) = scale d * average h := by
  unfold scale average threshold
  ring

theorem average_one (h : ℕ) : 1 ≤ average h :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

theorem D_bound (h d : ℕ) :
    average h + 1 ≤ (D h d : ℚ) ∧
      (D h d : ℚ) ≤ (scale d+2)*average h := by
  have h1 := average_one h
  have h2 := scale_one d
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ average h by linarith)
  have h4 : 0 ≤ scale d * average h := by linarith
  rw [D,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_min
    · rw [N,inputSize]; push_cast
      unfold average
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) h) (by positivity)) _
    · linarith only [h3,Nat.le_ceil (scale d*average h)]
  · apply (min_le_right ..).trans
    linarith [Nat.ceil_lt_add_one h4]

theorem dimension (h d : ℕ) : N h ≤ (D h d)^2 := by
  have hu : (7:ℚ)^h ≤ ((35/8:ℚ)^2)^h :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul,Nat.mul_comm,pow_mul] at hu
  have hp : (h:ℚ)+1 ≤ ((h:ℚ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℚ) h]
  have hv : (N h:ℚ) ≤ (average h)^2+1 := by
    rw [N,inputSize,average,mul_pow]; push_cast
    exact add_le_add_right (mul_le_mul hp hu (by positivity) (by positivity)) _
  have hx := pow_le_pow_left₀ (show 0 ≤ average h+1 by linarith [average_one h])
    (D_bound h d).1 2
  have hz : (N h:ℚ) ≤ (D h d:ℚ)^2 := by linarith [average_one h]
  exact_mod_cast hz

theorem D_grows (h d : ℕ) : h+2 ≤ D h d := by
  have hs : (h:ℚ)+1 ≤ average h :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have he : (h:ℚ)+2 ≤ D h d := by linarith [(D_bound h d).1]
  exact_mod_cast he

end Hypercube.Seven
