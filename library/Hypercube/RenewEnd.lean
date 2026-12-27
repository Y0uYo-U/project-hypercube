import Hypercube.RenewFamily

namespace Hypercube.Renew
open Word

theorem num (l t : ℕ) :
    9*(7:ℚ)^(t+tri l)+1 ≤ input l t ∧ (input l t : ℚ) ≤ 55*7^(t+tri l) := by
  have hc : (7:ℚ)^tri l ≤ groups 7 l := by exact_mod_cast groups_low 7 l
  have hu := (groups_high 7 l (by decide)).trans
    (mul_le_mul_of_nonneg_right (F_upper l) (by positivity))
  norm_num only [Nat.cast_ofNat] at hu
  have he : (1:ℚ) ≤ 7^(t+tri l) := one_le_pow₀ (by norm_num)
  rw [pow_add] at he
  unfold input leafCount
  push_cast; rw [pow_add]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℚ) ≤ 7^t)]
  linarith only [he,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 7^t)]

theorem wide (l t : ℕ) : s^(t+tri l) ≤ large l t ∧ large l t ≤ 6*s^(t+tri l) := by
  rw [pow_add,large]
  have hu := (scale_high l).trans
    (mul_le_mul_of_nonneg_right (F_upper l) (by unfold s; positivity))
  constructor
  · exact mul_le_mul_of_nonneg_left (scale_low l) (by unfold s; positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (by unfold s; positivity : 0 ≤ s^t)]

def C (d : ℕ) : ℚ := 34560*((d:ℚ)+32)+2

theorem width_bds (l t d : ℕ) :
    9*s^(t+tri l)+1 ≤ width l t d ∧ (width l t d : ℚ) ≤ C d*s^(t+tri l) := by
  obtain ⟨hl,hu⟩ := wide l t
  have h1 := power_one (t+tri l)
  have h2 : 1 ≤ large l t := h1.trans hl
  have hp : 0 ≤ 16*cap (large l t) d * 9 := by linarith [cap_one h2 d]
  rw [width,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_min
    · have he : s^(t+tri l) ≤ (7:ℚ)^(t+tri l) :=
        pow_le_pow_left₀ (by norm_num [s]) (by norm_num [s]) _
      linarith only [(num l t).1,he]
    have hc := Nat.le_ceil (16*cap (large l t) d * 9)
    unfold cap at *
    linarith only [hl,h2,hc,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (zero_le_one.trans h2)]
  · apply (min_le_right ..).trans
    have hh := Nat.ceil_lt_add_one hp
    unfold cap at hh ⊢
    unfold C
    linarith only [hh,h1,hu,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℚ) d)]

theorem square (l t d : ℕ) : input l t ≤ (width l t d)^2 := by
  have he : (7:ℚ)^(t+tri l) ≤ (s^2)^(t+tri l) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num [s]) _
  rw [← pow_mul,Nat.mul_comm,pow_mul] at he
  have hl := (width_bds l t d).1
  have hu : 9*s^(t+tri l) ≤ width l t d := by linarith only [hl]
  have hp := pow_le_pow_left₀ (by unfold s; positivity) hu 2
  have hh : (input l t:ℚ) ≤ (width l t d:ℚ)^2 := by
    linarith only [(num l t).2,he,hp,sq_nonneg (s^(t+tri l))]
  exact_mod_cast hh

theorem limiting (h d : ℕ) :
    ∃ (n w : ℕ) (g : Cube (Fin n) → Bool),
      9*(7:ℚ)^h+1 ≤ n ∧ (n:ℚ) ≤ 55*7^h ∧ 9*s^h+1 ≤ w ∧ (w:ℚ) ≤ C d*s^h ∧
      n ≤ w^2 ∧ Balanced g ∧ Nonempty (Partition g w) ∧
      coinBound g ((11/2)^h) (1-2*tax d) ∧
      (∀ t : Tree (Fin n) Bool, (11/2:ℚ)^h*(1-2*tax d-2*err g t) ≤ cost t) ∧
      ∀ t : RandomTree (Fin n), (11/2:ℚ)^h*(1-2*tax d-2*t.err g) ≤ t.cost := by
  obtain ⟨l,t,rfl,ht⟩ := tri_le (h := h)
  obtain ⟨g,hb,hp,hr,ha⟩ := hard l t d ht
  exact ⟨_,_,g,(num l t).1,(num l t).2,(width_bds l t d).1,(width_bds l t d).2,
    square ..,hb,hp,hr,ha,average_affine ha⟩

end Hypercube.Renew
