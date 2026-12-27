import Hypercube.Construction

namespace Hypercube.M

theorem width_lower (h : ℕ) : base * 3^h ≤ D h :=
  (d_low h).trans (Nat.le_add_right _ _)

theorem width_upper (h : ℕ) :
    (D h : ℚ) / (2*base) ≤ (300004/100000 : ℚ)^h := by
  have hb : (0:ℚ) < base := by exact_mod_cast pos
  have hu (i : ℕ) : (d i : ℚ) ≤ base * (300004/100000 : ℚ)^i := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      have ht : (100000:ℚ)*d (i+1) ≤ 300004*d i := by
        exact_mod_cast (block_bounds i).2.2.2
      rw [pow_succ]
      linarith
  have hl : (b h : ℚ) ≤ d h := by exact_mod_cast (block_bounds h).2.1
  apply (div_le_iff₀ (by positivity : 0 < (2:ℚ)*base)).mpr
  rw [D,Nat.cast_add]
  linarith [hu h]

/-- The displayed bound N=(1+(h+1)F)*base*4^h is sharper.
This convenient polynomial version avoids real logarithms. -/
theorem dimension (F h : ℕ) : N F h ≤ (1+F) * D h ^ 2 := by
  have hv : h+1 ≤ 2^h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ]; omega
  have h1 : 1+(h+1)*F ≤ (1+F)*2^h := by
    have hw := Nat.mul_le_mul_right F hv
    rw [add_mul 1 F _,one_mul,Nat.mul_comm F]
    omega
  have h2 : base ≤ base^2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right base pos
  calc
    _ ≤ ((1+F)*2^h) * (base * 4^h) := Nat.mul_le_mul_right _ h1
    _ = (1+F) * (base * 8^h) := by
      rw [show 8^h = (2:ℕ)^h * 4^h by rw [← mul_pow]; rfl]
      ring
    _ ≤ (1+F) * (base^2 * 9^h) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by decide) _))
    _ = (1+F) * (base * 3^h)^2 := by
      rw [mul_pow,← pow_mul, Nat.mul_comm h 2,pow_mul]
      rfl
    _ ≤ (1+F) * D h^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_lower h) 2)

/-- Exact rational form of the exponent 57/50, with no floating point
operations. It applies at every level, even h=0. -/
theorem raise_bound (h : ℕ) (x y : ℚ) (he : y ≤ 1/3)
    (hx : price h * (1-2*y) ≤ x) :
    ((D h : ℚ) / (2*base)) ^ 57 ≤ (3*x/base)^50 := by
  have hb : (0:ℚ) < base := by exact_mod_cast pos
  have h1 : (7/2:ℚ)^h ≤ 3*x/base := by
    apply (le_div_iff₀ hb).mpr
    have hp := mul_le_mul_of_nonneg_left he (price_pos h).le
    unfold price at hp hx
    linarith
  calc
    _ ≤ ((300004/100000:ℚ)^h)^57 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) (width_upper h) _
    _ = ((300004/100000:ℚ)^57)^h := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((7/2:ℚ)^50)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((7/2:ℚ)^h)^50 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _

theorem exponent_114 (h : ℕ) :
    ∃ (n w : ℕ) (f : Cube (Fin n) → Bool),
      base * 3^h ≤ w ∧ n ≤ (1+2^400000)*w^2 ∧
      Balanced f ∧ Nonempty (Partition f w) ∧
      (∀ t : Tree (Fin n) Bool, err f t ≤ 1/3 →
        ((w : ℚ)/(2*base))^57 ≤ (3*cost t/base)^50) ∧
      (∀ r : RandomTree (Fin n), r.err f ≤ 1/3 →
        ((w : ℚ)/(2*base))^57 ≤ (3*r.cost/base)^50) := by
  obtain ⟨f,hb,hP,ht,hr⟩ := uniform_hard h
  exact ⟨_,_,f,width_lower h,dimension _ _,hb,hP,
    fun t he => raise_bound h _ _ he (ht t),fun r he => raise_bound h _ _ he (hr r)⟩

end Hypercube.M
