import Hypercube.SevenWords

namespace Hypercube.Seven

theorem wide (h : ℕ) : average h / 20000 ≤ (((20001/20000)*(35/8)):ℚ)^h := by
  have hb (k : ℕ) : (k:ℚ)+20000 ≤ 20000*(20001/20000:ℚ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℚ) k]
  have hs := mul_le_mul_of_nonneg_right
    (show (h:ℚ)+1 ≤ 20000*(20001/20000:ℚ)^h by linarith [hb h])
    (show 0 ≤ (35/8:ℚ)^h by positivity)
  rw [mul_pow,average]
  linarith

set_option maxRecDepth 8192 in
theorem comparison :
    (((20001/20000)*(35/8)):ℚ)^231 ≤ (11/2:ℚ)^200 := by norm_num

theorem exponent (h : ℕ) (x y : ℚ) (he : y ≤ 1/3)
    (hx : (11/2:ℚ)^h * (1-2*y) ≤ x) :
    (average h / 20000)^231 ≤ (3*x)^200 := by
  have h0 : 0 ≤ average h := by unfold average; positivity
  have hi : (11/2:ℚ)^h ≤ 3*x := by
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (11/2:ℚ)^h by positivity)]
  calc
    _ ≤ ((((20001/20000)*(35/8)):ℚ)^h)^231 :=
      pow_le_pow_left₀ (by positivity) (wide h) _
    _ = ((((20001/20000)*(35/8)):ℚ)^231)^h := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ ((11/2:ℚ)^200)^h := pow_le_pow_left₀ (by positivity) comparison h
    _ = ((11/2:ℚ)^h)^200 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hi _

theorem explicit_1155 (h : ℕ) :
    ∃ (f : Cube (Fin ((h+1)*7^h)) → Bool) (P : Cover f),
      Balanced f ∧ scCost P = ((h:ℚ)+1)*(35/8)^h ∧
      avgCoins f ((11/2)^h) ∧
      (∀ t : Tree (Fin ((h+1)*7^h)) Bool, err f t ≤ 1/3 →
         (scCost P/20000)^231 ≤ (3*cost t)^200) ∧
      (∀ u : RandomTree (Fin ((h+1)*7^h)), u.err f ≤ 1/3 →
         (scCost P/20000)^231 ≤ (3*u.cost)^200) := by
  obtain ⟨f,P,hs,⟨B⟩⟩ := family h
  refine ⟨f,P,B.balanced,hs,coins_of_tree (fun t => cost_lower h _ _ (B.deterministic t)),?_,?_⟩
  · intro t he
    rw [hs]
    exact exponent h _ _ he (cost_lower h _ _ (B.deterministic t))
  · intro u he
    rw [hs]
    exact exponent h _ _ he (cost_lower h _ _ (B.randomized u))

end Hypercube.Seven
