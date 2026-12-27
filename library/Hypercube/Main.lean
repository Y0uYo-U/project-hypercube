import Hypercube.Partition
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor

/-! Closed end-to-end separation on the uniform cube. -/
namespace Hypercube

/-- Induction at each depth. The new coordinates are paired then renamed. -/
theorem build_family (h : ℕ) (hp : 0 < h) :
    ∃ f : Cube (Fin (6^h)) → Bool, Nonempty (Cuts f (3^h)) ∧
      Nonempty (Certificate f ((4/13)^h)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hh : h = 0
    · subst h
      simp only [zero_add,pow_one]
      exact ⟨Six.gate, ⟨Six.cuts⟩, ⟨Six.certificate⟩⟩
    obtain ⟨f,⟨cuts⟩,⟨cert⟩⟩ := ih (by omega)
    let e : Six.I × Fin (6^h) ≃ Fin (6^(h+1)) :=
      Fintype.equivFinOfCardEq (by simp [Six.I,pow_succ',Fintype.card_prod])
    refine ⟨rename e (comp Six.gate f), ?_, ?_⟩
    · rw [pow_succ' 3 h]
      exact ⟨(Six.cuts.compose cuts).renameBy e⟩
    · rw [pow_succ' (4/13 : ℚ) h]
      exact ⟨(Six.certificate.compose cert).renameBy e⟩

theorem clear_rate (h : ℕ) (x y : ℚ) (hy : y ≤ (4/13 : ℚ)^h * x) :
    (13/4 : ℚ)^h * y ≤ x := by
  have z := mul_le_mul_of_nonneg_left hy (show 0 ≤ (13/4 : ℚ)^h by positivity)
  rw [← mul_assoc, ← mul_pow] at z
  norm_num at z
  exact z

/-- Finite distributions and deterministic trees are both quantified here.
The deterministic inequality can also be integrated over arbitrary coins. -/
theorem uniform_cube (h : ℕ) (hp : 0 < h) :
    ∃ f : Cube (Fin (6^h)) → Bool,
      Balanced f ∧ Nonempty (Partition f (3^h)) ∧
      (∀ t : Tree (Fin (6^h)) Bool,
        (13/4 : ℚ)^h * (1 - 2 * err f t) ≤ cost t) ∧
      (∀ r : RandomTree (Fin (6^h)),
        (13/4 : ℚ)^h * (1 - 2 * r.err f) ≤ r.cost) := by
  obtain ⟨f,⟨cuts⟩,⟨cert⟩⟩ := build_family h hp
  exact ⟨f,cert.balanced,⟨cuts.partition⟩,fun t => clear_rate h _ _ (cert.deterministic t),
    fun r => clear_rate h _ _ (cert.randomized r)⟩

theorem polynomial_separation (h : ℕ) (hp : 0 < h) :
    ∃ f : Cube (Fin (6^h)) → Bool,
      Balanced f ∧ Nonempty (Partition f (3^h)) ∧
      ∀ r : RandomTree (Fin (6^h)), r.err f ≤ 1/3 →
        (3 : ℚ)^(15*h) ≤ (3 * r.cost)^14 := by
  obtain ⟨f,hb,hp',_,hr⟩ := uniform_cube h hp
  refine ⟨f,hb,hp',?_⟩
  intro r he
  have e : (13/4:ℚ)^h ≤ 3 * r.cost := by
    have v := mul_le_mul_of_nonneg_left he (show 0 ≤ (13/4:ℚ)^h by positivity)
    linarith [hr r]
  calc
    (3 : ℚ)^(15*h) = ((3:ℚ)^15)^h := pow_mul _ _ _
    _ ≤ ((13/4 : ℚ)^14)^h :=
      pow_le_pow_left₀ (by positivity) (by norm_num) h
    _ = ((13/4 : ℚ)^h)^14 := by rw [← pow_mul, ← pow_mul,Nat.mul_comm]
    _ ≤ (3 * r.cost)^14 := pow_le_pow_left₀ (by positivity) e _

/-- An arbitrarily large factor over the exhibited uniform width, for
all exact deterministic adaptive trees, with the same function and cells. -/
theorem asymptotic_separation (K : ℚ) :
    ∃ (N D : ℕ) (f : Cube (Fin N) → Bool), 0 < D ∧
      Balanced f ∧ Nonempty (Partition f D) ∧
      ∀ t : Tree (Fin N) Bool, (∀ x, t.eval x = f x) → K * D < cost t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (show (1:ℚ) < 13/12 by norm_num)
  let h := n+1
  have hK : K < (13/12 : ℚ)^h := by
    apply hn.trans_le
    unfold h
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  obtain ⟨f,hb,hpart,ht,_⟩ := uniform_cube h (by unfold h; omega)
  refine ⟨6^h,3^h,f,by positivity,hb,hpart,?_⟩
  intro t he
  have hzero : err f t = 0 := by simp [err,he]
  have hl := ht t
  rw [hzero,mul_zero,sub_zero,mul_one] at hl
  have hmul := mul_lt_mul_of_pos_right hK (by positivity : (0:ℚ) < 3^h)
  rw [← mul_pow] at hmul
  push_cast
  norm_num at hmul
  exact hmul.trans_le hl

end Hypercube
