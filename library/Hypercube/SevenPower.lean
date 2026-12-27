import Hypercube.SevenHard

namespace Hypercube.Seven
open MeasureTheory

def factor (d : ℕ) := 20000*(scale d+2)

theorem factor_pos (d : ℕ) : 0 < factor d := by
  unfold factor; linarith [scale_one d]

theorem width_exponent (h d : ℕ) :
    ((D h d:ℚ) / factor d)^231 ≤ ((11/2:ℚ)^h)^200 := by
  have hs : 0 < scale d + 2 := by linarith [scale_one d]
  have hw : (D h d : ℚ)/factor d ≤ average h / 20000 := by
    rw [div_le_div_iff₀ (factor_pos d) (by norm_num)]
    unfold factor
    linarith only [(D_bound h d).2]
  apply (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (factor_pos d).le) hw _).trans
  have he := exponent h ((11/2:ℚ)^h/3) (1/3) (le_refl _) (by linarith)
  rwa [mul_div_cancel₀ _ (by norm_num : (3:ℚ) ≠ 0)] at he

theorem third (h : ℕ) (x y : ℚ) (he : y ≤ 1/3)
    (ht : (11/2:ℚ)^h*(1-2*budget 0-2*y) ≤ x) :
    ((D h 0:ℚ) / 409640000)^231 ≤ (6*x)^200 := by
  have hb : budget 0 = 1/12 := by norm_num [budget]
  have h1 : (11/2:ℚ)^h ≤ 6*x := by
    rw [hb] at ht
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (11/2:ℚ)^h by positivity)]
  rw [show (409640000:ℚ) = factor 0 by norm_num [factor,scale]]
  exact (width_exponent h 0).trans (pow_le_pow_left₀ (by positivity) h1 _)

theorem equal_1155 (h : ℕ) :
    ∃ (n w : ℕ) (g : Cube (Fin n) → Bool),
      h+2 ≤ w ∧ n ≤ w^2 ∧ Balanced g ∧ Nonempty (Partition g w) ∧
      coinBound g ((11/2)^h) (5/6) ∧
      (∀ t : Tree (Fin n) Bool, err g t ≤ 1/3 →
        ((w:ℚ)/409640000)^231 ≤ (6*cost t)^200) ∧
      (∀ r : RandomTree (Fin n), r.err g ≤ 1/3 →
        ((w:ℚ)/409640000)^231 ≤ (6*r.cost)^200) := by
  obtain ⟨g,hb,hP,hr,ht,hu⟩ := hard h 0
  rw [show 1-2*budget 0 = 5/6 by norm_num [budget]] at hr
  exact ⟨_,_,g,D_grows h 0,dimension h 0,hb,hP,hr,
    fun t he => third h _ _ he (ht t),fun r he => third h _ _ he (hu r)⟩


/-- For every fixed real error < 1/2, the dimensional, balance and equal
width requirements hold together with the exponent bound on arbitrary
independent integrable random tree families. -/
theorem all_errors (ε : ℝ) (hε : ε < 1/2) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    ∀ h : ℕ, ∃ (w : ℕ) (g : Cube (Fin ((h+1)*7^h+1)) → Bool),
      h+2 ≤ w ∧ (h+1)*7^h+1 ≤ w^2 ∧ Balanced g ∧ Nonempty (Partition g w) ∧
      ∀ {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (t : S → Tree (Fin ((h+1)*7^h+1)) Bool),
        Integrable (fun z => (err g (t z) : ℝ)) ν →
        Integrable (fun z => (cost (t z) : ℝ)) ν →
        (∫ z, (err g (t z) : ℝ) ∂ν) ≤ ε →
        ((w:ℝ)/C)^231 ≤ ((∫ z, (cost (t z) : ℝ) ∂ν) / L)^200 := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < 1-2*ε by linarith)
      (show (1:ℝ)/8 < 1 by norm_num)
  let L := (↑(1-2*budget d) : ℝ) - 2*ε
  have hL : 0 < L := by
    unfold L budget
    push_cast
    linarith
  refine ⟨factor d,L,by exact_mod_cast factor_pos d,hL,?_⟩
  intro h
  obtain ⟨g,hb,hP,hc,_⟩ := hard h d
  refine ⟨D h d,g,D_grows h d,dimension h d,hb,hP,?_⟩
  intro S _ ν _ t he ht hτ
  have h0 : 0 ≤ (((11/2:ℚ)^h):ℝ) := by positivity
  have hw : ((D h d:ℝ) / (factor d:ℝ))^231 ≤ ((((11/2:ℚ)^h):ℝ))^200 := by
    exact_mod_cast width_exponent h d
  apply hw.trans
  apply pow_le_pow_left₀ h0
  rw [le_div_iff₀ hL]
  apply le_trans _ (hc ν t he ht)
  rw [Rat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ h0
  unfold L
  linarith only [hτ]

end Hypercube.Seven
