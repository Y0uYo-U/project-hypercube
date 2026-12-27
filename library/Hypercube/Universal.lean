import Hypercube.BiasTest

/-! Exact multiplicativity for every Boolean outer function is equivalent
to the linear lower bound for all predictors of the fixed inner function.
A single explicit family and two bias tests suffice. -/
namespace Hypercube.Prediction
open Function Tree Optimum Disjoin Probe
set_option synthInstance.maxSize 512

variable {I J D : Type} [Fintype D] [DecidableEq D] {c : ℚ} {g : Cube D → Bool}

theorem cost_nn (t : Tree D Bool) : 0 ≤ cost t := by
  rw [← avg_const (X := Cube D) 0]
  exact avg_mono fun _ => Nat.cast_nonneg _

theorem zero_price (ha : IsA g 0) : universal g 0 := by
  obtain ⟨v,hv,he⟩ := ha.1
  cases v with
  | leaf b =>
    intro I _ _ f
    rw [mul_zero,← hv]
    exact ⟨⟨.leaf (f (fun _ => b)),rfl,by simp [cost,Tree.queries]⟩,fun t _ => cost_nn t⟩
  | ask i l r =>
    have hx : 1 ≤ cost (Tree.ask i l r) := by
      rw [← avg_const (X := Cube D) 1]
      apply avg_mono
      intro x
      simp [Tree.queries]
      split <;> positivity
    linarith

theorem enough (ha : IsA g c) (h : linear g c) : universal g c := by
  have hc : 0 ≤ c := (value_eq ha) ▸ Optimum.nonneg _ _
  rcases hc.eq_or_lt with he|he
  · subst c
    exact zero_price ha
  intro I _ _ f
  exact sufficient ha he h f

omit [Fintype D] [DecidableEq D] in
theorem margin (c τ ε : ℚ) (hc : 0 < c) (hε : 0 ≤ ε) (h : τ < c*(1-2*ε)) :
    ∃ n : ℕ, 0 < n ∧ ∀ v : ℚ,
      let u := 1-zeroProb n
      τ+c*(v+2*u*ε+1-u*u) < (1+v)*c := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr h) (show 0 < 2*c by positivity))
    (show (1/2:ℚ) < 1 by norm_num)
  have hz : 0 < zeroProb (n+1) := by unfold zeroProb; positivity
  have hl : zeroProb (n+1) ≤ (1/2:ℚ)^n := by
    unfold zeroProb at hz ⊢; rw [pow_succ] at hz ⊢; linarith
  have he := (lt_div_iff₀ (show 0 < 2*c by positivity)).mp (hl.trans_lt hn)
  refine ⟨n+1,by omega,fun v => ?_⟩
  dsimp only
  linarith [mul_nonneg hc.le (sq_nonneg (zeroProb (n+1))),
    mul_nonneg (mul_nonneg hc.le hz.le) hε]

abbrev Sample (n : ℕ) := Args (Fin n × Fin (2^n))

noncomputable def test (n : ℕ) : Cube (Sample n) → Bool := tester

theorem detects (ha : IsA g c) (hc : 0 < c)
    (hf : avg (fun x => sign (g x)) = 0) (hp : ¬linear g c) :
    ∃ n : ℕ, 0 < n ∧
      value (comp (test n) g) blank < value (test n) blank * c := by
  unfold linear at hp
  push Not at hp
  obtain ⟨t,ht⟩ := hp
  have hn : 0 ≤ err g t := by
    rw [← avg_const (X := Cube D) 0]
    apply avg_mono
    intro x; split <;> norm_num
  obtain ⟨n,hn,hv⟩ := margin _ _ _ hc hn ht
  obtain ⟨v,he,hh⟩ := ha.1
  have par := shape (I := Fin n) (J := Fin (2^n)) (by simpa) (by simp)
  have hvf : avg (fun x => sign (v.eval x)) = 0 := by rwa [he]
  obtain ⟨T,hT,hcT⟩ := strategy par t v hvf
  rw [he] at hT
  rw [he,hh,Fintype.card_fin] at hcT
  refine ⟨n,hn,lt_of_le_of_lt ((attained _).2 T hT) ?_⟩
  unfold test
  rw [hcT,value_eq (tester_exact par)]
  simp only [Fintype.card_fin]
  exact hv _

def tests (g : Cube D → Bool) (c : ℚ) :=
  (∀ d, IsA (comp (biasTest d) g) (value (biasTest d) blank * c)) ∧
  (∀ n, 0 < n → IsA (comp (test n) g) (value (test n) blank * c))

theorem needed (ha : IsA g c) (h : tests g c) : linear g c := by
  have hc : 0 ≤ c := (value_eq ha) ▸ Optimum.nonneg _ _
  rcases hc.eq_or_lt with he|he
  · subst c
    intro t
    rw [zero_mul]
    exact cost_nn _
  by_contra hp
  obtain ⟨n,hn,ht⟩ := detects ha he (balance ha he h.1) hp
  exact ht.ne (value_eq (h.2 n hn))

theorem criterion (g : Cube D → Bool) :
    (universal g (value g blank) ↔ linear g (value g blank)) ∧
    (tests g (value g blank) ↔ universal g (value g blank)) := by
  have hu (h : universal g (value g blank)) : tests g (value g blank) :=
    ⟨fun _ => h _ _,fun _ _ => h _ _⟩
  have hl := needed (attained g)
  have he := enough (attained g)
  exact ⟨⟨fun h => hl (hu h),he⟩,⟨fun h => he (hl h),hu⟩⟩

end Hypercube.Prediction
