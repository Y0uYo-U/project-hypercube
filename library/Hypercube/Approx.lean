import Hypercube.Greedy

namespace Hypercube.Spread
open Function Finset Optimum
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

def lost (f : Cube I → Bool) (t : Tree I Bool) (x : Cube I) : ℚ :=
  if t.eval x = f x then 0 else 1

def risk (f : Cube I → Bool) (γ : ℚ) (r : Face I) (t : Tree I Bool) :=
  rest r t + γ * condAvg r (lost f t)

theorem risk_ask (f : Cube I → Bool) (γ : ℚ) (r : Face I)
    (i : I) (hi : r i = none) (l u : Tree I Bool) :
    risk f γ r (.ask i l u) = 1 +
      (risk f γ (update r i (some false)) l +
       risk f γ (update r i (some true)) u)/2 := by
  have h := cond_split r i hi (lost f (.ask i l u))
  have hz (b : Bool) : condAvg (update r i (some b)) (lost f (.ask i l u)) =
      condAvg (update r i (some b)) (lost f (if b then u else l)) := by
    unfold condAvg
    apply congrArg avg
    funext x
    have he : fill (update r i (some b)) x i = b := by simp [fill]
    cases b <;> simp [lost,Tree.eval,he]
  rw [hz,hz] at h
  simp only [Bool.false_eq_true,if_false,if_true] at h
  unfold risk
  rw [rest_ask r i hi]
  linear_combination -γ/2 * h

theorem guess (f : Cube I → Bool) (γ : ℚ) (r : Face I) :
    ∃ t, risk f γ r t ≤ γ/2 := by
  have h : condAvg r (lost f (.leaf false)) + condAvg r (lost f (.leaf true)) = 1 := by
    unfold condAvg
    rw [← avg_add, ← avg_const (X := Cube I) 1]
    apply congrArg avg
    funext x
    cases hh : f (fill r x) <;> simp [lost,Tree.eval,hh]
  have hz (b : Bool) : rest r (.leaf b) = 0 := by simp [rest,condAvg,Tree.queries]
  have he : risk f γ r (.leaf false) + risk f γ r (.leaf true) = γ := by
    simp only [risk,hz,zero_add,← mul_add,h,mul_one]
  by_cases hc : risk f γ r (.leaf false) ≤ γ/2
  · exact ⟨_,hc⟩
  exact ⟨.leaf true,by linarith⟩

def scale (d : ℕ) := if d = 0 then (1:ℚ)/2 else price d

def linearFee (d j : ℕ) := scale d * (j:ℚ)

theorem scale_pos (d : ℕ) : 0 < scale d := by
  unfold scale
  split
  · norm_num
  · exact price_pos (by omega)

theorem slope {m d : ℕ} (hp : 0 < m) (hl : m ≤ d) (j : ℕ) (hj : m ≤ j) :
    price m ≤ linearFee d j - linearFee d (j-1) := by
  apply (price_mono hp hl).trans
  unfold linearFee scale
  rw [if_neg (by omega : d ≠ 0)]
  rw [Nat.cast_sub (show 1 ≤ j by omega)]
  push_cast
  exact le_of_eq (by ring)

def penalty (d : ℕ) := 2 * scale d * (d+1)

theorem prune (P : Cover f) (r : Face I) (d : ℕ) :
    ∃ t, risk f (penalty d) r t ≤ budget P (linearFee d) r := by
  obtain ⟨y,hy⟩ := first P r
  by_cases hz : width ((residual P r).atInput y) = 0
  · refine ⟨.leaf (f (fill r y)),?_⟩
    have he (x : Cube I) : f (fill r y) = f (fill r x) := clear (residual P r) y hz x
    have hx (x : Cube I) : lost f (.leaf (f (fill r y))) (fill r x) = 0 := by
      simp [lost,Tree.eval,he x]
    simp only [risk,rest,condAvg,Tree.queries,Nat.cast_zero,hx,avg_const,
      mul_zero,zero_add]
    unfold budget
    rw [← avg_const (X := Cube I) 0]
    exact avg_mono (fun _ => mul_nonneg (scale_pos _).le (Nat.cast_nonneg _))
  by_cases hl : width ((residual P r).atInput y) ≤ d
  · have hp := Nat.pos_of_ne_zero hz
    obtain ⟨i,hi,hc⟩ := frequent (residual P r) y hp
    have he := fresh P r y i hi
    have hlt (b : Bool) := fewer r i he b
    have hu := descent P _ r _ hy (slope hp hl) i he hc
    obtain ⟨l,h₁⟩ := prune P (update r i (some false)) d
    obtain ⟨u,h₂⟩ := prune P (update r i (some true)) d
    refine ⟨.ask i l u,?_⟩
    rw [risk_ask f _ r i he]
    linarith only [h₁,h₂,hu]
  · obtain ⟨t,ht⟩ := guess f (penalty d) r
    refine ⟨t,ht.trans ?_⟩
    unfold budget
    rw [← avg_const (X := Cube I) (penalty d/2)]
    apply avg_mono
    intro x
    have hx := hy x
    unfold penalty linearFee
    rw [show 2 * scale d * (d+1) / 2 = scale d * (d+1) by ring]
    apply mul_le_mul_of_nonneg_left _ (scale_pos _).le
    exact_mod_cast show d+1 ≤ width ((residual P r).atInput x) by omega
termination_by (univ.filter fun j => r j = none).card
decreasing_by all_goals exact hlt _

theorem trade (P : Cover f) (d : ℕ) :
    ∃ t, cost t + 2 * scale d * (d+1) * err f t ≤ scale d * scCost P := by
  obtain ⟨t,ht⟩ := prune P blank d
  rw [root] at ht
  simp only [linearFee,avg_scale] at ht
  exact ⟨t,ht⟩

theorem nonneg_cost (t : Tree I Bool) : 0 ≤ cost t := by
  rw [← avg_const (X := Cube I) 0]
  exact avg_mono fun _ => Nat.cast_nonneg _

theorem nonneg_err (f : Cube I → Bool) (t : Tree I Bool) : 0 ≤ err f t := by
  unfold err
  rw [← avg_const (X := Cube I) 0]
  apply avg_mono
  intro x
  split <;> norm_num

theorem nonneg_scCost (P : Cover f) : 0 ≤ scCost P := by
  rw [← avg_const (X := Cube I) 0]
  exact avg_mono fun _ => Nat.cast_nonneg _


theorem rate (P : Cover f) (n : ℕ) :
    ∃ t, cost t ≤ scale n * (scCost P-2*(n+1)*err f t) ∧
      2*(n+1)*err f t ≤ scCost P := by
  obtain ⟨t,ht⟩ := trade P n
  have he : cost t ≤ scale n * (scCost P-2*(n+1)*err f t) := by linarith only [ht]
  exact ⟨t,he,sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((nonneg_cost t).trans he) (scale_pos _))⟩

theorem one_tree (P : Cover f) (n : ℕ) (hn : 0 < n) :
    ∃ t, cost t + (n:ℚ)^2 * err f t ≤ (n:ℚ) * scCost P/2 ∧
      2*n*err f t ≤ scCost P := by
  obtain ⟨t,ht,he⟩ := rate P (n-1)
  have hl : scale (n-1) ≤ n/2 := by
    rcases n with _|n
    · omega
    cases n with
    | zero => norm_num [scale,price]
    | succ n =>
      rw [Nat.add_sub_cancel,scale,if_neg (by omega : n+1 ≠ 0)]
      push_cast
      simpa using small (Nat.succ_pos n)
  have hu := ht.trans (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he))
  rw [Nat.cast_sub hn] at hu he
  simp only [Nat.cast_one] at hu he
  exact ⟨t,by linarith only [hu],by linarith only [he]⟩

end Hypercube.Spread
