import Hypercube.ProbeLeaf

namespace Hypercube.Probe
open Function Disjoin Tree Optimum

theorem powers {n : ℕ} (hn : 0 < n) :
    Params ((2:ℚ)^n) (1-zeroProb n) := by
  have hl : (2:ℚ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℚ) from by norm_num) (show 1 ≤ n from hn)
  have he : (2:ℚ)^n * zeroProb n = 1 := by
    rw [zeroProb,← mul_pow]; norm_num
  have hp : 0 < zeroProb n := by unfold zeroProb; positivity
  exact ⟨hl,by nlinarith,by linarith,by simpa⟩

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem shape (hi : 0 < Fintype.card I) (hj : Fintype.card J = 2^Fintype.card I) :
    Params (Fintype.card J) (1-zeroProb (Fintype.card I)) := by
  rw [hj,Nat.cast_pow,Nat.cast_ofNat]
  exact powers hi

local notation "L" => (Fintype.card J : ℚ)
local notation "u" => (1-zeroProb (Fintype.card I))

omit [DecidableEq I] in
theorem residual_blank [Nonempty J] (h : Params L u) :
    residual L u (blank : Face (Args (I × J))) = 1 + base L u := by
  let r : Face (I × J) := blank
  change price L u none (prob r) (prob r) (prob r) - sunk r - sunk r - sunk r = _
  simp [r,prob_blank,sunk_blank,base_price h]

theorem residual_step (h : Params L u) (r : Face (Args (I × J))) (j : Args (I × J))
    (hj : r j = none) :
    2 * residual L u r ≤ 2 + residual L u (update r j (some false)) +
      residual L u (update r j (some true)) := by
  let s := r ∘ Sum.inr
  let w := s ∘ Sum.inr
  let r0 := s ∘ Sum.inl
  let r1 := w ∘ Sum.inl
  let r2 := w ∘ Sum.inr
  let x := r (Sum.inl ())
  rcases j with ⟨⟨⟩⟩|j|j|j
  · simp only [residual,left_right,hj,update_self]
    linarith only [selector_cost L u (prob r0) (prob r1) (prob r2)]
  · simp only [residual,right_right,left_left,left_right,update_of_ne (by simp :
       (Sum.inl () : Args (I × J)) ≠ Sum.inr (Sum.inl j))]
    linarith only [pool_step r0 j hj _ (price_left h (state_pool r1) (state_pool r2) x)]
  · simp only [residual,right_right,left_left,left_right,right_left,update_of_ne (by simp :
       (Sum.inl () : Args (I × J)) ≠ Sum.inr (Sum.inr (Sum.inl j)))]
    linarith only [pool_step r1 j hj _ (price_right h (state_pool r0) (state_pool r2) x)]
  · simp only [residual,right_right,right_left,update_of_ne (by simp :
       (Sum.inl () : Args (I × J)) ≠ Sum.inr (Sum.inr (Sum.inr j)))]
    linarith only [pool_step r2 j hj _ (price_third h (state_pool r0) (state_pool r1) x)]

theorem tester_lower [Nonempty J] (h : Params L u) (t : Tree (Args (I × J)) Bool)
    (ht : t.eval = tester) : 1 + base L u ≤ cost t := by
  let pay : Cube (Args (I × J)) → Bool → ℚ := fun _ _ => 1 + base L u
  let ok : Cube (Args (I × J)) → Bool → Prop := fun x b => b = tester x
  let p (r : Face (Args (I × J))) := 1 + base L u - residual L u r
  have hs : Step 1 p := by
    intro r i hi
    unfold p
    linarith [residual_step h r i hi]
  have hz : p blank = 0 := by simp [p,residual_blank h]
  have leaf : ∀ r b, (∀ x, ok (fill r x) b) → condAvg r (fun x => pay x b) ≤ p r := by
    intro r b hb
    simp only [condAvg,pay,avg_const,p]
    linarith [residual_leaf L h r b fun x => (hb x).symm]
  have hg := global_gain 1 (by norm_num) pay ok p hs leaf t blank (fun x => congrFun ht x)
  rw [condAvg_blank,hz] at hg
  unfold gain pay at hg
  rw [avg_sub,avg_const] at hg
  simpa only [one_mul] using (sub_nonpos.mp hg)

theorem tester_bound [Nonempty J] (h : Params L u) :
    1 + base L u ≤ value (tester : Cube (Args (I × J)) → Bool) blank := by
  obtain ⟨t,ht,hc⟩ := (attained (tester : Cube (Args (I × J)) → Bool)).1
  rw [← hc]
  exact tester_lower h t ht

end Hypercube.Probe
