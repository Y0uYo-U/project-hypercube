import Hypercube.Prediction

/-! A pool is an OR of independent parities. Its success probability and
the amount invested in parities which have not yet been completely read
are sufficient for transferring a weighted Bellman inequality to raw bits. -/
namespace Hypercube.Probe
open Function Finset Disjoin
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def pool : Cube (I × J) → Bool := comp disj xorAll

noncomputable def miss (r : Face J) :=
  condAvg r fun y => if xorAll y then (0:ℚ) else 1

theorem miss_partial (r : Face J) (h : (fixed r).card < Fintype.card J) :
    miss r = 1/2 := by
  have hn : ¬(univ : Finset J) ⊆ fixed r := by
    intro hu
    rw [Subset.antisymm (subset_univ _) hu,card_univ] at h
    exact lt_irrefl _ h
  have he := avg_if_fair (fun y => xorAll (fill r y)) (xor_unseen r hn) 1 0
  simpa only [add_zero] using he

theorem miss_full (r : Face J) (h : Fintype.card J ≤ (fixed r).card) :
    miss r = 0 ∨ miss r = 1 := by
  have he : fixed r = univ := eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ])
  have hx (x : Cube J) : fill r x = fill r (fun _ => false) := by
    funext i
    have hi := (fixed_iff r i).mp (by rw [he]; exact mem_univ i)
    rcases e : r i with _|b
    · simp [e] at hi
    · simp [fill,e]
  simp only [miss,condAvg,hx,avg_const]
  split <;> simp

theorem miss_bounds (r : Face J) : 0 ≤ miss r ∧ miss r ≤ 1 ∧ (miss r = 0 ∨ 1/2 ≤ miss r) := by
  rcases lt_or_ge (fixed r).card (Fintype.card J) with h|h
  · rw [miss_partial _ h]; norm_num
  rcases miss_full r h with he|he <;> rw [he] <;> norm_num

noncomputable def prob (r : Face (I × J)) : ℚ := 1 - ∏ i, miss (block r i)
def paid (r : Face J) : ℚ :=
  if (fixed r).card = Fintype.card J then 0 else (fixed r).card
def sunk (r : Face (I × J)) : ℚ := ∑ i, paid (block r i)

omit [DecidableEq I] [DecidableEq J] in
theorem sunk_pos (r : Face (I × J)) : 0 ≤ sunk r := by
  apply sum_nonneg
  intro i _
  unfold paid; split <;> simp

omit [DecidableEq I] [DecidableEq J] in
theorem sunk_blank : sunk (blank : Face (I × J)) = 0 := by
  change (∑ _ : I, paid (blank : Face J)) = 0
  simp [paid]

omit [DecidableEq I] in
theorem prob_blank [Nonempty J] :
    prob (blank : Face (I × J)) = 1-zeroProb (Fintype.card I) := by
  have he : miss (blank : Face J) = 1/2 := miss_partial _ (by simp [Fintype.card_pos])
  change 1-(∏ _ : I, miss (blank : Face J)) = _
  simp [he,zeroProb]

theorem pool_prob (r : Face (I × J)) :
    condAvg r (fun y => if pool y then (0:ℚ) else 1) = 1-prob r := by
  let e : (I → Cube J) ≃ Cube (I × J) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  let z (i : I) (y : Cube J) := if xorAll (fill (block r i) y) then (0:ℚ) else 1
  have he (x : I → Cube J) : (if pool (fill r (e x)) then (0:ℚ) else 1) =
      ∏ i, z i (x i) := by
    change (if disj (fun i => xorAll (fill (block r i) (x i))) then (0:ℚ) else 1) = _
    by_cases hl : ∃ i, xorAll (fill (block r i) (x i)) = true
    · obtain ⟨i,hi⟩ := hl
      rw [prod_eq_zero (mem_univ i) (by simp [z,hi])]
      simp [disj,show ∃ j, xorAll (fill (block r j) (x j)) = true from ⟨i,hi⟩]
    · push Not at hl
      simp [disj,z,hl]
  rw [condAvg,← avg_equiv e,prob,sub_sub_cancel]
  simp only [he,avg]
  have hs := Fintype.prod_sum (κ := fun _ : I => Cube J) z
  rw [← hs,Fintype.card_fun,Nat.cast_pow]
  change _ = ∏ i, ((∑ y, z i y)/(Fintype.card (Cube J) : ℚ))
  rw [prod_div_distrib,prod_const,card_univ]

theorem can_true (r : Face (I × J)) (h : 0 < prob r) :
    ∃ x, pool (fill r x) = true := by
  by_contra! hn
  have he := pool_prob r
  simp [condAvg,hn] at he
  linarith

theorem can_false (r : Face (I × J)) (h : prob r < 1) :
    ∃ x, pool (fill r x) = false := by
  by_contra! hn
  have he := pool_prob r
  simp [condAvg,hn] at he
  linarith

omit [DecidableEq I] in
theorem prob_bounds (r : Face (I × J)) :
    0 ≤ prob r ∧ prob r ≤ 1 ∧
      (prob r < 1 → prob r ≤ 1-zeroProb (Fintype.card I)) := by
  let z := fun i => miss (block r i)
  have hp : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => (miss_bounds _).1
  have hu : ∏ i, z i ≤ 1 := prod_le_one (fun i _ => (miss_bounds _).1)
    (fun i _ => (miss_bounds _).2.1)
  change 0 ≤ 1-(∏ i, z i) ∧ 1-(∏ i, z i) ≤ 1 ∧
    (1-(∏ i, z i) < 1 → 1-(∏ i, z i) ≤ _)
  refine ⟨by linarith,by linarith,fun h => ?_⟩
  apply sub_le_sub_left
  have he : (1/2:ℚ)^Fintype.card I = ∏ _ : I, (1/2:ℚ) := by simp
  rw [zeroProb,he]
  apply prod_le_prod (fun _ _ => by norm_num)
  intro i hi
  refine (miss_bounds _).2.2.resolve_left fun hv => ?_
  have h0 := prod_eq_zero (f := z) hi hv
  linarith

end Hypercube.Probe
