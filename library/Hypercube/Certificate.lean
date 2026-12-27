import Hypercube.Tree

namespace Hypercube
open Finset Function

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The rate is a bound on the expected increase in potential per query.
A certificate covers arbitrary stopping, since potential dominates absolute
conditional bias at every restriction, not just full assignments. -/
structure Certificate (f : Cube I → Bool) (rate : ℚ) where
  m : Face I → ℚ
  p : Face I → ℚ
  rate_nonneg : 0 ≤ rate
  m_blank : m blank = 0
  p_blank : p blank = 0
  m_full : ∀ x, m (full x) = sign (f x)
  bound : ∀ r, |m r| ≤ 1
  dom : ∀ r, |m r| ≤ p r
  fair : Harmonic m
  step : Step rate p

variable {f : Cube I → Bool} {rate : ℚ}

theorem Certificate.mean (c : Certificate f rate) (r : Face I) :
    condAvg r (fun x => sign (f x)) = c.m r := by
  simpa only [c.m_full] using harmonic_avg c.m c.fair r

theorem Certificate.balanced (c : Certificate f rate) : Balanced f := by
  have h := c.mean blank
  rw [condAvg_blank,c.m_blank] at h
  have hs (x : Cube I) : sign (f x) = 2 * (if f x then 1 else 0) - 1 := by
    cases e : f x <;> norm_num [sign]
  have pos : (0 : ℚ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  simp only [avg, hs, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, card_univ, mul_one] at h
  have he := sub_eq_zero.mp ((div_eq_iff pos.ne').mp h |>.trans (zero_mul _))
  unfold Balanced
  exact_mod_cast he

theorem Certificate.deterministic (c : Certificate f rate) (t : Tree I Bool) :
    1 - 2 * err f t ≤ rate * cost t := by
  let pay : Cube I → Bool → ℚ := fun x b => sign b * sign (f x)
  have leaf : ∀ r b, (∀ _ : Cube I, True) →
      condAvg r (fun x => pay x b) ≤ c.p r := by
    intro r b _
    change avg (fun x => sign b * sign (f (fill r x))) ≤ c.p r
    rw [avg_scale]
    change sign b * condAvg r (fun x => sign (f x)) ≤ _
    rw [c.mean]
    have ha := abs_le.mp (c.dom r)
    cases b <;> simp [sign] <;> linarith
  have h := global_gain rate c.rate_nonneg pay (fun _ _ => True) c.p c.step
    leaf t blank (fun _ => trivial)
  rw [condAvg_blank, c.p_blank] at h
  have hpay : gain rate pay t = fun x =>
      (1 - 2 * (if t.eval x = f x then (0:ℚ) else 1)) - rate * t.queries x := by
    funext x
    unfold gain pay
    cases ht : t.eval x <;> cases hf : f x <;> norm_num [sign]
  rw [hpay,avg_sub,avg_sub,avg_const,avg_scale,avg_scale] at h
  exact sub_nonpos.mp h

theorem Certificate.randomized (c : Certificate f rate) (r : RandomTree I) :
    1 - 2 * r.err f ≤ rate * r.cost := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (c.deterministic (r.t j)) (r.nonneg j))
  simp only [mul_sub, mul_one, sum_sub_distrib, r.total] at h
  unfold RandomTree.err RandomTree.cost
  simp only [mul_sum]
  simpa only [mul_left_comm, mul_assoc, mul_comm] using h

end Hypercube
