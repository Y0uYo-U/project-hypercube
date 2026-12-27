import Hypercube.Basic

namespace Hypercube

open Finset Function
variable {I B O : Type} [Fintype I] [DecidableEq I]

/-- Swap a coordinate with an extra variable of the same type. -/
def exchange (i : I) (B : Type) : ((I → B) × B) ≃ ((I → B) × B) :=
  Involutive.toPerm (fun z => (update z.1 i z.2, z.1 i)) (by
    rintro ⟨x, b⟩
    simp)

theorem sum_exchange [Fintype B] (i : I) (f : (I → B) → B → ℚ) :
    (∑ x, ∑ b, f (update x i b) (x i)) = ∑ x, ∑ b, f x b := by
  have h := (exchange i B).sum_comp (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

def condAvg (r : Face I) (f : Cube I → ℚ) := avg (fun x => f (fill r x))

@[simp] theorem avg_const {X : Type} [Fintype X] [Nonempty X] (c : ℚ) :
    avg (fun _ : X => c) = c := by
  have pos : (0 : ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact (div_eq_iff pos.ne').mpr (mul_comm _ _)

theorem avg_sub {X : Type} [Fintype X] (f g : X → ℚ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_scale {X : Type} [Fintype X] (c : ℚ) (f : X → ℚ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem fill_blank (x : Cube I) : fill blank x = x := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem fill_full (x y : Cube I) : fill (full x) y = x := rfl
@[simp] theorem condAvg_blank (f : Cube I → ℚ) : condAvg blank f = avg f := rfl

omit [Fintype I] in
theorem fill_update (r : Face I) (x : Cube I) (i : I) (hi : r i = none) (b : Bool) :
    fill (update r i (some b)) x = fill r (update x i b) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [fill, hi]
  · simp [fill, hj]

theorem cond_split (r : Face I) (i : I) (hi : r i = none) (g : Cube I → ℚ) :
    condAvg (update r i (some false)) g + condAvg (update r i (some true)) g =
    2 * condAvg r g := by
  have h := sum_exchange i (fun x (_ : Bool) => g (fill r x))
  simp only [Fintype.sum_bool, sum_add_distrib] at h
  simp only [condAvg, avg, fill_update r _ i hi]
  rw [← add_div, add_comm, h]
  ring

/-- Root, increments, and current conditional reward of a search process. -/
def Step (rate : ℚ) (p : Face I → ℚ) : Prop :=
  ∀ r i, r i = none →
    p (update r i (some false)) + p (update r i (some true)) ≤ 2 * (p r + rate)

def Harmonic (m : Face I → ℚ) : Prop :=
  ∀ r i, r i = none →
    m (update r i (some false)) + m (update r i (some true)) = 2 * m r

def gain (rate : ℚ) (pay : Cube I → O → ℚ) (t : Tree I O) (x : Cube I) :=
  pay x (t.eval x) - rate * (t.queries x : ℚ)

theorem gain_ask (rate : ℚ) (pay : Cube I → O → ℚ) (r : Face I)
    (i : I) (a b : Tree I O) (z : Bool) (hi : r i = some z) :
    condAvg r (gain rate pay (.ask i a b)) =
    condAvg r (gain rate pay (if z then b else a)) - rate := by
  have hx : ∀ x, fill r x i = z := by intro x; simp [fill,hi]
  have e : (fun x => gain rate pay (.ask i a b) (fill r x)) =
      (fun x => gain rate pay (if z then b else a) (fill r x) - rate) := by
    funext x
    cases z <;> simp [gain, Tree.queries, Tree.eval, hx] <;> ring
  unfold condAvg
  rw [e, avg_sub, avg_const]

/-- A single-step inequality against every query controls every tree.
The predicate 'ok' allows either an exact search task with abstention or
an unrestricted real-valued (here rational) payoff with no correctness promise. -/
theorem global_gain (rate : ℚ) (hr : 0 ≤ rate) (pay : Cube I → O → ℚ)
    (ok : Cube I → O → Prop) (p : Face I → ℚ) (step : Step rate p)
    (leaf : ∀ r o, (∀ x, ok (fill r x) o) → condAvg r (fun x => pay x o) ≤ p r)
    (t : Tree I O) (r : Face I) (legal : ∀ x, ok (fill r x) (t.eval (fill r x))) :
    condAvg r (gain rate pay t) ≤ p r := by
  induction t generalizing r with
  | leaf o =>
    simpa [condAvg, gain, Tree.eval, Tree.queries] using leaf r o legal
  | ask i a b ia ib =>
    cases hi : r i with
    | some z =>
      rw [gain_ask rate pay r i a b z hi]
      have hx : ∀ x, fill r x i = z := by intro x; simp [fill,hi]
      cases z
      · simp only [Tree.eval, hx, Bool.false_eq_true, if_false] at legal
        exact (sub_le_self _ hr).trans (ia r legal)
      · simp only [Tree.eval, hx, if_true] at legal
        exact (sub_le_self _ hr).trans (ib r legal)
    | none =>
      have legal' (z : Bool) (x : Cube I) :
          ok (fill (update r i (some z)) x)
             ((if z then b else a).eval (fill (update r i (some z)) x)) := by
        have h := legal (update x i z)
        rw [← fill_update r x i hi z, Tree.eval] at h
        rw [show fill (update r i (some z)) x i = z by simp [fill]] at h
        cases z <;> exact h
      have ha := ia _ (legal' false)
      have hb := ib _ (legal' true)
      have hs := cond_split r i hi (gain rate pay (.ask i a b))
      rw [gain_ask _ _ _ _ _ _ false (update_self ..),
          gain_ask _ _ _ _ _ _ true (update_self ..)] at hs
      simp only [if_true, Bool.false_eq_true, if_false] at hs
      linarith [step r i hi]

theorem harmonic_avg (m : Face I → ℚ) (hm : Harmonic m) (r : Face I) :
    condAvg r (fun x => m (full x)) = m r := by
  let free (u : Face I) := univ.filter fun i => u i = none
  by_cases ha : ∃ i, r i = none
  · obtain ⟨i,hi⟩ := ha
    have lt (b : Bool) : (free (update r i (some b))).card < (free r).card := by
      apply card_lt_card
      constructor
      · intro j hj
        by_cases e : j = i
        · simp [free,e] at hj
        · simpa [free,e] using hj
      · intro h
        have hx := h (show i ∈ free r by simp [free,hi])
        simp [free] at hx
    have hs := cond_split r i hi (fun x => m (full x))
    rw [harmonic_avg m hm (update r i (some false)),
        harmonic_avg m hm (update r i (some true)), hm r i hi] at hs
    linarith
  · have h (x : Cube I) : full (fill r x) = r := by
      ext i
      cases e : r i with
      | none => exact (ha ⟨i,e⟩).elim
      | some b => simp [fill,full,e]
    simp [condAvg,h]
termination_by (univ.filter fun i => r i = none).card
decreasing_by all_goals exact lt _

end Hypercube
