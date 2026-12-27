import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor

/-! Six-bit separation on the uniform cube. Phase I, revision 1.
Standalone review extract. It imports Mathlib only. The two terminal
statements and their axiom reports appear at the end of this file. -/

/- Hypercube.Basic -/
/-! Definitions are for arbitrary finite coordinate names. Queries can repeat.
Uniform averages count all assignments, with no condition on the input. -/
namespace Hypercube

abbrev Cube (I : Type) := I → Bool
abbrev Face (I : Type) := I → Option Bool
def blank {I : Type} : Face I := fun _ => none
def fill {I : Type} (r : Face I) (x : Cube I) : Cube I := fun i => (r i).getD (x i)
def full {I : Type} (x : Cube I) : Face I := fun i => some (x i)
def sign (b : Bool) : ℚ := if b then 1 else -1

inductive Tree (I O : Type) where
  | leaf (o : O)
  | ask (i : I) (zero one : Tree I O)

variable {I O : Type}

def Tree.eval : Tree I O → Cube I → O
  | .leaf b, _ => b
  | .ask i a b, x => if x i then b.eval x else a.eval x

def Tree.queries : Tree I O → Cube I → ℕ
  | .leaf _, _ => 0
  | .ask i a b, x => 1 + if x i then b.queries x else a.queries x

def avg {X : Type} [Fintype X] (g : X → ℚ) : ℚ :=
  (∑ x, g x) / (Fintype.card X : ℚ)

def cost [Fintype I] [DecidableEq I] (t : Tree I O) : ℚ :=
  avg fun x => (t.queries x : ℚ)

def err [Fintype I] [DecidableEq I] (f : Cube I → Bool) (t : Tree I Bool) : ℚ :=
  avg fun x => if t.eval x = f x then 0 else 1

def Balanced [Fintype I] [DecidableEq I] (f : Cube I → Bool) : Prop :=
  2 * (Finset.univ.filter fun x => f x = true).card = Fintype.card (Cube I)

def Mem (r : Face I) (x : Cube I) : Prop :=
  ∀ i b, r i = some b → x i = b

def width [Fintype I] (r : Face I) : ℕ :=
  (Finset.univ.filter fun i => (r i).isSome).card

structure Partition [Fintype I] (f : Cube I → Bool) (D : ℕ) where
  cells : Finset (Face I)
  covers : ∀ x, ∃ r ∈ cells, Mem r x
  disjoint : ∀ r ∈ cells, ∀ s ∈ cells, ∀ x, Mem r x → Mem s x → r = s
  mono : ∀ r ∈ cells, ∀ x y, Mem r x → Mem r y → f x = f y
  sameWidth : ∀ r ∈ cells, width r = D

/-- A finite mixture makes both cost and error linear, with the same weights. -/
structure RandomTree (I : Type) where
  n : ℕ
  t : Fin n → Tree I Bool
  p : Fin n → ℚ
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1

def RandomTree.cost [Fintype I] [DecidableEq I] (r : RandomTree I) : ℚ :=
  ∑ j, r.p j * Hypercube.cost (r.t j)

def RandomTree.err [Fintype I] [DecidableEq I] (r : RandomTree I)
    (f : Cube I → Bool) : ℚ :=
  ∑ j, r.p j * Hypercube.err f (r.t j)

end Hypercube

/- Hypercube.Tree -/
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

/- Hypercube.Certificate -/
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

/- Hypercube.Six -/
/-! A six-bit gadget. The residual values on the five possible absolute
biases are 16, 28, 24, 13, 0 in units of 1/16 of a query. The kernel
checks the arithmetic for every restriction and every legal query. -/
namespace Hypercube.Six
open Function
abbrev I := Fin 6

def gate (x : Cube I) : Bool :=
  if x 0 = x 1 ∧ x 1 = x 2 then x 0
  else if x 0 = true ∧ x 1 = false then x 3
  else if x 1 = true ∧ x 2 = false then x 4
  else x 5

def keep (x : Cube I) : Finset I :=
  if x 0 = x 1 ∧ x 1 = x 2 then {0,1,2}
  else if x 0 = true ∧ x 1 = false then {0,1,3}
  else if x 1 = true ∧ x 2 = false then {1,2,4}
  else {2,0,5}

def six {α : Type} (a b c d e f : α) : I → α := fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem eta6 {α : Type} (x : I → α) : six (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  funext i; fin_cases i <;> rfl


/-- Twice the conditional probability of a one. -/
def digit : Option Bool → ℕ
  | none => 1
  | some false => 0
  | some true => 2

def used : Option Bool → ℕ
  | none => 0
  | some _ => 1

def count (r : Face I) : ℕ :=
  used (r 0) + used (r 1) + used (r 2) + used (r 3) + used (r 4) + used (r 5)

/-- Positive probability in eighths. Four disjoint events suffice:
all heads one, or a specified descent and its payload one. -/
def pos (r : Face I) : ℕ :=
  let a := digit (r 0)
  let b := digit (r 1)
  let c := digit (r 2)
  a*b*c + a*(2-b)*digit (r 3) + b*(2-c)*digit (r 4) + c*(2-a)*digit (r 5)

/-- Normalized progress in units of 1/52. -/
def credit (r : Face I) : ℕ :=
  match count r with
  | 0 => 0
  | 1 => 16
  | _ => match pos r with
    | 1 | 7 => 39
    | 2 | 6 => 28
    | 3 | 5 => 24
    | 4 => 36
    | _ => 52

def Test (r : Face I) : Prop :=
  pos r ≤ 8 ∧ 13 * pos r ≤ 52 + credit r ∧ 52 ≤ 13 * pos r + credit r ∧
    ∀ i : I, r i = none →
      pos (update r i (some false)) + pos (update r i (some true)) = 2 * pos r ∧
      credit (update r i (some false)) + credit (update r i (some true)) ≤
        2 * (credit r + 16)

instance (r : Face I) : Decidable (Test r) := by unfold Test; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ a b c d e f : Option Bool, Test (six a b c d e f) := by
  decide +kernel

theorem valid (r : Face I) : Test r := by
  exact eta6 r ▸ table (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

theorem ends : ∀ a b c d e f : Bool,
    pos (full (six a b c d e f)) = if gate (six a b c d e f) then 8 else 0 := by
  decide +kernel

def bias (r : Face I) : ℚ := (pos r : ℚ) / 4 - 1
def pot (r : Face I) : ℚ := (credit r : ℚ) / 52

def certificate : Certificate gate (4/13) where
  m := bias
  p := pot
  rate_nonneg := by norm_num
  m_blank := by rw [bias,show pos blank = 4 by decide +kernel]; norm_num
  p_blank := by rw [pot,show credit blank = 0 by decide +kernel]; norm_num
  m_full := by
    intro x
    have h := ends (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [eta6] at h
    rw [bias,h]
    cases gate x <;> norm_num [sign]
  bound := by
    intro r
    have h : (pos r : ℚ) ≤ 8 := by exact_mod_cast (valid r).1
    rw [bias,abs_le]
    constructor <;> linarith [show (0:ℚ) ≤ pos r from Nat.cast_nonneg _]
  dom := by
    intro r
    have u : 13*(pos r : ℚ) ≤ 52 + credit r := by exact_mod_cast (valid r).2.1
    have v : (52 : ℚ) ≤ 13 * pos r + credit r := by exact_mod_cast (valid r).2.2.1
    rw [bias,pot,abs_le]
    constructor <;> linarith
  fair := by
    intro r i h
    have eq : (pos (update r i (some false)) : ℚ) + pos (update r i (some true)) =
        2 * pos r := by exact_mod_cast ((valid r).2.2.2 i h).1
    unfold bias
    linarith
  step := by
    intro r i h
    have he : (credit (update r i (some false)) : ℚ) + credit (update r i (some true)) ≤
        2 * ((credit r : ℚ) + 16) := by exact_mod_cast ((valid r).2.2.2 i h).2
    unfold pot
    linarith

end Hypercube.Six

/- Hypercube.Extension -/
/-! An extension of functions on partial assignments. At coordinate i with
conditional sign mean u, reveal its preferred sign with probability |u|.
We sum over these auxiliary random restrictions algebraically. -/
namespace Hypercube
open Finset Function

abbrev Trit := Option Bool

def wt (u : ℚ) : Trit → ℚ
  | none => 1 - |u|
  | some false => (|u| - u) / 2
  | some true => (|u| + u) / 2

@[simp] theorem wt_total (u : ℚ) : ∑ b, wt u b = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [wt]
  ring

theorem wt_nonneg {u : ℚ} (hu : |u| ≤ 1) (b : Trit) : 0 ≤ wt u b := by
  rcases b with _ | (_ | _) <;> simp only [wt] <;>
    linarith [le_abs_self u, neg_le_abs u]

def center : Trit → ℚ
  | none => 0
  | some b => sign b

theorem point_wt (b : Trit) : wt (center b) b = 1 := by
  rcases b with _ | (_ | _) <;> norm_num [wt,center,sign]

variable {I : Type} [Fintype I] [DecidableEq I]

def mass (v : I → ℚ) (r : Face I) := ∏ i, wt (v i) (r i)
def extVal (v : I → ℚ) (F : Face I → ℚ) := ∑ r, mass v r * F r

theorem mass_total (v : I → ℚ) : ∑ r, mass v r = 1 := by
  simpa only [mass, wt_total, Finset.prod_const_one] using (Fintype.prod_sum (κ := fun _ : I => Trit)
    (fun i b => wt (v i) b)).symm

omit [DecidableEq I] in
theorem mass_nonneg {v : I → ℚ} (h : ∀ i, |v i| ≤ 1) (r : Face I) :
    0 ≤ mass v r := prod_nonneg fun i _ => wt_nonneg (h i) (r i)

@[simp] theorem extVal_const (v : I → ℚ) (b : ℚ) :
    extVal v (fun _ => b) = b := by
  rw [extVal, ← sum_mul, mass_total, one_mul]

theorem extVal_point (u : Face I) (F : Face I → ℚ) :
    extVal (fun i => center (u i)) F = F u := by
  unfold extVal
  rw [sum_eq_single u]
  · simp [mass,point_wt]
  · intro r _ hr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
    have h : wt (center (u i)) (r i) = 0 := by
      revert hi
      generalize r i = a
      generalize u i = b
      rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> norm_num [wt,center,sign]
    rw [mass, prod_eq_zero (mem_univ i) h, zero_mul]
  · simp

theorem extVal_abs {v : I → ℚ} (h : ∀ i, |v i| ≤ 1) {F G : Face I → ℚ}
    (hfg : ∀ r, |F r| ≤ G r) :
    |extVal v F| ≤ extVal v G := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro r _
  rw [abs_mul,abs_of_nonneg (mass_nonneg h r)]
  exact mul_le_mul_of_nonneg_left (hfg r) (mass_nonneg h r)

theorem extVal_nonneg {v : I → ℚ} (h : ∀ i, |v i| ≤ 1) {F : Face I → ℚ}
    (hf : ∀ r, 0 ≤ F r) : 0 ≤ extVal v F :=
  sum_nonneg fun r _ => mul_nonneg (mass_nonneg h r) (hf r)

/-- Change one marginal by resampling just that coordinate. -/
theorem resample (u v : I → ℚ) (i : I) (h : ∀ j, j ≠ i → u j = v j)
    (F : Face I → ℚ) :
    extVal u F =
      ∑ r, mass v r * (∑ b : Trit, wt (u i) b * F (update r i b)) := by
  have he : ∀ r : Face I, ∀ b : Trit,
      mass u (update r i b) * wt (v i) (r i) = mass v r * wt (u i) b := by
    intro r b
    unfold mass
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => wt (v j) (r j)) (mem_univ i)]
    have hx : ∏ j ∈ univ.erase i, wt (u j) (update r i b j) =
        ∏ j ∈ univ.erase i, wt (v j) (r j) := by
      apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      rw [h j hji,update_of_ne hji]
    rw [hx,update_self]
    ring
  have hs := sum_exchange i (fun r b => (mass u r * wt (v i) b) * F r)
  simp only [he, ← sum_mul, ← mul_sum, wt_total, mul_one] at hs
  unfold extVal
  rw [← hs]
  simp only [mul_sum,mul_assoc]

def lineVal (F : Face I → ℚ) (r : Face I) (i : I) (a : ℚ) :=
  ∑ b : Trit, wt a b * F (update r i b)

omit [Fintype I] in
/-- The coefficient of the linear part cancels. Only the increase of
absolute conditional bias can contribute to the second difference. -/
theorem line_identity (F : Face I → ℚ) (r : Face I) (i : I)
    {a b c : ℚ} (eq : b + c = 2*a) :
    lineVal F r i b + lineVal F r i c - 2 * lineVal F r i a =
      (|b| + |c| - 2 * |a|) *
      ((F (update r i (some false)) + F (update r i (some true))) / 2 -
         F (update r i none)) := by
  simp only [lineVal, Fintype.sum_option, Fintype.sum_bool, wt]
  linear_combination (F (update r i (some true)) - F (update r i (some false))) / 2 * eq

theorem ext_delta {v x y : I → ℚ} (F : Face I → ℚ) (i : I)
    (hx : ∀ j, j ≠ i → x j = v j) (hy : ∀ j, j ≠ i → y j = v j) :
    extVal x F + extVal y F - 2 * extVal v F =
      ∑ r, mass v r * (lineVal F r i (x i) + lineVal F r i (y i)
                           - 2 * lineVal F r i (v i)) := by
  conv_lhs =>
    rw [resample x v i hx, resample y v i hy, resample v v i (fun _ _ => rfl)]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  unfold lineVal
  ring

end Hypercube

/- Hypercube.Compose -/
namespace Hypercube
open Finset Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {a b : ℚ}

def block {α : Type} (r : I × J → α) (i : I) : J → α := fun j => r (i,j)
def comp (f : Cube I → Bool) (g : Cube J → Bool) (x : Cube (I × J)) : Bool :=
  f (fun i => g (block x i))

omit [Fintype I] [Fintype J] in
theorem block_self {α : Type} (r : I × J → α) (i : I) (j : J) (z : α) :
    block (update r (i,j) z) i = update (block r i) j z := by
  funext l
  by_cases h : l = j
  · subst l
    unfold block
    rw [update_self,update_self]
  · simp [block,h]

omit [Fintype I] [Fintype J] in
theorem block_other {α : Type} (r : I × J → α) {i k : I} (h : k ≠ i) (j : J) (z : α) :
    block (update r (i,j) z) k = block r k := by
  funext l
  simp [block,h]

theorem ext_fair {v x y : I → ℚ} {F : Face I → ℚ} (hF : Harmonic F) (i : I)
    (hx : ∀ j, j ≠ i → x j = v j) (hy : ∀ j, j ≠ i → y j = v j)
    (hm : x i + y i = 2 * v i) :
    extVal x F + extVal y F = 2 * extVal v F := by
  apply sub_eq_zero.mp
  rw [ext_delta F i hx hy]
  apply sum_eq_zero
  intro r _
  have h := hF (update r i none) i (update_self ..)
  simp only [update_idem] at h
  rw [line_identity F r i hm,h]
  ring

theorem ext_step {v x y : I → ℚ} {P : Face I → ℚ} (hP : Step a P)
    (hv : ∀ j, |v j| ≤ 1) (i : I)
    (hx : ∀ j, j ≠ i → x j = v j) (hy : ∀ j, j ≠ i → y j = v j)
    (hm : x i + y i = 2 * v i) :
    extVal x P + extVal y P - 2 * extVal v P ≤
       (|x i| + |y i| - 2 * |v i|) * a := by
  have hd : 0 ≤ |x i| + |y i| - 2 * |v i| := by
    have h := abs_add_le (x i) (y i)
    rw [hm,abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 2)] at h
    exact sub_nonneg.mpr h
  rw [ext_delta P i hx hy]
  conv_rhs => rw [← extVal_const v ((|x i| + |y i| - 2 * |v i|) * a)]
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hv r)
  rw [line_identity P r i hm]
  apply mul_le_mul_of_nonneg_left _ hd
  have h := hP (update r i none) i (update_self ..)
  simp only [update_idem] at h
  linarith

/-- Vector of means in the separate children. -/
def vec (m : Face J → ℚ) (r : Face (I × J)) : I → ℚ :=
  fun i => m (block r i)

def excess (m p : Face J → ℚ) (r : Face (I × J)) : ℚ :=
  ∑ i, (p (block r i) - |m (block r i)|)

omit [Fintype J] in
theorem excess_eq (m p : Face J → ℚ) (r : Face (I × J)) (i : I) (j : J) (z : Bool) :
    excess m p (update r (i,j) (some z)) = excess m p r -
    (p (block r i) - |m (block r i)|) +
    (p (update (block r i) j (some z)) - |m (update (block r i) j (some z))|) := by
  unfold excess
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _
    (fun l => p (block r l) - |m (block r l)|) (mem_univ i), block_self]
  rw [add_sub_cancel_right]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro l hl
  rw [block_other r (mem_erase.mp hl).1]

variable {f : Cube I → Bool} {g : Cube J → Bool}

omit [Fintype I] [Fintype J] in
theorem vec_fair (B : Certificate g b) (r : Face (I × J)) (i : I) (j : J)
    (h : r (i,j) = none) :
    vec B.m (update r (i,j) (some false)) i + vec B.m (update r (i,j) (some true)) i =
    2 * vec B.m r i := by
  simp only [vec, block_self]
  exact B.fair (block r i) j h

omit [Fintype I] [Fintype J] in
theorem vec_other (B : Certificate g b) (r : Face (I × J)) (i : I) (j : J) (z : Bool)
    (k : I) (hk : k ≠ i) :
    vec B.m (update r (i,j) (some z)) k = vec B.m r k := by
  simp only [vec,block_other r hk]

/-- Charge only for new bias in the outer extension. The excess in a child
pays for any prior work whose information has not yet been revealed. -/
def Certificate.compose (A : Certificate f a) (B : Certificate g b) :
    Certificate (comp f g) (a*b) where
  m r := extVal (vec B.m r) A.m
  p r := extVal (vec B.m r) A.p + a * excess B.m B.p r
  rate_nonneg := mul_nonneg A.rate_nonneg B.rate_nonneg
  m_blank := by
    have h : vec B.m (blank : Face (I × J)) = fun i => center (blank i) := by
      funext i
      exact B.m_blank
    rw [h, extVal_point,A.m_blank]
  p_blank := by
    have h : vec B.m (blank : Face (I × J)) = fun i => center (blank i) := by
      funext i
      exact B.m_blank
    have e : excess B.m B.p (blank : Face (I × J)) = 0 := by
      change (∑ _ : I, (B.p blank - |B.m blank|)) = 0
      simp [B.p_blank,B.m_blank]
    rw [h,extVal_point,A.p_blank,e]
    ring
  m_full x := by
    have h : vec B.m (full x) = fun i => center (full (fun k => g (block x k)) i) := by
      funext i
      exact B.m_full (block x i)
    rw [h,extVal_point,A.m_full]
    rfl
  bound r := by
    have h : ∀ i, |vec B.m r i| ≤ 1 := fun i => B.bound (block r i)
    exact (extVal_abs h (G := fun _ => 1) A.bound).trans_eq (extVal_const (vec B.m r) 1)
  dom r := by
    have h : ∀ i, |vec B.m r i| ≤ 1 := fun i => B.bound (block r i)
    refine (extVal_abs h A.dom).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg A.rate_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (B.dom _))
  fair := by
    rintro r ⟨i,j⟩ h
    exact ext_fair A.fair i (vec_other B r i j false) (vec_other B r i j true)
      (vec_fair B r i j h)
  step := by
    rintro r ⟨i,j⟩ h
    have hv : ∀ k, |vec B.m r k| ≤ 1 := fun k => B.bound (block r k)
    have he := ext_step A.step hv i (vec_other B r i j false) (vec_other B r i j true)
      (vec_fair B r i j h)
    have hp := mul_le_mul_of_nonneg_left (B.step (block r i) j h) A.rate_nonneg
    dsimp only
    rw [excess_eq,excess_eq]
    simp only [vec, block_self] at he ⊢
    linarith

end Hypercube

/- Hypercube.Partition -/
namespace Hypercube

open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D E : ℕ} {f : Cube I → Bool} {g : Cube J → Bool}

/-- Each input specifies a set. Any completion of that restriction must
specify exactly the same set, as well as the same Boolean answer. -/
structure Cuts (f : Cube I → Bool) (D : ℕ) where
  keep : Cube I → Finset I
  size : ∀ x, (keep x).card = D
  stable : ∀ x y, (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ f x = f y

def Cuts.cell (A : Cuts f D) (x : Cube I) : Face I :=
  fun i => if i ∈ A.keep x then some (x i) else none

omit [Fintype I] in
theorem Cuts.cell_eq (A : Cuts f D) (x y : Cube I) (h : Mem (A.cell x) y) :
    A.cell x = A.cell y ∧ f x = f y := by
  have he (i : I) (hi : i ∈ A.keep x) : x i = y i :=
    (h i (x i) (by simp [cell,hi])).symm
  obtain ⟨hs,hf⟩ := A.stable x y he
  refine ⟨?_,hf⟩
  funext i
  unfold cell
  rw [← hs]
  by_cases hi : i ∈ A.keep x
  · simp [hi,he i hi]
  · simp [hi]

def Cuts.partition (A : Cuts f D) : Partition f D where
  cells := univ.image A.cell
  covers x := by
    refine ⟨A.cell x,mem_image_of_mem _ (mem_univ _),?_⟩
    intro i b hb
    unfold cell at hb
    split at hb
    · exact Option.some.inj hb
    · contradiction
  disjoint := by
    intro r hr s hs x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    exact (A.cell_eq u x hx).1.trans (A.cell_eq v x hy).1.symm
  mono := by
    intro r hr x y hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    exact (A.cell_eq u x hx).2.symm.trans (A.cell_eq u y hy).2
  sameWidth := by
    intro r hr
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    have h : (univ.filter fun i => (A.cell u i).isSome) = A.keep u := by
      ext i
      by_cases hi : i ∈ A.keep u <;> simp [cell,hi]
    rw [width,h,A.size]

def joined (S : Finset I) (T : I → Finset J) : Finset (I × J) :=
  S.biUnion fun i => (T i).image (fun j => (i,j))

omit [Fintype I] [Fintype J] in
@[simp] theorem joined_mem (S : Finset I) (T : I → Finset J) (i : I) (j : J) :
    (i,j) ∈ joined S T ↔ i ∈ S ∧ j ∈ T i := by
  simp [joined]

omit [Fintype I] [Fintype J] in
theorem joined_size (S : Finset I) (T : I → Finset J) (h : ∀ i, (T i).card = E) :
    (joined S T).card = S.card * E := by
  unfold joined
  rw [card_biUnion]
  · have e (i : I) : ((T i).image fun j => (i,j)).card = E := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), h]
    simp [e]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    rintro ⟨k,l⟩ hx hy
    simp only [mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨_,_,rfl,_⟩ := hx
    obtain ⟨_,_,rfl,_⟩ := hy
    exact hij rfl

def Cuts.compose (A : Cuts f D) (B : Cuts g E) : Cuts (comp f g) (D*E) where
  keep x := joined (A.keep fun i => g (block x i)) (fun i => B.keep (block x i))
  size x := by rw [joined_size _ _ (fun i => B.size _),A.size]
  stable := by
    intro x y h
    let u : Cube I := fun i => g (block x i)
    let v : Cube I := fun i => g (block y i)
    have hb (i : I) (hi : i ∈ A.keep u) :
        B.keep (block x i) = B.keep (block y i) ∧ u i = v i := by
      apply B.stable
      intro j hj
      exact h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
    obtain ⟨ha,hf⟩ := A.stable u v (fun i hi => (hb i hi).2)
    refine ⟨?_,hf⟩
    ext ⟨i,j⟩
    change (i,j) ∈ joined (A.keep u) _ ↔ (i,j) ∈ joined (A.keep v) _
    rw [joined_mem, joined_mem, ← ha]
    by_cases hi : i ∈ A.keep u
    · simp only [(hb i hi).1]
    · simp [hi]

def rename (e : I ≃ J) (f : Cube I → Bool) (x : Cube J) := f (x ∘ e)

def Cuts.renameBy (A : Cuts f D) (e : I ≃ J) : Cuts (rename e f) D where
  keep x := (A.keep (x ∘ e)).image e
  size x := by rw [card_image_of_injective _ e.injective, A.size]
  stable x y h := by
    obtain ⟨ha,hf⟩ := A.stable (x ∘ e) (y ∘ e) fun i hi =>
      h (e i) (mem_image_of_mem _ hi)
    exact ⟨congrArg (fun s : Finset I => s.image e) ha,hf⟩

omit [Fintype I] [Fintype J] in
theorem pull_update (e : I ≃ J) (r : Face J) (j : J) (z : Bool) :
    update r j (some z) ∘ e = update (r ∘ e) (e.symm j) (some z) := by
  funext i
  by_cases hi : i = e.symm j
  · subst i
    rw [Function.comp_apply, e.apply_symm_apply, update_self, update_self]
  · have hx : e i ≠ j := mt e.apply_eq_iff_eq_symm_apply.mp hi
    simp [hi,hx]

def Certificate.renameBy {a : ℚ} (c : Certificate f a) (e : I ≃ J) :
    Certificate (rename e f) a where
  m r := c.m (r ∘ e)
  p r := c.p (r ∘ e)
  rate_nonneg := c.rate_nonneg
  m_blank := c.m_blank
  p_blank := c.p_blank
  m_full x := c.m_full (x ∘ e)
  bound r := c.bound _
  dom r := c.dom _
  fair := by
    intro r i hi
    dsimp only
    rw [pull_update,pull_update]
    exact c.fair (r ∘ e) (e.symm i) (by simp [hi])
  step := by
    intro r i hi
    dsimp only
    rw [pull_update,pull_update]
    exact c.step (r ∘ e) (e.symm i) (by simp [hi])

namespace Six

theorem size_check : ∀ a b c d e f : Bool, (keep (six a b c d e f)).card = 3 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem stable_check : ∀ a b c d e f u v w : Bool,
    let x := six a b c d e f
    let y := six u v w d e f
    (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ gate x = gate y := by
  decide +kernel

def cuts : Cuts gate 3 where
  keep := keep
  size x := by
    have h := size_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rwa [eta6] at h
  stable x y h := by
    have h0 := stable_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (y 0) (y 1) (y 2)
    dsimp only at h0
    rw [eta6] at h0
    have hm : ∀ i ∈ keep x, x i = six (y 0) (y 1) (y 2) (x 3) (x 4) (x 5) i := by
      intro i hi
      fin_cases i
      · exact h 0 hi
      · exact h 1 hi
      · exact h 2 hi
      all_goals rfl
    obtain ⟨hk,hg⟩ := h0 hm
    have eqk : keep x = keep y := hk
    refine ⟨eqk, hg.trans ?_⟩
    rw [eqk] at h
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp only [gate, six, keep] at h3 h4 h5 ⊢
    split_ifs at * <;> simp_all

end Six
end Hypercube

/- Hypercube.Locate -/
namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D E : ℕ} {a b : ℚ} {f : Cube I → Bool} {g : Cube J → Bool}
omit [Fintype I] in
theorem Cuts.cell_mem (P : Cuts f D) (x : Cube I) : Mem (P.cell x) x := by
  intro i b h
  unfold cell at h
  split at h
  · exact Option.some.inj h
  · contradiction
def fixed (r : Face I) : Finset I := univ.filter fun i => (r i).isSome

omit [DecidableEq I] in
@[simp] theorem fixed_iff (r : Face I) (i : I) : i ∈ fixed r ↔ (r i).isSome := by
  simp [fixed]
end Hypercube

/- Hypercube.Verify -/
namespace Hypercube
open Finset Function
variable {X I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem avg_mono [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
end Hypercube

/- Hypercube.Flow -/
namespace Hypercube
open Function Finset

variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]

omit [Nonempty X] in
theorem avg_add (f g : X → ℚ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

omit [Nonempty X] [Nonempty Y] in
theorem avg_equiv (e : X ≃ Y) (f : Y → ℚ) :
    avg (fun x => f (e x)) = avg f := by
  rw [avg,avg,e.sum_comp f,Fintype.card_congr e]
end Hypercube

/- Hypercube.ReadWord -/
namespace Hypercube
open Function Finset

variable {I J X Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y]

theorem resample_avg (i : I) (g : (I → X) → ℚ) :
    avg g = avg (fun x => avg (fun z => g (update x i z))) := by
  have hs := sum_exchange i (fun x (_ : X) => g x)
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold avg
  simp only [sum_const,nsmul_eq_mul,card_univ,←mul_sum] at hs
  simp only [div_eq_mul_inv,← sum_mul,hs]
  rw [mul_comm (Fintype.card X : ℚ) _,mul_assoc _ _ (Fintype.card X : ℚ)⁻¹,mul_inv_cancel₀ hc,mul_one]
end Hypercube

/- Hypercube.Measures -/
/-! The two original exact measures. Cover allows variable cell width. -/
namespace Hypercube
open Finset Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {f : Cube I → Bool} {g : Cube J → Bool} {d e : ℕ}

structure Cover (f : Cube I → Bool) where
  atInput : Cube I → Face I
  contains : ∀ x, Mem (atInput x) x
  constant : ∀ x y, Mem (atInput x) y → atInput x = atInput y ∧ f x = f y

/-- The width may vary according to the input. A face of width k occurs
with probability 2^(-k), because it includes exactly 2^(N-k) inputs. -/
def scCost (U : Cover f) := avg fun x => (width (U.atInput x) : ℚ)

def IsSC (f : Cube I → Bool) (v : ℚ) : Prop :=
  (∃ U : Cover f, scCost U = v) ∧ (∀ U : Cover f, v ≤ scCost U)

def IsA (f : Cube I → Bool) (v : ℚ) : Prop :=
  (∃ t : Tree I Bool, t.eval = f ∧ cost t = v) ∧
  (∀ t : Tree I Bool, t.eval = f → v ≤ cost t)

/-- No face of smaller codimension is monochromatic, even if it is
not part of any proposed partition. -/
def MinWidth (f : Cube I → Bool) (d : ℕ) : Prop :=
  ∀ r : Face I, (∀ x y, f (fill r x) = f (fill r y)) → d ≤ width r

omit [Fintype I] [DecidableEq I] in
theorem mem_fill (r : Face I) (x : Cube I) : Mem r (fill r x) := by
  intro i b hb; simp [fill,hb]

def Cuts.cover (P : Cuts f d) : Cover f := ⟨P.cell,P.cell_mem,P.cell_eq⟩

theorem sc_exact (P : Cuts f d) (h : MinWidth f d) : IsSC f d := by
  constructor
  · refine ⟨P.cover,?_⟩
    have hd (x : Cube I) : width (P.cover.atInput x) = d :=
      P.partition.sameWidth _ (mem_image_of_mem P.cell (mem_univ x))
    simp [scCost,hd]
  · intro U
    rw [← avg_const (X := Cube I) (d : ℚ)]
    apply avg_mono
    intro x
    have hf (y : Cube I) := (U.constant x _ (mem_fill (U.atInput x) y)).2
    exact_mod_cast h (U.atInput x) (fun y z => (hf y).symm.trans (hf z))

def factored (r : Face (I × J)) (g : Cube J → Bool) (i : I) : Option Bool :=
  if ∀ z, g (fill (block r i) z) = g (fill (block r i) (fun _ => false))
  then some (g (fill (block r i) (fun _ => false))) else none

omit [Fintype I] [DecidableEq I] in
theorem factored_realize (r : Face (I × J)) (g : Cube J → Bool) (i : I) (v : Bool) :
    ∃ y, g (fill (block r i) y) = (factored r g i).getD v := by
  unfold factored
  split
  · exact ⟨fun _ => false,rfl⟩
  · rename_i hn
    push Not at hn
    obtain ⟨z,hz⟩ := hn
    simp only [Option.getD_none]
    by_cases h : g (fill (block r i) (fun _ => false)) = v
    · exact ⟨_,h⟩
    · refine ⟨z,?_⟩
      revert hz h
      generalize g (fill (block r i) z) = c
      generalize g (fill (block r i) (fun _ => false)) = u
      cases c <;> cases u <;> cases v <;> decide

omit [Fintype I] [DecidableEq I] in
theorem lift_outer (r : Face (I × J)) (g : Cube J → Bool) (x : Cube I) :
    ∃ z : Cube (I × J), (fun i => g (block (fill r z) i)) = fill (fun i => factored r g i) x := by
  let h := fun i => factored_realize r g i (x i)
  exact ⟨fun p => Classical.choose (h p.1) p.2,funext fun i => Classical.choose_spec (h i)⟩

theorem width_blocks (r : Face (I × J)) :
    width r = ∑ i, width (block r i) := by
  have he : fixed r = joined univ (fun i => fixed (block r i)) := by
    ext ⟨i,j⟩
    simp [block]
  change (fixed r).card = ∑ i, (fixed (block r i)).card
  rw [he,joined,card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro i _ j _ h
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hi hj
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨y,_,hy⟩ := mem_image.mp hj
    exact h ((Prod.mk.inj (hx.trans hy.symm)).1)

theorem MinWidth.compose (hf : MinWidth f d) (hg : MinWidth g e) :
    MinWidth (comp f g) (d*e) := by
  intro r h
  let u : Face I := fun i => factored r g i
  have hu : d ≤ width u := by
    apply hf
    intro x y
    obtain ⟨a,ha⟩ := lift_outer r g x
    obtain ⟨b,hb⟩ := lift_outer r g y
    change f (fill (fun i => factored r g i) x) = f (fill (fun i => factored r g i) y)
    rw [← ha,← hb]
    exact h a b
  rw [width_blocks]
  apply (Nat.mul_le_mul_right e hu).trans
  change (fixed u).card * e ≤ _
  rw [show (fixed u).card * e = ∑ _ ∈ fixed u, e by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (fixed u))
    (fun i _ _ => Nat.zero_le (width (block r i))))
  apply sum_le_sum
  intro i hi
  have hi' := (fixed_iff u i).mp hi
  unfold u factored at hi'
  split at hi'
  · rename_i he
    exact hg _ (fun x y => (he x).trans (he y).symm)
  · contradiction

omit [DecidableEq I] in
theorem MinWidth.renameBy (hf : MinWidth f d) (e : I ≃ J) : MinWidth (rename e f) d := by
  intro r h
  have hw : width (r ∘ e) = width r := by
    have he : (fixed (r ∘ e)).image e = fixed r := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (fixed_iff _ _).mpr ((fixed_iff (r ∘ e) i).mp hi)
      · intro hj
        exact mem_image.mpr ⟨e.symm j,by simp_all only [fixed_iff,Function.comp_apply,
          e.apply_symm_apply],e.apply_symm_apply _⟩
    exact (card_image_of_injective _ e.injective).symm.trans (congrArg Finset.card he)
  rw [← hw]
  apply hf
  intro x y
  have he (z : Cube I) : fill r (z ∘ e.symm) ∘ e = fill (r ∘ e) z := by
    funext i; simp [fill]
  simpa only [rename,he] using h (x ∘ e.symm) (y ∘ e.symm)

end Hypercube

/- Hypercube.Implement -/
/-! An explicit construction of decision trees, to complement lower
bounds. The input to the bottom tree is fresh at each outer query. -/
namespace Hypercube
open Finset Function
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem avg_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : α → ℚ) : avg (fun z => g (e.symm z)) = avg g :=
  avg_equiv e.symm g

namespace Tree
variable {O P : Type}

def useBit (i : I) : Tree I Bool := .ask i (.leaf false) (.leaf true)

def mapCoord (e : I → J) : Tree I O → Tree J O
  | .leaf b => .leaf b
  | .ask i l r => .ask (e i) (l.mapCoord e) (r.mapCoord e)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem eval_map (e : I → J) (t : Tree I O) (x : Cube J) :
    (t.mapCoord e).eval x = t.eval (x ∘ e) := by
  induction t <;> simp_all [mapCoord,eval]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem queries_map (e : I → J) (t : Tree I O) (x : Cube J) :
    (t.mapCoord e).queries x = t.queries (x ∘ e) := by
  induction t <;> simp_all [mapCoord,queries]

theorem cost_map (e : I ≃ J) (t : Tree I O) : cost (t.mapCoord e) = cost t := by
  let a : Cube J ≃ Cube I := ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
    fun x => by funext i; simp,fun y => by funext i; simp⟩
  simp only [cost,queries_map]
  exact avg_equiv a (fun x => t.queries x)

def bind (t : Tree I O) (k : O → Tree I P) : Tree I P :=
  match t with
  | .leaf b => k b
  | .ask i l r => .ask i (l.bind k) (r.bind k)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem eval_bind (t : Tree I O) (k : O → Tree I P) (x : Cube I) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf o => rfl
  | ask i l r hl hr => cases hi : x i <;> simp [bind,eval,hi,hl,hr]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem queries_bind (t : Tree I O) (k : O → Tree I P) (x : Cube I) :
    (t.bind k).queries x = t.queries x + (k (t.eval x)).queries x := by
  induction t with
  | leaf o => simp [bind,eval,queries]
  | ask i l r hl hr => cases hi : x i <;> simp [bind,eval,queries,hi,hl,hr,add_assoc]

def plug (t : Tree I O) (u : Tree J Bool) : Tree (I × J) O :=
  match t with
  | .leaf b => .leaf b
  | .ask i l r => (u.mapCoord (fun j => (i,j))).bind
      (fun b => if b then r.plug u else l.plug u)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem eval_plug (t : Tree I O) (u : Tree J Bool) (x : Cube (I × J)) :
    (t.plug u).eval x = t.eval (fun i => u.eval (block x i)) := by
  induction t with
  | leaf o => rfl
  | ask i l r hl hr =>
    simp only [plug,eval_bind,eval_map,eval]
    change (if u.eval (block x i) then r.plug u else l.plug u).eval x = _
    split <;> assumption

def avoids (i : I) : Tree I O → Prop
  | .leaf _ => True
  | .ask j l r => i ≠ j ∧ l.avoids i ∧ r.avoids i

def once : Tree I O → Prop
  | .leaf _ => True
  | .ask i l r => l.avoids i ∧ r.avoids i ∧ l.once ∧ r.once

def expLen : Tree I O → ℚ
  | .leaf _ => 0
  | .ask _ l r => 1 + (l.expLen+r.expLen)/2

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem same_queries (t : Tree I O) (u : Tree J Bool)
    (x y : Cube (I × J)) (i : I) (h : t.avoids i) (he : ∀ k, i ≠ k → block x k = block y k) :
    (t.plug u).queries x = (t.plug u).queries y := by
  induction t with
  | leaf _ => rfl
  | ask j l r hl hr =>
    rw [avoids] at h
    simp only [plug,queries_bind,eval_map,queries_map]
    change u.queries (block x j) +
      (if u.eval (block x j) then r.plug u else l.plug u).queries x = u.queries (block y j) +
      (if u.eval (block y j) then r.plug u else l.plug u).queries y
    rw [he j h.1]
    split
    · rw [hr h.2.2]
    · rw [hl h.2.1]

end Tree

theorem avg_if_fair {X : Type} [Fintype X] [Nonempty X] (f : X → Bool)
    (hf : avg (fun x => sign (f x)) = 0) (a b : ℚ) :
    avg (fun x => if f x then b else a) = (a+b)/2 := by
  have he (x : X) : (if f x then b else a) = (a+b)/2 + ((b-a)/2)*sign (f x) := by
    cases f x <;> simp [sign] <;> ring
  simp only [he,avg_add,avg_const,avg_scale,hf,mul_zero,add_zero]

theorem avg_blocks (G : Cube (I × J) → ℚ) (i : I) :
    avg G = avg (fun x => avg (fun z => G (uncurry (update (curry x) i z)))) := by
  let e : (I → Cube J) ≃ Cube (I × J) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [← avg_equiv e G]
  exact (resample_avg i (fun x => G (uncurry x))).trans
    (avg_equiv e (fun x => avg (fun z => G (uncurry (update (curry x) i z)))))

open Tree

theorem cost_plug (t : Tree I Bool) (u : Tree J Bool)
    (hf : avg (fun y => sign (u.eval y)) = 0) (ht : t.once) :
    cost (t.plug u) = t.expLen * cost u := by
  induction t with
  | leaf b => simp [cost,plug,queries,expLen]
  | ask i l r hl hr =>
    rw [once] at ht
    let G := fun x => ((Tree.ask i l r).plug u).queries x
    have hx (x : Cube (I × J)) (z : Cube J) :
        G (uncurry (update (curry x) i z)) = u.queries z +
          if u.eval z then (r.plug u).queries x else (l.plug u).queries x := by
      let w := uncurry (update (curry x) i z)
      have he : ∀ k, i ≠ k → block w k = block x k := by
        intro k hk; funext j; simp [block,w,Ne.symm hk]
      have hw : w ∘ (fun j => (i,j)) = z := by funext j; simp [w,uncurry]
      change ((Tree.ask i l r).plug u).queries w = _
      simp only [plug,queries_bind,queries_map,eval_map,hw]
      split
      · rw [r.same_queries u w x i ht.2.1 he]
      · rw [l.same_queries u w x i ht.1 he]
    have inner (x : Cube (I × J)) :
        avg (fun z => (G (uncurry (update (curry x) i z)) : ℚ)) =
          cost u + (1/2)*(((l.plug u).queries x : ℚ) + (r.plug u).queries x) := by
      simp only [hx,Nat.cast_add,Nat.cast_ite,avg_add,avg_if_fair u.eval hf]
      unfold cost; ring
    change avg (fun x => (G x : ℚ)) = _
    rw [avg_blocks _ i]
    simp only [inner,avg_add,avg_const,avg_scale]
    change cost u + _ * (cost (l.plug u) + cost (r.plug u)) = _
    rw [hl ht.2.2.1,hr ht.2.2.2,expLen]
    ring

end Hypercube

/- Hypercube.Exact -/
namespace Hypercube
open Finset Function Tree

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {f : Cube I → Bool} {g : Cube J → Bool} {a : ℚ}

theorem cost_once (t : Tree I Bool) (ht : t.once) : cost t = t.expLen := by
  let e : I ≃ I × Unit :=
    ⟨fun i => (i,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  let u : Tree Unit Bool := useBit ()
  have hp (v : Tree I Bool) : v.plug u = v.mapCoord e := by
    induction v with
    | leaf _ => rfl
    | ask i l r hl hr =>
      change Tree.ask (e i) (l.plug u) (r.plug u) = _
      rw [hl,hr]; rfl
  have hc : cost u = 1 := by simp [u,useBit,cost,queries]
  have hf : avg (fun z => sign (u.eval z)) = 0 := by
    let b : Bool ≃ Cube Unit := ⟨fun x _ => x,fun z => z (),fun _ => rfl,fun _ => rfl⟩
    rw [← avg_equiv b]
    norm_num [avg,Fintype.sum_bool,b,u,useBit,Tree.eval,sign]
  have h := cost_plug t u hf ht
  rwa [hp,cost_map,hc,mul_one] at h

theorem err_zero {t : Tree I Bool} (h : t.eval = f) : err f t = 0 := by
  simp [err,h]

theorem Certificate.zero_mean (B : Certificate f a) : avg (fun x => sign (f x)) = 0 := by
  simpa only [condAvg_blank,B.m_blank] using B.mean blank

/-- All the data needed to iterate an exact equality. -/
structure Tight (f : Cube I → Bool) (v : ℚ) (d : ℕ) where
  low : Certificate f (1/v)
  positive : 0 < v
  faces : Cuts f d
  narrow : MinWidth f d
  tree : Tree I Bool
  computes : tree.eval = f
  value : cost tree = v

variable {v w : ℚ} {d e : ℕ}

theorem Tight.exact_cost (B : Tight f v d) : IsA f v := by
  refine ⟨⟨B.tree,B.computes,B.value⟩,?_⟩
  intro t ht
  have h := B.low.deterministic t
  rw [err_zero ht,mul_zero,sub_zero,one_div,← div_eq_inv_mul] at h
  simpa only [one_mul] using (le_div_iff₀ B.positive).mp h

theorem Tight.exact_width (B : Tight f v d) : IsSC f d := sc_exact B.faces B.narrow

namespace Six
def solve : Tree Six.I Bool :=
  .ask 0
    (.ask 2 (.ask 1 (.leaf false) (useBit 4)) (useBit 5))
    (.ask 1 (useBit 3) (.ask 2 (useBit 4) (.leaf true)))

theorem solve_once : solve.once := by
  simp [solve,useBit,Tree.once,Tree.avoids]

theorem solve_ok : solve.eval = gate := by
  have ht : ∀ a b c d e f : Bool,
      solve.eval (six a b c d e f) = gate (six a b c d e f) := by decide +kernel
  funext x
  have h := ht (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rwa [eta6] at h

theorem count_width (r : Face Six.I) : count r = width r := by
  have hu : (univ : Finset Six.I) = {0,1,2,3,4,5} := by decide +kernel
  have hs (i : Six.I) : used (r i) = if (r i).isSome then 1 else 0 := by
    cases r i <;> rfl
  simp only [count,hs,width]
  have he : (univ.filter (fun j : Six.I => (r j).isSome)).card =
      ∑ j : Six.I, if (r j).isSome then 1 else 0 := by simp
  rw [he,hu]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [add_assoc]

set_option maxHeartbeats 2000000 in
theorem narrow_finite : ∀ a b c d e f : Option Bool,
    let r := six a b c d e f
    pos r = 0 ∨ pos r = 8 → 3 ≤ count r := by
  decide +kernel

theorem narrow : MinWidth gate 3 := by
  intro r hr
  have hv := certificate.mean r
  have hconst (x : Cube Six.I) : sign (gate (fill r x)) =
      sign (gate (fill r (fun _ => false))) := congrArg sign (hr x _)
  simp only [condAvg,hconst,avg_const,certificate,bias] at hv
  have hc : pos r = 0 ∨ pos r = 8 := by
    cases he : gate (fill r (fun _ => false)) <;> rw [he] at hv <;> norm_num [sign] at hv
    · left; exact_mod_cast (show (pos r : ℚ) = 0 by linarith)
    · right; exact_mod_cast (show (pos r : ℚ) = 8 by linarith)
  have h := narrow_finite (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
  rw [eta6] at h
  rw [← count_width]
  exact h hc

def tight : Tight gate (13/4) 3 where
  low := by rw [show (1:ℚ)/(13/4) = 4/13 by norm_num]; exact certificate
  positive := by norm_num
  faces := cuts
  narrow := narrow
  tree := solve
  computes := solve_ok
  value := by rw [cost_once _ solve_once]; norm_num [solve,useBit,Tree.expLen]

end Six
end Hypercube

/- Hypercube.Powers -/
namespace Hypercube
open Function Finset Tree

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {f : Cube I → Bool} {g : Cube J → Bool} {v w : ℚ} {d e : ℕ}

/-- Exact cost and a sharp linear error tradeoff; no partition required. -/
structure Sharp (f : Cube I → Bool) (v : ℚ) where
  low : Certificate f (1/v)
  positive : 0 < v
  tree : Tree I Bool
  computes : tree.eval = f
  value : cost tree = v

def Tight.sharp (T : Tight f v d) : Sharp f v :=
  ⟨T.low,T.positive,T.tree,T.computes,T.value⟩

namespace Sharp

theorem lower (T : Sharp f v) (t : Tree I Bool) : v*(1-2*err f t) ≤ cost t := by
  have h := T.low.deterministic t
  rw [one_div,← div_eq_inv_mul] at h
  simpa only [mul_comm _ v] using (le_div_iff₀ T.positive).mp h

theorem exact_cost (T : Sharp f v) : IsA f v := by
  refine ⟨⟨T.tree,T.computes,T.value⟩,?_⟩
  intro t ht
  simpa only [err_zero ht,mul_zero,sub_zero,mul_one] using T.lower t

def compose (T : Sharp f v) (U : Sharp g w) (h : T.tree.once) : Sharp (comp f g) (v*w) where
  low := by rw [show 1/(v*w)=1/v*(1/w) by ring]; exact T.low.compose U.low
  positive := mul_pos T.positive U.positive
  tree := T.tree.plug U.tree
  computes := by
    funext x
    rw [eval_plug,T.computes,U.computes]
    rfl
  value := by
    have hm : avg (fun x => sign (U.tree.eval x)) = 0 := by rw [U.computes]; exact U.low.zero_mean
    rw [cost_plug T.tree U.tree hm h,←cost_once _ h,T.value,U.value]

def renameBy (T : Sharp f v) (e : I ≃ J) : Sharp (rename e f) v where
  low := T.low.renameBy e
  positive := T.positive
  tree := T.tree.mapCoord e
  computes := by
    funext x
    rw [eval_map,T.computes]
    rfl
  value := (cost_map e T.tree).trans T.value

end Sharp

def project (x : Cube (Fin 1)) := x 0

def projection : Sharp project 1 where
  low := by
    let m : Face (Fin 1) → ℚ := fun r => center (r 0)
    refine ⟨m,fun r => |m r|,by norm_num,rfl,abs_zero,fun x => rfl,?_,fun _ => le_refl _,?_,?_⟩
    · intro r; unfold m
      rcases r 0 with _|(_|_) <;> norm_num [center,sign]
    · intro r i hi
      fin_cases i
      change r 0 = none at hi
      norm_num [m,center,hi,sign]
    · intro r i hi
      fin_cases i
      change r 0 = none at hi
      norm_num [m,center,hi,sign]
  positive := by norm_num
  tree := useBit 0
  computes := by
    funext x; cases h : x 0 <;> simp [useBit,Tree.eval,project,h]
  value := by simp [cost,useBit,queries]

def projectionCut : Cuts project 1 where
  keep _ := {0}
  size _ := card_singleton _
  stable _ _ h := ⟨rfl,h 0 (mem_singleton_self _)⟩

theorem projectionWidth : MinWidth project 1 := by
  intro r h
  have hv := h (fun _ => true) (fun _ => false)
  have hs : 0 ∈ fixed r := by
    cases he : r 0 with
    | some b => simp [he]
    | none => simp [project,fill,he] at hv
  exact card_pos.mpr ⟨0,hs⟩

noncomputable def powEquiv (I : Type) [Fintype I] (h : ℕ) :
    I × Fin (Fintype.card I^h) ≃ Fin (Fintype.card I^(h+1)) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,pow_succ'])

/-- Depth zero is one bit; each further level is a disjoint composition,
with a harmless bijective renaming. -/
noncomputable def power (f : Cube I → Bool) : (h : ℕ) → Cube (Fin (Fintype.card I^h)) → Bool
  | 0 => project
  | h+1 => rename (powEquiv I h) (comp f (power f h))

noncomputable def Sharp.powered (T : Sharp f v) (ho : T.tree.once) (h : ℕ) :
    Sharp (power f h) (v^h) := by
  induction h with
  | zero => rw [pow_zero v]; exact projection
  | succ h ih =>
    rw [pow_succ' v]
    exact (T.compose ih ho).renameBy (powEquiv I h)

noncomputable def Tight.powered (T : Tight f v d) (ho : T.tree.once) (h : ℕ) :
    Tight (power f h) (v^h) (d^h) := by
  let S := T.sharp.powered ho h
  refine ⟨S.low,S.positive,?_,?_,S.tree,S.computes,S.value⟩
  · induction h with
    | zero => rw [pow_zero d]; exact projectionCut
    | succ h ih =>
      rw [pow_succ' d]
      exact (T.faces.compose ih).renameBy (powEquiv I h)
  · induction h with
    | zero => rw [pow_zero d]; exact projectionWidth
    | succ h ih =>
      rw [pow_succ' d]
      exact (T.narrow.compose ih).renameBy (powEquiv I h)

namespace Six

theorem exact_powers (h : ℕ) :
    Balanced (power gate h) ∧ Nonempty (Partition (power gate h) (3^h)) ∧
      MinWidth (power gate h) (3^h) ∧ IsSC (power gate h) (↑(3^h : ℕ)) ∧
      IsA (power gate h) ((13/4)^h) ∧
      ∀ t : Tree (Fin (Fintype.card Six.I^h)) Bool,
        (13/4:ℚ)^h * (1-2*err (power gate h) t) ≤ cost t := by
  let T := tight.powered solve_once h
  exact ⟨T.low.balanced,⟨T.faces.partition⟩,T.narrow,T.exact_width,T.exact_cost,T.sharp.lower⟩


/-- Both optima, with an arbitrarily large ratio. -/
theorem ratio (K : ℚ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool) (a sc : ℚ),
      Balanced f ∧ IsA f a ∧ IsSC f sc ∧ 0 < sc ∧ K*sc < a := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt K (show (1:ℚ) < 13/12 by norm_num)
  obtain ⟨hb,_,_,hw,ha,_⟩ := exact_powers h
  refine ⟨_,_,_,_,hb,ha,hw,by positivity,?_⟩
  have hz := mul_lt_mul_of_pos_right hh (by positivity : (0:ℚ) < 3^h)
  rw [←mul_pow] at hz
  push_cast
  norm_num at hz
  exact hz

end Six
end Hypercube

open Hypercube
#check Six.table
#print axioms Six.table
#check Six.tight
#print axioms Six.tight
#check Six.exact_powers
#print axioms Six.exact_powers
#check Six.ratio
#print axioms Six.ratio
