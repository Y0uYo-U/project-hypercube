import Hypercube.Optimum
import Mathlib.Data.Real.Basic

/-! Posterior signs in [-1,1]. The parameter m equals twice the
probability of a true bit, minus one. The virtual state at a coordinate
is either unknown, or the more likely of its two values. -/
namespace Hypercube.Preview
open Function Finset
open Optimum
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def weight (m : ℝ) : Trit → ℝ
  | none => 1-|m|
  | some false => (|m|-m)/2
  | some true => (|m|+m)/2

@[simp] theorem total (m : ℝ) : ∑ z, weight m z = 1 := by
  simp only [Fintype.sum_option,Fintype.sum_bool,weight]
  ring

theorem positive {m : ℝ} (h : |m| ≤ 1) (b : Trit) : 0 ≤ weight m b := by
  rcases b with _ | (_|_) <;> simp only [weight] <;> linarith [neg_le_abs m, le_abs_self m]

def law (v : I → ℝ) (r : Face I) := ∏ i, weight (v i) (r i)
def remaining (f : Cube I → Bool) (v : I → ℝ) :=
  ∑ r, law v r * (value f r : ℝ)
def spent (v : I → ℝ) := ∑ i, |v i|

theorem lawsum (v : I → ℝ) : ∑ r, law v r = 1 := by
  simpa only [law,total,prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : I => Trit) (fun i z => weight (v i) z)).symm

omit [DecidableEq I] in
theorem lawpos {v : I → ℝ} (hv : ∀ i, |v i| ≤ 1) (r : Face I) : 0 ≤ law v r :=
  prod_nonneg fun i _ => positive (hv i) _

theorem initial (f : Cube I → Bool) :
    remaining f (fun _ => 0) = (value f blank : ℝ) := by
  unfold remaining
  rw [sum_eq_single blank]
  · simp [law,blank,weight]
  · intro r _ hr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
    have hw : weight 0 (r i) = 0 := by
      cases e : r i with
      | none => exact (hi e).elim
      | some b => cases b <;> norm_num [weight]
    rw [law,prod_eq_zero (mem_univ i) hw,zero_mul]
  · simp

/-- Every ±1 coordinate is confirmed. -/
def confirmed (v : I → ℝ) : Face I := fun i =>
  if v i = 1 then some true else if v i = -1 then some false else none

theorem halt {f : Cube I → Bool} {v : I → ℝ}
    (h : mono f (confirmed v)) : remaining f v = 0 := by
  apply sum_eq_zero
  intro r _
  by_cases hn : law v r = 0
  · rw [hn,zero_mul]
  have hsub (x : Cube I) : fill (confirmed v) (fill r x) = fill r x := by
    funext i
    have hw : weight (v i) (r i) ≠ 0 := by
      intro he
      exact hn (prod_eq_zero (mem_univ i) he)
    by_cases hi : v i = 1
    · rcases e : r i with _|(_|_) <;> norm_num [hi,e,weight] at hw
      simp [confirmed,hi,fill,e]
    by_cases hj : v i = -1
    · rcases e : r i with _|(_|_) <;> norm_num [hj,e,weight] at hw
      norm_num [confirmed,hj,fill,e]
    simp [confirmed,fill,hi,hj]
  have hc : mono f r := by
    intro x y
    simpa only [hsub] using h (fill r x) (fill r y)
  rw [stop r hc, Rat.cast_zero, mul_zero]

def line (f : Cube I → Bool) (r : Face I) (i : I) (a : ℝ) :=
    ∑ b, weight a b * (value f (update r i b) : ℝ)

theorem change (f : Cube I → Bool) (v : I → ℝ) (i : I) (a : ℝ) :
    remaining f (update v i a) = ∑ r, law v r * line f r i a := by
  have he (r : Face I) (b : Trit) :
      law (update v i a) (update r i b) * weight (v i) (r i) =
      law v r * weight a b := by
    unfold law
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => weight (v j) (r j)) (mem_univ i)]
    have hx : (∏ j ∈ univ.erase i, weight (update v i a j) (update r i b j)) =
        ∏ j ∈ univ.erase i, weight (v j) (r j) := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hj).1]
    rw [hx,update_self,update_self]
    ring
  let F := fun (r : Face I) (b : Trit) =>
    (law (update v i a) r * weight (v i) b) * (value f r : ℝ)
  have hs := (exchange i Trit).sum_comp (fun z => F z.1 z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  change (∑ r : Face I, ∑ b : Trit, F (update r i b) (r i)) = ∑ r, ∑ b, F r b at hs
  simp only [F,he,← sum_mul,← mul_sum,total,mul_one] at hs
  unfold remaining
  rw [← hs]
  simp only [line,mul_sum,mul_assoc]

theorem spent_change (v : I → ℝ) (i : I) (a : ℝ) :
    spent (update v i a) = spent v + (|a|-|v i|) := by
  unfold spent
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => |v j|) (mem_univ i)]
  have hx : (∑ j ∈ univ.erase i, |update v i a j|) = ∑ j ∈ univ.erase i, |v j| := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [hx,update_self]
  ring

end
end Hypercube.Preview
