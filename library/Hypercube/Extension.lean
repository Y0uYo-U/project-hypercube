import Hypercube.Certificate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs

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
