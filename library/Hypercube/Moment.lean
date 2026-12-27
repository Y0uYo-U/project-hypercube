import Hypercube.VariableCut

namespace Hypercube
open Function Finset

variable {I J X Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- The generating function of the number of selected words. -/
def pgf {f : (J → X) → Y} (A : VariableCut f) (q : ℚ) :=
  avg fun x => q^(A.keep x).card

/-- Independence of the word and the width, with a uniform word. -/
def UniformWord {f : (J → X) → Y} (A : VariableCut f) :=
  ∀ (q : ℚ) (F : Y → ℚ), avg (fun x => q^(A.keep x).card * F (f x)) =
    pgf A q * avg F

omit [Nonempty X] in
theorem avg_pi_product (H : I → X → ℚ) :
    avg (fun x : I → X => ∏ i, H i (x i)) = ∏ i, avg (H i) := by
  have hs := Fintype.prod_sum (κ := fun _ : I => X) H
  simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ,hs]

omit [Fintype I] [DecidableEq I] [Nonempty Y] in
theorem avg_one (y : Y) : avg (fun z => if z = y then (1:ℚ) else 0) =
    1 / Fintype.card Y := by simp [avg]

omit [Nonempty Y] in
theorem uniform_point {f : (J → X) → Y} {A : VariableCut f} (H : UniformWord A)
    (q : ℚ) (S : Finset I) (y : I → Y) :
    avg (fun x : I → J → X =>
      q^(joined S (fun i => A.keep (x i))).card *
      (if f ∘ x = y then (1:ℚ) else 0)) =
      (pgf A q)^S.card / (Fintype.card (I → Y) : ℚ) := by
  let w (i : I) := if i ∈ S then q else 1
  let g (i : I) (z : J → X) := (w i)^(A.keep z).card *
        (if f z = y i then (1:ℚ) else 0)
  have he (x : I → J → X) : q^(joined S (fun i => A.keep (x i))).card *
      (if f ∘ x = y then (1:ℚ) else 0) = ∏ i, g i (x i) := by
    by_cases h : f ∘ x = y
    · have hz (i : I) : f (x i) = y i := congrFun h i
      have hc := VariableCut.joined_total S (fun i => A.keep (x i))
      have hd : (joined S (fun i => A.keep (x i))).card = ∑ i ∈ S, (A.keep (x i)).card := by
        exact_mod_cast hc
      rw [hd,if_pos h,mul_one,← prod_pow_eq_pow_sum]
      simp only [g,hz,if_true,mul_one,w,ite_pow,one_pow,← prod_filter,filter_mem_eq_inter,univ_inter]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      have hz : f (x i) ≠ y i := hi
      rw [if_neg h,mul_zero,prod_eq_zero (mem_univ i) (show g i (x i) = 0 by simp [g,hz])]
  have hv (i : I) : avg (g i) =
      (if i ∈ S then pgf A q else 1) / Fintype.card Y := by
    have hx := H (w i) (fun z => if z = y i then (1:ℚ) else 0)
    rw [avg_one] at hx
    change avg (g i) = _ at hx
    rw [hx,mul_one_div]
    by_cases hi : i ∈ S
    · simp [w,hi]
    · simp [w,hi,pgf]
  simp only [he]
  rw [avg_pi_product g]
  simp only [hv,prod_div_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]


variable {Z : Type} {f : (I → Y) → Z} {g : (J → X) → Y}

omit [Nonempty Y] in
theorem lift_indicator (A : VariableCut f) {B : VariableCut g} (H : UniformWord B)
    (q : ℚ) (F : Z → ℚ) :
    avg (fun x => q^((A.compose B).keep x).card * F (compW f g x)) =
      avg (fun y => pgf B q ^ (A.keep y).card * F (f y)) := by
  let e : (I → J → X) ≃ (I × J → X) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  let G (y : I → Y) (x : I → J → X) :=
    (q^(joined (A.keep y) (fun i => B.keep (x i))).card *
      (if g ∘ x = y then (1:ℚ) else 0)) * F (f y)
  have he (x : I → J → X) :
      q^((A.compose B).keep (e x)).card * F (compW f g (e x)) = ∑ y, G y x := by
    rw [sum_eq_single (g ∘ x)]
    · simp only [G,if_true,mul_one]; rfl
    · intro y _ hy; simp [G,Ne.symm hy]
    · simp
  have hG (y : I → Y) : avg (G y) =
      (pgf B q ^ (A.keep y).card * F (f y)) / Fintype.card (I → Y) := by
    unfold G
    rw [Probe.scale_right,uniform_point H]
    ring
  rw [← avg_equiv e]
  simp only [he]
  rw [VariableCut.sum_avg G]
  simp only [hG]
  simp only [avg,div_eq_mul_inv,← sum_mul]

omit [Nonempty Y] in
theorem pgf_compose (A : VariableCut f) {B : VariableCut g} (H : UniformWord B) (q : ℚ) :
    pgf (A.compose B) q = pgf A (pgf B q) := by
  simpa only [pgf,mul_one] using lift_indicator A H q (fun _ => 1)

omit [Nonempty Y] in
theorem UniformWord.compose [Fintype Z] {A : VariableCut f} {B : VariableCut g}
    (hA : UniformWord A) (hB : UniformWord B) : UniformWord (A.compose B) := by
  intro q F
  rw [lift_indicator A hB,pgf_compose A hB,hA]

theorem avg_pair {α β : Type} [Fintype α] [Fintype β] (H : α × β → ℚ) :
    avg H = avg (fun a => avg (fun b => H (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul,mul_inv_rev, mul_assoc]

end Hypercube
