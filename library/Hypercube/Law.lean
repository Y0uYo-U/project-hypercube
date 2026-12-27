import Hypercube.Moment

/-! Finite rational laws. The only use of rationality is to exhibit
concrete feasible witnesses for a minimum over real probabilities. -/
namespace Hypercube
open Function Finset

structure Law (X : Type) [Fintype X] where
  p : X → ℚ
  nn : ∀ x, 0 ≤ p x
  one : ∑ x, p x = 1

namespace Law
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def E (P : Law X) (F : X → ℚ) := ∑ x, P.p x * F x

@[simp] theorem const (P : Law X) (c : ℚ) : P.E (fun _ => c) = c := by
  simp [E,← sum_mul,P.one]

theorem mono (P : Law X) {F G : X → ℚ} (h : ∀ x, F x ≤ G x) : P.E F ≤ P.E G :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

theorem mono_live (P : Law X) {F G : X → ℚ} (h : ∀ x, P.p x ≠ 0 → F x ≤ G x) : P.E F ≤ P.E G := by
  apply sum_le_sum
  intro i _
  by_cases hc : P.p i = 0
  · simp [hc]
  · exact mul_le_mul_of_nonneg_left (h i hc) (P.nn i)

theorem scale (P : Law X) (c : ℚ) (F : X → ℚ) :
    P.E (fun x => c * F x) = c * P.E F := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm ..

omit [DecidableEq I] in
theorem E_sum (P : Law X) (F : I → X → ℚ) :
    P.E (fun x => ∑ i, F i x) = ∑ i, P.E (F i) := by
  simp only [E,mul_sum]; rw [sum_comm]

def pi (P : I → Law X) : Law (I → X) where
  p x := ∏ i, (P i).p (x i)
  nn _ := prod_nonneg fun i _ => (P i).nn _
  one := by rw [← Fintype.prod_sum (fun i => (P i).p)]; simp [Law.one]

theorem pi_product (P : I → Law X) (F : I → X → ℚ) :
    (pi P).E (fun x => ∏ i, F i (x i)) = ∏ i, (P i).E (F i) := by
  simp only [E,pi,← prod_mul_distrib]
  rw [Fintype.prod_sum (κ := fun _ => X) (fun i x => (P i).p x * F i x)]

theorem pi_swap (P : I → Law X) (x : I → X) (i : I) (b : X) :
    (pi P).p (update x i b) * (P i).p (x i) = (pi P).p x * (P i).p b := by
  have he : ∏ j ∈ univ.erase i, (P j).p (update x i b j) =
      ∏ j ∈ univ.erase i, (P j).p (x j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp only [pi]
  rw [← mul_prod_erase _ _ (mem_univ i),he,← mul_prod_erase _ (fun j => (P j).p (x j))
    (mem_univ i),update_self]
  ring

theorem resample (P : I → Law X) (i : I) (F : (I → X) → ℚ) :
    (pi P).E F = (pi P).E (fun x => (P i).E fun b => F (update x i b)) := by
  have hs := sum_exchange i (fun x b => ((pi P).p x * (P i).p b)*F x)
  simp only [pi_swap] at hs
  simp only [E,mul_sum,← mul_assoc]
  rw [hs]
  simp only [← sum_mul,← mul_sum,Law.one,mul_one]

theorem marginal (P : I → Law X) (i : I) (F : X → ℚ) :
    (pi P).E (fun x => F (x i)) = (P i).E F := by
  rw [resample P i]
  simp only [update_self,const]

def pair (P : Law X) (Q : Law Y) : Law (X × Y) where
  p x := P.p x.1 * Q.p x.2
  nn _ := mul_nonneg (P.nn _) (Q.nn _)
  one := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,Q.one,mul_one,P.one]

theorem E_pair (P : Law X) (Q : Law Y) (F : X × Y → ℚ) :
    (P.pair Q).E F = P.E (fun x => Q.E (fun y => F (x,y))) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]

def fair (X : Type) [Fintype X] [Nonempty X] : Law X where
  p _ := 1 / (Fintype.card X : ℚ)
  nn _ := by positivity
  one := by
    simp [nsmul_eq_mul]

@[simp] theorem E_fair [Nonempty X] (F : X → ℚ) : (fair X).E F = avg F := by
  simp only [E,fair,← mul_sum,avg]; ring

theorem pi_fair [Nonempty X] : pi (fun _ : I => fair X) = fair (I → X) := by
  simp only [pi,fair,prod_const,card_univ,div_pow,one_pow,Fintype.card_fun,Nat.cast_pow]


theorem pi_test {Z : Type} [Fintype Z] [DecidableEq Z]
    (P : Law X) (Q : Law Y) (u : X → I → Z) (v : Y → I → Z)
    (h : ∀ F : I → Z → ℚ, P.E (fun x => ∏ i, F i (u x i)) =
        Q.E (fun y => ∏ i, F i (v y i))) (G : (I → Z) → ℚ) :
    P.E (fun x => G (u x)) = Q.E (fun y => G (v y)) := by
  let a (z : I → Z) (i : I) (b : Z) := if b = z i then (1:ℚ) else 0
  have he (b z : I → Z) : (∏ i, a z i (b i)) = if b = z then (1:ℚ) else 0 := by
    by_cases hc : b = z
    · simp [a,hc]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
      rw [if_neg hc,prod_eq_zero (mem_univ i) (show a z i (b i) = 0 by simp [a,hi])]
  have rep (b : I → Z) : G b = ∑ z, G z * (∏ i, a z i (b i)) := by
    simp [he]
  have aux {D : Type} [Fintype D] (R : Law D) (t : D → I → Z) :
      R.E (fun x => G (t x)) = ∑ z, G z * R.E (fun x => ∏ i, a z i (t x i)) := by
    conv => lhs; arg 2; ext x; rw [rep (t x)]
    rw [E_sum R (fun z x => G z * (∏ i, a z i (t x i)))]
    simp only [scale]
  rw [aux P u,aux Q v]
  simp only [h]

theorem pi_map [DecidableEq Y] (P : I → Law X) (Q : I → Law Y) (f : I → X → Y)
    (h : ∀ i F, (P i).E (fun x => F (f i x)) = (Q i).E F)
    (G : (I → Y) → ℚ) :
    (pi P).E (fun x => G (fun i => f i (x i))) = (pi Q).E G := by
  apply pi_test (pi P) (pi Q) (fun x i => f i (x i)) id _ G
  intro F
  rw [pi_product P (fun i z => F i (f i z))]
  simp only [id,pi_product,h]

theorem pi_pair (P : I → Law X) (Q : I → Law Y) (F : (I → X × Y) → ℚ) :
    (pi (fun i => (P i).pair (Q i))).E F =
      (pi P).E (fun x => (pi Q).E fun y => F fun i => (x i,y i)) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Y)
  apply Eq.trans _ (E_pair (pi P) (pi Q) (fun z => F (e.symm z)))
  unfold E
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  simp only [e.symm_apply_apply,pi,pair,prod_mul_distrib]
  rfl

end Law
end Hypercube
