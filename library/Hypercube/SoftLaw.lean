import Hypercube.Local

/-! Additional elementary properties of finite laws for composing partial
information about a word. All identities are rational. -/
namespace Hypercube.Law
open Function Finset
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem add (P : Law X) (F G : X → ℚ) :
    P.E (fun x => F x + G x) = P.E F + P.E G := by
  simp only [E,mul_add,sum_add_distrib]

theorem sub (P : Law X) (F G : X → ℚ) :
    P.E (fun x => F x - G x) = P.E F - P.E G := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem mul (P : Law X) (F : X → ℚ) (c : ℚ) :
    P.E (fun x => F x * c) = P.E F * c := by
  simp only [E,← mul_assoc,← sum_mul]

theorem swap_avg (P : Law X) (F : Y → X → ℚ) :
    avg (fun y => P.E (F y)) = P.E (fun x => avg (fun y => F y x)) := by
  simp only [E,avg,div_eq_mul_inv,← mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul]

theorem abs (P : Law X) (F : X → ℚ) : |P.E F| ≤ P.E (fun x => |F x|) := by
  apply abs_le.mpr
  constructor
  · have h := P.mono (F := fun x => (-1)*|F x|) (G := F)
      (fun x => by simpa using neg_abs_le (F x))
    rwa [scale,neg_one_mul] at h
  exact P.mono fun x => le_abs_self (F x)

def mix (P : Law X) (Q : X → Law Y) : Law Y where
  p y := P.E fun x => (Q x).p y
  nn y := by
    rw [← P.const 0]
    exact P.mono fun x => (Q x).nn y
  one := by
    rw [← E_sum P (fun y x => (Q x).p y)]
    simp [Law.one]

@[simp] theorem E_mix (P : Law X) (Q : X → Law Y) (F : Y → ℚ) :
    (P.mix Q).E F = P.E (fun x => (Q x).E F) := by
  simp only [E,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem one_point (P : Law X) (x : X) (h : ∀ F, P.E F = F x) [DecidableEq X] :
    P = point x := by
  have he : P.p = (point x).p := by
    funext y
    simpa [E,point] using h (fun a => if a = y then 1 else 0)
  cases P
  exact Law.mk.injEq .. |>.mpr he

theorem pi_point [DecidableEq X] (x : I → X) (G : (I → X) → ℚ) :
    (pi fun i => point (x i)).E G = G x := by
  have he (z : I → X) : (pi fun i => point (x i)).p z = if z = x then 1 else 0 := by
    by_cases h : z = x
    · simp [h,pi,point]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (by simp [point,Ne.symm hi])
  simp [E,he]

theorem replace_point (P : I → Law X) (i : I) (Q : Law X)
    (F : (I → X) → ℚ) :
    (pi (update P i Q)).E F =
      (pi P).E (fun x => Q.E (fun b => F (update x i b))) := by
  have hs := sum_exchange i (fun x b =>
    ((pi (update P i Q)).p x * (P i).p b)*F x)
  have aux (x : I → X) (b : X) :
      (pi (update P i Q)).p (update x i b) * (P i).p (x i) =
        (pi P).p x * Q.p b := by
    have he : ∏ j ∈ univ.erase i, (update P i Q j).p (update x i b j) =
        ∏ j ∈ univ.erase i, (P j).p (x j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1,
        update_of_ne (mem_erase.mp hj).1]
    simp only [pi]
    rw [← mul_prod_erase _ _ (mem_univ i),he,
      ← mul_prod_erase _ (fun j => (P j).p (x j)) (mem_univ i),update_self,update_self]
    ring
  simp only [aux] at hs
  simp only [E,mul_sum,← mul_assoc]
  rw [hs]
  simp only [← sum_mul,← mul_sum,Law.one,mul_one]

end Hypercube.Law
