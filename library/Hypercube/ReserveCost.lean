import Hypercube.Reserve

namespace Hypercube.Renew
open Finset Function

variable {I H T Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Nonempty H] [Fintype T] [Nonempty T]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {f : (I → H) → Y} (P : VariableCut f) {a : ℚ} (A : Soft I H Y f a)

def score (r : Obs I H T) := A.p (given r) + a * charged r

omit [Fintype I] [Fintype H] [Nonempty H] [DecidableEq H] [Fintype T] [Nonempty T] in
theorem put (r : Obs I H T) (i : I) (v : H × T) :
    given (update r (.inl i) (some v)) = update (given r) i (some v.1) := by
  funext j
  by_cases e : j = i
  · subst j; simp [given]
  simp [given,e]

omit [Fintype I] [DecidableEq H] in
theorem cost_step (r : Obs I H T) (i : I ⊕ Bool) (hi : r i = none) :
    avg (fun v => score A (update r i (some v))) ≤ score A r + a := by
  rcases i with i|b
  · have he (v : H × T) :
        charged (update r (.inl i) (some v)) = charged r := by simp [charged,paid]
    simp only [score,put,he,avg_add,avg_const]
    rw [avg_pair]
    simp only [avg_const]
    have hz : given r i = none := by simp [given,hi]
    linarith only [A.step (given r) i hz]
  have he (v : H × T) : given (update r (.inr b) (some v)) = given r := by
    funext j
    simp [given]
  have hs (v : H × T) : charged (update r (.inr b) (some v)) = 1 := by
    cases b <;> simp [charged,paid]
  simp only [score,he,hs,avg_const,mul_one]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg A.zp
    (by unfold charged; split <;> norm_num))) le_rfl

omit [Fintype I] [Nonempty H] [DecidableEq H] in
theorem nn (r : I → Option H) : 0 ≤ A.p r := by
  apply le_trans _ (A.dom r)
  rw [← (A.report r).const 0]
  apply Law.mono
  intro o
  cases o <;> simp

omit [DecidableEq Z] [Nonempty Z] in
theorem bound (hd : ∀ r x, Veil.left P r (Veil.view r x) = ∅ → 1 ≤ A.p r)
    {g : Args I H T → Z} (hg : Guard P g) (r : Obs I H T) :
    (event P hg).rate r ≤ score A r := by
  change Veil.cond r (fun x => if signal P r x then 1 else 0) ≤ _
  by_cases h : paid r = true
  · have he (x : Args I H T) :
        (if signal P r (Veil.view r x) then (1:ℚ) else 0) =
        Veil.short P (given r) (Veil.view (given r) (takeHeads x)) := by
      simp only [signal,h,Bool.true_and,decide_eq_true_eq,projected,Veil.short]
    unfold Veil.cond
    simp_rw [he]
    rw [forget (T := T) (fun y => Veil.short P (given r) (Veil.view (given r) y))]
    simp only [score,charged,h,if_true,mul_one]
    exact Veil.verify_last P A.p a A.zp (nn A) hd A.step (given r)
  · have he : paid r = false := by simpa using h
    simpa [Veil.cond,signal,he,score,charged] using nn A (given r)

noncomputable def upgrade (hd : ∀ r x, Veil.left P r (Veil.view r x) = ∅ → 1 ≤ A.p r)
    {g : Args I H T → Z} (hg : Guard P g) : Soft (I ⊕ Bool) (H × T) Z g a :=
  (event P hg).soft (score A) a A.zp
    (by change A.p (fun _ => none) + a*0 = 0; rw [A.initial,mul_zero,add_zero])
    (bound P A hd hg) (cost_step A)

end Hypercube.Renew
