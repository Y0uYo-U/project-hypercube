import Hypercube.PreviewStep

namespace Hypercube.Preview
open Function Finset Optimum
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Finite adaptive preview strategies. The scale is absolute sign bias,
so a preview of accuracy p has level 2p-1. A terminal state pays for
the last level reached on each coordinate. S restricts the allowed levels.
The martingale equation and the strict increase determine the probability t. -/
inductive Expense (f : Cube I → Bool) (S : ℝ → Prop) (C : ℝ → ℝ) :
    (I → ℝ) → ℝ → Prop
  | stop (v) (h : mono f (confirmed v)) : Expense f S C v (∑ i, C |v i|)
  | ask (v) (i : I) (u t a b : ℝ)
      (fresh : |v i| < u) (valid : u ≤ 1) (allowed : S u)
      (lower : 0 ≤ t) (upper : t ≤ 1) (mean : (1-t)*(-u)+t*u=v i)
      (left : Expense f S C (update v i (-u)) a)
      (right : Expense f S C (update v i u) b) :
      Expense f S C v ((1-t)*a+t*b)

variable {S : ℝ → Prop} {C : ℝ → ℝ} {v : I → ℝ} {f : Cube I → Bool} {c : ℝ}

def dominates (S : ℝ → Prop) (C : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → t = 0 ∨ S t → t ≤ C t

theorem lower_expense (E : Expense f S C v c) (hC : dominates S C)
    (hv : ∀ j, |v j| ≤ 1) (hs : ∀ j, |v j| = 0 ∨ S |v j|) :
    remaining f v + spent v ≤ c := by
  induction E with
  | stop v h =>
    rw [halt h,zero_add]
    exact sum_le_sum fun i _ => hC _ (abs_nonneg _) (hv i) (hs i)
  | ask v i u t a b hf h1 hu ht ht' he _ _ ih jt =>
    have h0 : 0 ≤ u := (abs_nonneg _).trans hf.le
    have aux (x : ℝ) (hx : |x| = u) :
        (∀ j, |update v i x j| ≤ 1) ∧
        (∀ j, |update v i x j| = 0 ∨ S |update v i x j|) := by
      constructor <;> intro j
      · by_cases hj : j = i
        · rw [hj,update_self,hx]; exact h1
        · rw [update_of_ne hj]; exact hv j
      · by_cases hj : j = i
        · right; rwa [hj,update_self,hx]
        · rw [update_of_ne hj]; exact hs j
    obtain ⟨hl,hl'⟩ := aux (-u) (by rw [abs_neg,abs_of_nonneg h0])
    obtain ⟨hr,hr'⟩ := aux u (abs_of_nonneg h0)
    exact (one_step f v i hv hf.le he).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih hl hl') (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (jt hr hr') ht))

def free (f : Cube I → Bool) (S : ℝ → Prop) (C : ℝ → ℝ) (c : ℝ) :=
  Expense f S C (fun _ => 0) c

def noGain (f : Cube I → Bool) (S : ℝ → Prop) (C : ℝ → ℝ) : Prop :=
  ∀ c, free f S C c → (value f blank : ℝ) ≤ c

theorem bound (f : Cube I → Bool) (h : dominates S C) : noGain f S C := by
  intro c E
  have hz := lower_expense E h (fun _ => by norm_num) (fun _ => .inl (by norm_num))
  rw [initial] at hz
  simpa [spent] using hz

def two (u x : ℝ) : Prop := x = u ∨ x = 1
def fee (κ t : ℝ) : ℝ := if t = 0 then 0 else if t = 1 then 1 else κ

theorem upper (f : Cube I → Bool) {u κ : ℝ} (h : u ≤ κ) :
    noGain f (two u) (fee κ) := by
  apply bound
  intro t _ _ ht
  unfold fee
  split
  · rename_i he; exact he.le
  split
  · rename_i he; exact he.le
  rename_i h0 h1
  exact (ht.resolve_left h0).resolve_right h1 ▸ h

end
end Hypercube.Preview
