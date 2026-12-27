import Hypercube.Extension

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
