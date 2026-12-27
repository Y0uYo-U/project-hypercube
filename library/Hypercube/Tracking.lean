import Hypercube.RenewScale
import Hypercube.Recode
namespace Hypercube.Renew
open Function Finset
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [Nonempty X] {f : (I → X) → Y} {g : (I → X) → Z}
    (P : VariableCut f) (Q : VariableCut g)

abbrev Blank (I X : Type) := VariableCut (fun _ : I → X => ())

def erase (P : VariableCut f) : Blank I X :=
  ⟨P.keep,fun x y h => ⟨(P.stable x y h).1,rfl⟩⟩

def canonical (x : I → X) (z : X) : I → X := fun i => if i ∈ Q.keep x then x i else z

def readOn (z : X) : VariableCut (fun x => f (canonical Q x z)) where
  keep := Q.keep
  stable x y h := by
    obtain ⟨hs,_⟩ := Q.stable x y h
    refine ⟨hs,congrArg f (funext fun i => ?_)⟩
    unfold canonical
    rw [← hs]
    split
    · rename_i hi; exact h i hi
    rfl

omit [Fintype I] [Nonempty X] [Fintype X] in
theorem agree (x : I → X) (z : X) (h : P.keep x = Q.keep x) :
    f x = f (canonical Q x z) := by
  apply (P.stable _ _ ?_).2
  intro i hi
  simp [canonical,← h,hi]

def tiny (L : ℚ) :=
  ∀ t : ℚ, 0 ≤ t → t*L ≤ 1/4 → pgf P (1+t) ≤ R (t*L)

def smallCell (L : ℚ) (d : ℕ) (x : I → X) :=
  P.keep x = Q.keep x ∧ ((P.keep x).card:ℚ) ≤ cap L d

instance (L : ℚ) (d : ℕ) (x : I → X) : Decidable (smallCell P Q L d x) := by
  unfold smallCell; infer_instance

def miss (L : ℚ) (d : ℕ) (x : I → X) : ℚ := if smallCell P Q L d x then 0 else 1

def bad (L : ℚ) (d : ℕ) (x : I → X) : ℚ := if cap L d < (P.keep x).card then 1 else 0

def clipped (L : ℚ) (d : ℕ) (a : ℚ) :=
  ∃ U : Blank I X, (∀ x, ((U.keep x).card:ℚ) ≤ 16*cap L d) ∧ avg (miss P U L d) ≤ a

def Ready (L : ℚ) (d : ℕ) (a : ℚ) := tiny P L ∧ clipped P L d a

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem miss_nn (L : ℚ) (d : ℕ) (x : I → X) : 0 ≤ miss P Q L d x := by
  unfold miss; split <;> norm_num

omit [Nonempty X] in
theorem tail {L : ℚ} (hL : 1 ≤ L) (h : tiny P L) (d : ℕ) :
    avg (bad P L d) + 7*tax (d+1) ≤ (3/4)*tax d := by
  apply le_trans _ (tax_step d)
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity),← Probe.scale_right]
  apply le_trans (b := pgf P (1+(1/4)/L))
  · apply avg_mono
    intro x
    unfold bad
    split
    · rename_i hh; rw [one_mul]; exact small_growth hL hh
    · rw [zero_mul]
      have : 0 < L := by linarith
      positivity
  have hp : 0 < L := by linarith
  have he : (1/4)/L*L = 1/4 := div_mul_cancel₀ _ hp.ne'
  apply (h _ (by positivity) he.le).trans
  rw [he]
  norm_num [R]

omit [Nonempty X] in
theorem ready_copy {L a : ℚ} {d : ℕ} (h : Ready P L d a)
    (he : ∀ x, P.keep x = Q.keep x) : Ready Q L d a := by
  have hw : P.keep = Q.keep := funext he
  unfold Ready tiny clipped miss smallCell pgf at h ⊢
  simpa only [hw] using h

omit [Nonempty X] in
theorem relax {L a b : ℚ} {d : ℕ} (h : Ready P L d a) (he : a ≤ b) :
    Ready P L d b := by
  obtain ⟨hs,U,hw,hm⟩ := h
  exact ⟨hs,U,hw,hm.trans he⟩

end Hypercube.Renew
