import Hypercube.Opposite

namespace Hypercube.Opposite
open Function Finset

variable {I J Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Ω] {f : Cube I → Bool} {g : Cube J → Bool} {v w : ℚ}
    (B : Opposite g v Ω) (P : Cover (comp f g))

abbrev draw := B.law.pair (Law.fair Bool)
abbrev joint (I : Type) [Fintype I] [DecidableEq I] := Law.pi fun _ : I => B.draw
abbrev vec (u : I → Ω × Bool) := fun i => B.endpt (u i).1 (u i).2

theorem avg_vec (F : (I → Cube J) → ℚ) :
    (B.joint I).E (fun u => F (B.vec u)) = avg F := by
  have he := Law.pi_map (fun _ : I => B.draw) (fun _ => Law.fair (Cube J))
    (fun _ x => B.endpt x.1 x.2)
    (fun _ G => by rw [Law.E_fair]; exact B.uniform G) F
  rwa [Law.pi_fair,Law.E_fair] at he

def fee (i : I) (u : I → Ω × Bool) :=
  exits (block (P.atInput (uncurry (B.vec u))) i) (B.endpt (u i).1 (!(u i).2))

omit [Fintype I] in
theorem fee_update (i : I) (u : I → Ω × Bool) (z : Ω × Bool) :
    B.fee P i (update u i z) = exits
      ((P.slice (B.vec u) i).atInput (B.endpt z.1 z.2)) (B.endpt z.1 (!z.2)) := by
  have he : B.vec (update u i z) = update (B.vec u) i (B.endpt z.1 z.2) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [vec]
    · simp [vec,hj]
  simp only [fee,he,update_self,Cover.slice]

theorem block_bound (i : I) :
    v * (B.joint I).E (B.fee P i) ≤ avg (fun x : I → Cube J => scCost (P.slice x i)) := by
  rw [← B.avg_vec (fun x => scCost (P.slice x i))]
  rw [joint,Law.resample _ i (B.fee P i),← Law.scale]
  apply Law.mono
  intro u
  simp only [fee_update]
  exact B.bound (P.slice (B.vec u) i)

theorem lower (h : SCLower f w) :
    w ≤ (B.joint I).E (fun u => ∑ i, B.fee P i u) := by
  unfold joint draw
  rw [Law.pi_pair (fun _ : I => B.law) (fun _ => Law.fair Bool),Law.pi_fair]
  apply le_trans (b := (Law.pi fun _ : I => B.law).E fun _ => w)
  · simp
  apply Law.mono
  intro a
  rw [Law.E_fair]
  have hs := h (B.pull P a).cover
  rw [VariableCut.size_cover,VariableCut.size] at hs
  simp only [pull_price] at hs
  exact hs

theorem compose (B : Opposite g v Ω) (h : SCLower f w) : SCLower (comp f g) (v*w) := by
  intro P
  apply (mul_le_mul_of_nonneg_left (B.lower P h) B.pos).trans
  rw [Law.E_sum _ (B.fee P),mul_sum,Cover.slice_cost]
  exact sum_le_sum fun i _ => B.block_bound P i

end Hypercube.Opposite
