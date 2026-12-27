import Hypercube.Soft

namespace Hypercube.Soft
open Function Finset
variable {I J X Y Z : Type}
  [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  [DecidableEq Y] [DecidableEq Z] {a b : ℚ}

def replaceAvg (F : (I → Option Y) → ℚ) (i : I) (v : I → Option Y) :=
  avg (fun y => F (update v i (some y))) - F (update v i none)

variable {g : (J → X) → Y} (B : Soft J X Y g b)

def status (r : I × J → Option X) (i : I) := B.report (block r i)
def state (r : I × J → Option X) := Law.pi (B.status r)
def debt (r : I × J → Option X) : ℚ :=
  ∑ i, (B.p (block r i) - (B.status r i).E seen)

omit [Fintype I] [Nonempty X] [Nonempty Y] in
theorem change (r : I × J → Option X) (i : I) (j : J) (x : X) :
    B.status (update r (i,j) (some x)) =
      update (B.status r) i (B.report (update (block r i) j (some x))) := by
  funext k
  by_cases hk : k = i
  · subst k; rw [status,block_self,update_self]
  · rw [status,block_other r hk,update_of_ne hk]; rfl

omit [Nonempty X] [Nonempty Y] in
theorem debt_change (r : I × J → Option X) (i : I) (j : J) (x : X) :
    B.debt (update r (i,j) (some x)) =
      B.debt r - (B.p (block r i) - (B.status r i).E seen) +
      (B.p (update (block r i) j (some x)) -
        (B.report (update (block r i) j (some x))).E seen) := by
  unfold debt status
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _
    (fun l => B.p (block r l) - (B.report (block r l)).E seen) (mem_univ i),
    block_self,add_sub_cancel_right]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro l hl
  rw [block_other r (mem_erase.mp hl).1]

theorem update_all (r : I × J → Option X) (i : I) (j : J) (hi : r (i,j) = none) :
    ∃ q : ℚ, 0 ≤ q ∧ avg (fun x => B.debt (update r (i,j) (some x))) ≤ B.debt r + b - q ∧
      ∀ F : (I → Option Y) → ℚ,
        avg (fun x => (B.state (update r (i,j) (some x))).E F) =
        (B.state r).E F + q * (B.state r).E (replaceAvg F i) := by
  obtain ⟨q,hq,he⟩ := B.reveal (block r i) j hi
  refine ⟨q,hq,?_,?_⟩
  · have hx := he seen
    simp only [seen_some,seen_none,avg_const,sub_zero,mul_one] at hx
    simp only [debt_change,avg_add,avg_const,avg_sub,hx,status]
    linarith only [B.step (block r i) j hi]
  intro F
  have hz (u : I → Option Y) := he (fun t => F (update u i t))
  simp only [state,change,Law.replace_point]
  rw [Law.swap_avg _ (fun x u => (B.report (update (block r i) j (some x))).E
    (fun t => F (update u i t)))]
  simp only [hz,Law.add,Law.scale]
  rw [Law.resample (B.status r) i F]
  rfl

end Hypercube.Soft
