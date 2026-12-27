import Hypercube.ProbeBound
import Hypercube.Tasks

namespace Hypercube
open Function Finset Disjoin Tree
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D]

/-- Push forward independent uniform blocks through a balanced Boolean map. -/
theorem avg_push (g : Cube D → Bool) (h : avg (fun x => sign (g x)) = 0)
    (f : Cube I → ℚ) : avg (fun x : Cube (I × D) => f (fun i => g (block x i))) = avg f := by
  let e : (I → Cube D) ≃ Cube (I × D) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  let w (b : Bool) (y : Cube D) : ℚ := if g y = b then 1 else 0
  have hu (b : Bool) : avg (w b) = 1/2 := by
    cases b
    · have hh (y : Cube D) : w false y = if g y then (0:ℚ) else 1 := by
        cases e' : g y <;> simp [w,e']
      simp only [show w false = _ from funext hh]
      rw [avg_if_fair _ h]; norm_num
    · simpa [w] using avg_if_fair g h 0 1
  have mass (z : Cube I) : avg (fun x : I → Cube D => ∏ i, w (z i) (x i)) =
      1/(Fintype.card (Cube I) : ℚ) := by
    have hs := Fintype.prod_sum (κ := fun _ : I => Cube D) (fun i y => w (z i) y)
    unfold avg at *
    rw [← hs,Fintype.card_fun,Nat.cast_pow,← card_univ (α := I),← prod_const,← prod_div_distrib]
    simp only [hu,prod_const,card_univ]
    simp [Cube]
  have rep (x : I → Cube D) : f (fun i => g (block (e x) i)) =
      ∑ z : Cube I, f z * ∏ i, w (z i) (x i) := by
    symm
    rw [sum_eq_single (fun i => g (x i))]
    · simp [w]; rfl
    · intro z _ hz
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
      rw [prod_eq_zero (mem_univ i) (show w (z i) (x i) = 0 from if_neg (Ne.symm hi)),mul_zero]
    · simp
  rw [← avg_equiv e]
  simp only [rep,avg]
  rw [sum_comm,div_eq_mul_inv,div_eq_mul_inv,sum_mul,sum_mul]
  unfold avg at mass
  apply sum_congr rfl
  intro z _
  rw [← mul_sum,mul_assoc,← div_eq_mul_inv,mass,one_div]

namespace Probe

noncomputable def parityTree (J : Type) [Fintype J] : Tree J Bool :=
  (Tree.leaf false).scan univ.toList

omit [DecidableEq J] in
theorem parity_clean (J : Type) [Fintype J] : (parityTree J).once :=
  scan_once _ _ trivial (nodup_toList _) fun _ _ => trivial

theorem parity_correct (J : Type) [Fintype J] [DecidableEq J] :
    (parityTree J).eval = xorAll := by
  funext x; simp [parityTree,scan_eval,Tree.eval,xorAll]

theorem parity_cost (J : Type) [Fintype J] [DecidableEq J] :
    cost (parityTree J) = Fintype.card J := by
  rw [cost_once _ (parity_clean J)]
  simp [parityTree,scan_length,expLen]

theorem parity_fair (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    avg (fun x => sign ((parityTree J).eval x)) = 0 := by
  rw [parity_correct]
  simpa using Abstain.fair_mask J false

noncomputable def searchPool (I J : Type) [Fintype I] [Fintype J] : Tree (I × J) Bool :=
  (solve I).plug (parityTree J)

theorem pool_correct (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    (searchPool I J).eval = pool := by
  funext x
  rw [searchPool,eval_plug,solves,parity_correct]
  rfl

theorem pool_clean (I J : Type) [Fintype I] [Fintype J] : (searchPool I J).once :=
  plug_once _ _ (clean I) (parity_clean J)

local notation "L" => (Fintype.card J : ℚ)
local notation "u" => (1-zeroProb (Fintype.card I))

theorem pool_length [Nonempty J] :
    (searchPool I J).expLen = one L u := by
  rw [← cost_once _ (pool_clean I J),searchPool,cost_plug _ _ (parity_fair J) (clean I),
    Disjoin.length,parity_cost]
  unfold one; ring

theorem pool_failure [Nonempty J] : failure (pool : Cube (I × J) → Bool) = 1-u := by
  have he := parity_fair J
  rw [parity_correct] at he
  rw [pool,failure_comp _ he]; ring

theorem lifted [Nonempty J] (v : Tree D Bool) (h : avg (fun y => sign (v.eval y)) = 0) :
    let W := (searchPool I J).plug v
    W.eval = comp pool v.eval ∧ cost W = one L u * cost v ∧ failure W.eval = 1-u := by
  have he : ((searchPool I J).plug v).eval = comp pool v.eval := by
    funext x; rw [eval_plug,pool_correct]; rfl
  refine ⟨he,?_,?_⟩
  · rw [cost_plug _ _ h (pool_clean I J),pool_length]
  · rw [he,← pool_failure (I := I) (J := J)]
    exact avg_push v.eval h (fun y => if pool y then (0:ℚ) else 1)

end Probe
end Hypercube
