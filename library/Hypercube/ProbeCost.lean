import Hypercube.ProbePlan

namespace Hypercube.Probe
open Function Disjoin Tree
variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
    {u L : ℚ}

def expect (u : ℚ) (f : Bool → ℚ) := (1-u)*f false + u*f true
def twice (u : ℚ) (f : Bool → Bool → ℚ) := expect u fun a => expect u (f a)

theorem scale_right {X : Type} [Fintype X] (f : X → ℚ) (c : ℚ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [mul_comm _ c,avg_scale]

theorem expected (W : Tree P Bool) (h : failure W.eval = 1-u) (f : Bool → ℚ) :
    avg (fun x => f (W.eval x)) = expect u f := by
  have he (x : Cube P) : f (W.eval x) = f true +
      (f false - f true)*(if W.eval x then (0:ℚ) else 1) := by
    cases W.eval x <;> simp
  simp only [he,avg_add,avg_const,avg_scale]
  change f true + (f false - f true) * failure W.eval = _
  rw [h]; unfold expect; ring

theorem pair_expected (W : Tree P Bool) (h : failure W.eval = 1-u)
    (f : Bool → Bool → ℚ) :
    avg (fun a => avg (fun b => f (W.eval a) (W.eval b))) = twice u f := by
  simp only [expected W h]
  exact expected W h (fun i => expect u (f i))

def quote (u : ℚ) (p x : Bool) (qx c : ℚ) :=
  expect u (firstFee p x) * c + expect u (secondFee p x) * c +
    twice u (thirdFee x) * c + twice u confirm * qx

theorem book_average (W : Tree P Bool) (h : failure W.eval = 1-u)
    (p x : Bool) (qx : ℚ) :
    avg (fun a => avg (fun b => avg (fun z =>
        book p x (W.eval a) (W.eval b) qx (W.queries a) (W.queries b) (W.queries z)))) =
      quote u p x qx (cost W) := by
  simp only [book,avg_add,avg_const,avg_scale,scale_right]
  simp only [pair_expected W h]
  simp only [expected W h]
  rfl

theorem quote_eq (h : Params L u) (p x : Bool) (qx c : ℚ) :
    quote u p x qx (one L u*c) = (1-u*u)*qx + base L u*c +
       (2*u*c)*(if p = x then (0:ℚ) else 1) := by
  have he : L * (1-u) = 1 := h.unit
  cases p <;> cases x <;>
    norm_num [quote,expect,twice,firstFee,secondFee,thirdFee,confirm,one,base] <;>
    first | ring1 | linear_combination 2 * u * c * he

theorem triple (f : Cube (P ⊕ (P ⊕ P)) → ℚ) :
    avg f = avg (fun a => avg (fun b => avg (fun z =>
      f (Sum.elim a (Sum.elim b z))))) := by
  rw [Abstain.avg_union]
  congr 1
  funext a
  exact Abstain.avg_union _

theorem plan_cost (t v : Tree D Bool) (W : Tree P Bool)
    (h : Params L u) (hw : failure W.eval = 1-u) (hc : cost W = one L u * cost v) :
    cost (plan t v W) =
      cost t + cost v * (base L u + 2*u*err v.eval t + 1-u*u) := by
  rw [cost,Abstain.avg_union]
  have he (x : Cube D) : avg (fun w : Cube (P ⊕ (P ⊕ P)) =>
      ((plan t v W).queries (Sum.elim x w) : ℚ)) =
      (t.queries x : ℚ) + ((1-u*u)*(v.queries x : ℚ) + base L u*cost v +
       (2*u*cost v)*(if t.eval x = v.eval x then (0:ℚ) else 1)) := by
    rw [triple]
    simp only [plan_fee,avg_add,avg_const,book_average W hw,hc,quote_eq h]
  simp only [he,avg_add,avg_const,avg_scale]
  unfold cost err
  ring

set_option synthInstance.maxSize 512 in
theorem strategy {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty J] (h : Params (Fintype.card J) (1-zeroProb (Fintype.card I)))
    (t v : Tree D Bool) (hf : avg (fun y => sign (v.eval y)) = 0) :
    let u := 1-zeroProb (Fintype.card I)
    ∃ T : Tree (Args (I × J) × D) Bool,
      T.eval = comp tester v.eval ∧
      cost T = cost t + cost v * (base (Fintype.card J) u + 2*u*err v.eval t + 1-u*u) := by
  obtain ⟨he,hc,hw⟩ := lifted (I := I) (J := J) v hf
  let W := (searchPool I J).plug v
  refine ⟨(plan t v W).mapCoord (align (I × J) D),plan_correct _ _ _ he,?_⟩
  rw [cost_map]
  exact plan_cost t v W h hw hc

end Hypercube.Probe
