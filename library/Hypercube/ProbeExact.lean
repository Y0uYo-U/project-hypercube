import Hypercube.ProbeCost

namespace Hypercube.Probe
open Function Disjoin Tree
variable {P I J : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {u L : ℚ}

/-- Read the selector and then proceed with a perfect, free copy of it. -/
def readFirst (W : Tree P Bool) : Tree (Args P) Bool :=
  (useBit (.inl ())).bind fun b => plan (.leaf b) (.leaf b) W

theorem read_correct (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    (readFirst (searchPool I J)).eval = tester := by
  funext x
  simp only [readFirst,eval_bind,plan,act_correct,eval_map,pool_correct,Tree.eval]
  have he : (useBit (Sum.inl ())).eval x = x (Sum.inl ()) := by
    cases h : x (Sum.inl ()) <;> simp [useBit,Tree.eval,h]
  rw [he]
  rfl

omit [Fintype P] [DecidableEq P] in
theorem read_fee (W : Tree P Bool) (x : Cube Unit) (a b z : Cube P) :
    ((readFirst W).queries (Sum.elim x (Sum.elim a (Sum.elim b z))) : ℚ) =
      1 + book (x ()) (x ()) (W.eval a) (W.eval b) 0
        (W.queries a) (W.queries b) (W.queries z) := by
  rw [readFirst,queries_bind,Nat.cast_add,plan_fee]
  cases h : x () <;> simp [useBit,Tree.eval,Tree.queries,h]

theorem read_cost (W : Tree P Bool) (h : Params L u) (hw : failure W.eval = 1-u)
    (hc : cost W = one L u) : cost (readFirst W) = 1 + base L u := by
  rw [cost,Abstain.avg_union]
  have he (x : Cube Unit) : avg (fun w : Cube (P ⊕ (P ⊕ P)) =>
      ((readFirst W).queries (Sum.elim x w) : ℚ)) = 1 + base L u := by
    rw [triple]
    have eq := quote_eq h (x ()) (x ()) 0 1
    simp only [mul_one,ite_true,mul_zero,add_zero,zero_add] at eq
    simp only [read_fee,avg_add,avg_const,book_average W hw,hc,eq]
  simp only [he,avg_const]

local notation "L₀" => (Fintype.card J : ℚ)
local notation "u₀" => (1-zeroProb (Fintype.card I))

theorem tester_exact [Nonempty J] (h : Params L₀ u₀) :
    IsA (tester : Cube (Args (I × J)) → Bool) (1 + base L₀ u₀) := by
  refine ⟨⟨_,read_correct I J,read_cost _ h ?_ ?_⟩,tester_lower h⟩
  · rw [pool_correct]
    exact pool_failure
  · rw [cost_once _ (pool_clean I J),pool_length]

end Hypercube.Probe
