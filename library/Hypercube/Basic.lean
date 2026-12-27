import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Definitions are for arbitrary finite coordinate names. Queries can repeat.
Uniform averages count all assignments, with no condition on the input. -/
namespace Hypercube

abbrev Cube (I : Type) := I → Bool
abbrev Face (I : Type) := I → Option Bool
def blank {I : Type} : Face I := fun _ => none
def fill {I : Type} (r : Face I) (x : Cube I) : Cube I := fun i => (r i).getD (x i)
def full {I : Type} (x : Cube I) : Face I := fun i => some (x i)
def sign (b : Bool) : ℚ := if b then 1 else -1

inductive Tree (I O : Type) where
  | leaf (o : O)
  | ask (i : I) (zero one : Tree I O)

variable {I O : Type}

def Tree.eval : Tree I O → Cube I → O
  | .leaf b, _ => b
  | .ask i a b, x => if x i then b.eval x else a.eval x

def Tree.queries : Tree I O → Cube I → ℕ
  | .leaf _, _ => 0
  | .ask i a b, x => 1 + if x i then b.queries x else a.queries x

def avg {X : Type} [Fintype X] (g : X → ℚ) : ℚ :=
  (∑ x, g x) / (Fintype.card X : ℚ)

def cost [Fintype I] [DecidableEq I] (t : Tree I O) : ℚ :=
  avg fun x => (t.queries x : ℚ)

def err [Fintype I] [DecidableEq I] (f : Cube I → Bool) (t : Tree I Bool) : ℚ :=
  avg fun x => if t.eval x = f x then 0 else 1

def Balanced [Fintype I] [DecidableEq I] (f : Cube I → Bool) : Prop :=
  2 * (Finset.univ.filter fun x => f x = true).card = Fintype.card (Cube I)

def Mem (r : Face I) (x : Cube I) : Prop :=
  ∀ i b, r i = some b → x i = b

def width [Fintype I] (r : Face I) : ℕ :=
  (Finset.univ.filter fun i => (r i).isSome).card

structure Partition [Fintype I] (f : Cube I → Bool) (D : ℕ) where
  cells : Finset (Face I)
  covers : ∀ x, ∃ r ∈ cells, Mem r x
  disjoint : ∀ r ∈ cells, ∀ s ∈ cells, ∀ x, Mem r x → Mem s x → r = s
  mono : ∀ r ∈ cells, ∀ x y, Mem r x → Mem r y → f x = f y
  sameWidth : ∀ r ∈ cells, width r = D

/-- A finite mixture makes both cost and error linear, with the same weights. -/
structure RandomTree (I : Type) where
  n : ℕ
  t : Fin n → Tree I Bool
  p : Fin n → ℚ
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1

def RandomTree.cost [Fintype I] [DecidableEq I] (r : RandomTree I) : ℚ :=
  ∑ j, r.p j * Hypercube.cost (r.t j)

def RandomTree.err [Fintype I] [DecidableEq I] (r : RandomTree I)
    (f : Cube I → Bool) : ℚ :=
  ∑ j, r.p j * Hypercube.err f (r.t j)

end Hypercube
