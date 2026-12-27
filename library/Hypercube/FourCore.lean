import Hypercube.Tiles

namespace Hypercube.LocalGap
open Function Finset
abbrev U := Fin 4
abbrev A := Cube U

def vec {X : Type} (a b c d : X) : U → X := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem eta {X : Type} (x : U → X) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  funext i; fin_cases i <;> rfl

def assemble : Bool × Bool × Bool × Bool ≃ A where
  toFun u := vec u.1 u.2.1 u.2.2.1 u.2.2.2
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := eta x

def enumerate {X : Type} [Add X] (F : A → X) :=
  ((F (vec true true true true) + F (vec true true true false) +
    (F (vec true true false true) + F (vec true true false false))) +
   (F (vec true false true true) + F (vec true false true false) +
    (F (vec true false false true) + F (vec true false false false)))) +
  ((F (vec false true true true) + F (vec false true true false) +
    (F (vec false true false true) + F (vec false true false false))) +
   (F (vec false false true true) + F (vec false false true false) +
    (F (vec false false false true) + F (vec false false false false))))

theorem list_sum {X : Type} [AddCommMonoid X] (F : A → X) : ∑ x, F x = enumerate F := by
  rw [← assemble.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem card : Fintype.card A = 16 := by simp [A,Cube,U]

def num (x : A) := 8*(x 0).toNat+4*(x 1).toNat+2*(x 2).toNat+(x 3).toNat
def g (x : A) := num x == 1 || num x == 7 || num x == 8
def marked (x : A) := num x == 2 || num x == 4 || num x == 11 || num x == 13 || num x == 14
def mark (x : A) : ℕ := if marked x then 1 else 0

def wt : ℕ → ℕ → ℕ
  | 1,0 | 1,9 | 7,3 | 7,5 | 8,0 | 8,4 | 8,9 | 8,12 | 8,13 => 1
  | 1,3 | 1,5 | 7,15 => 2
  | 7,6 | 8,10 => 4
  | _,_ => 0

def edge (x y : A) := wt (num x) (num y) + wt (num y) (num x)
def deg (x : A) := enumerate (edge x)
def W (x y : A) := (edge x y : ℚ)
def r (x : A) := (deg x : ℚ)

theorem symmetric (x y : A) : W x y = W y x := by
  simp only [W,edge,Nat.add_comm (wt (num x) (num y))]
theorem degree (x : A) : ∑ y, W x y = r x := by
  rw [r,deg,← list_sum,Nat.cast_sum]; rfl

set_option maxHeartbeats 3000000 in
theorem check_graph :
    (∀ a b c d i j k l : Bool,
      edge (vec a b c d) (vec i j k l) ≠ 0 → g (vec a b c d) ≠ g (vec i j k l)) ∧
    (∀ a b c d : Bool, deg (vec a b c d) ≤ 9) ∧
    enumerate mark = 5 ∧ enumerate deg = 46 := by decide +kernel

theorem edge_diff (x y : A) (h : W x y ≠ 0) : g x ≠ g y := by
  have he := check_graph.1 (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
  rw [eta,eta] at he
  exact he (by unfold W at h; exact_mod_cast h)

theorem degree_le (x : A) : r x ≤ 9 := by
  have he := check_graph.2.1 (x 0) (x 1) (x 2) (x 3)
  rw [eta] at he
  unfold r
  exact_mod_cast he

theorem mark_sum : ∑ x, mark x = 5 := (list_sum mark).trans check_graph.2.2.1
theorem deg_sum : ∑ x, deg x = 46 := (list_sum deg).trans check_graph.2.2.2

end Hypercube.LocalGap
