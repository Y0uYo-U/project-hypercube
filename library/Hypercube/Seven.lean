import Hypercube.WordCut
import Hypercube.Measures

/-! Seven cyclic patterns and their antipodes. Any unmatched point is
a singleton. The case split defines the first matching support. Checking
invariance under each single free change proves full stability. -/
namespace Hypercube.Seven
open Function Finset
abbrev I := Fin 7

def dir (x : Cube I) : ℕ :=
  if x 0 != x 1 && x 1 == x 2 && x 2 == x 4 then 0 else
  if x 1 != x 2 && x 2 == x 3 && x 3 == x 5 then 1 else
  if x 2 != x 3 && x 3 == x 4 && x 4 == x 6 then 2 else
  if x 3 != x 4 && x 4 == x 5 && x 5 == x 0 then 3 else
  if x 4 != x 5 && x 5 == x 6 && x 6 == x 1 then 4 else
  if x 5 != x 6 && x 6 == x 0 && x 0 == x 2 then 5 else
  if x 6 != x 0 && x 0 == x 1 && x 1 == x 3 then 6 else
  7

def uses (j : ℕ) (i : I) : Bool :=
  match j with
  | 0 => i == 0 || i == 1 || i == 2 || i == 4
  | 1 => i == 1 || i == 2 || i == 3 || i == 5
  | 2 => i == 2 || i == 3 || i == 4 || i == 6
  | 3 => i == 3 || i == 4 || i == 5 || i == 0
  | 4 => i == 4 || i == 5 || i == 6 || i == 1
  | 5 => i == 5 || i == 6 || i == 0 || i == 2
  | 6 => i == 6 || i == 0 || i == 1 || i == 3
  | _ => true

def keep (x : Cube I) : Finset I := univ.filter fun i => uses (dir x) i

def tuple {X : Type} (a b c d e f g : X) : I → X := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

theorem eta {X : Type} (x : I → X) :
    tuple (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) = x := by
  funext i; fin_cases i <;> rfl

@[simp] theorem in_keep (x : Cube I) (i : I) : i ∈ keep x ↔ uses (dir x) i := by simp [keep]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem one_change : ∀ a b c d e f g z : Bool, ∀ i : Fin 7,
    let x := tuple a b c d e f g
    uses (dir x) i = false → dir x = dir (update x i z) := by decide +kernel

theorem same_one (x : Cube I) (i : I) (z : Bool) (hi : i ∉ keep x) :
    dir x = dir (update x i z) := by
  have he := one_change (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) z i
  dsimp only at he
  rw [eta] at he
  exact he (by simpa using hi)

theorem stable (x y : Cube I) (h : ∀ i ∈ keep x, x i = y i) :
    keep x = keep y := by
  have aux (S : Finset I) (z : Cube I) (hu : ∀ i ∈ keep x, x i = z i)
      (hs : ∀ i ∉ S, x i = z i) : dir x = dir z := by
    induction S using Finset.induction_on generalizing z with
    | empty => rw [show x = z from funext (fun i => hs i (notMem_empty i))]
    | @insert i s _ ih =>
      let w := update z i (x i)
      have hw (j : I) (hj : j ≠ i) : w j = z j := update_of_ne hj _ _
      have hi : dir x = dir w := by
        apply ih
        · intro j hj
          by_cases e : j = i
          · subst j; simp [w]
          rw [hw _ e]; exact hu j hj
        · intro j hj
          by_cases e : j = i
          · subst j; simp [w]
          rw [hw _ e]; exact hs j (by simp [e,hj])
      rw [hi]
      by_cases hm : i ∈ keep w
      · have hz := hu i (by simp only [in_keep,hi] at hm ⊢; exact hm)
        simp [w,hz]
      · simpa [w] using same_one w i (z i) hm
  have he := aux univ y h (by simp)
  simp only [keep,he]

def widthCost (x : Cube I) : ℚ := if dir x = 7 then 7 else 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem count : ∀ a b c d e f g : Bool,
    let x := tuple a b c d e f g
    (keep x).card = if dir x = 7 then 7 else 4 := by decide +kernel

theorem width (x : Cube I) : ((keep x).card : ℚ) = widthCost x := by
  have he := count (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  dsimp only at he
  rw [eta] at he
  simp [he,widthCost]

end Hypercube.Seven
