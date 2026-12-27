import Hypercube.Locate
import Hypercube.Matching

namespace Hypercube
open Finset Function

namespace Matching

def free (x : Cube I4) : I4 := ⟨edge x / 2 % 4, Nat.mod_lt _ (by decide)⟩

def keep (x : Cube I4) : Finset I4 := univ.erase (free x)

def input (a b c d : Bool) : Cube I4 := fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem eta4 (x : Cube I4) : input (x 0) (x 1) (x 2) (x 3) = x := by
  funext j; fin_cases j <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check : ∀ a b c d u v w z : Bool,
    let x := input a b c d
    let y := input u v w z
    (∀ i ∈ keep x, x i = y i) → edge x = edge y := by
  decide +kernel

theorem same (x y : Cube I4) (h : ∀ i ∈ keep x, x i = y i) : edge x = edge y := by
  have he := check (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
  dsimp only at he
  rw [eta4,eta4] at he
  exact he h

/-- Only the partition is of interest. The dummy label is constant. -/
def cuts : Cuts (fun _ : Cube I4 => false) 3 where
  keep := keep
  size x := by
    rw [keep,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  stable x y h := by
    refine ⟨?_,rfl⟩
    simp only [keep,free,same x y h]

def locator : Locator cuts (2/7) where
  p r := (credit r : ℚ) / 7
  rate_nonneg := by norm_num
  start := by
    rw [show credit blank = 0 by decide +kernel]
    norm_num
  nonneg r := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  step r i hi := by
    have hs := step4 r i hi
    dsimp only at *
    linarith
  done r h := by
    have he := h (fun _ => false) (fun _ => true)
    have hc := same _ _ (cuts.cell_agree _ _ he)
    simp [credit,hc]

end Matching

variable {I : Type} [Fintype I] [DecidableEq I]

def points (I : Type) [Fintype I] :
    Cuts (fun _ : Cube I => false) (Fintype.card I) where
  keep _ := univ
  size _ := card_univ
  stable _ _ _ := ⟨rfl,rfl⟩

def pointLocator (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Locator (points I) (1 / (Fintype.card I : ℚ)) where
  p r := (fixed r).card / (Fintype.card I : ℚ)
  rate_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  start := by simp [fixed, blank]
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  step := by
    intro r i hi
    simp only [fixed_card r i hi, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  done r h := by
    have he : fixed r = univ :=
      eq_univ_of_forall fun i => (points I).force_mem r h (fun _ => false) (mem_univ i)
    rw [he,card_univ,div_self (by positivity)]

end Hypercube
