import Hypercube.Words
import Hypercube.SevenGate
import Hypercube.SevenMean
import Hypercube.VariableCover
import Hypercube.Seeds

/-! The seven-way construction with an explicit word at each leaf.
This file proves the average-width version. -/
namespace Hypercube.Seven
open Finset Function Word

theorem composed_mean {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Nonempty K] {k : ℕ}
    {g : (J → Cube K) → W (k+1)} {a : ℚ} (A : VariableCut g) (B : Flow J (Cube K) (W (k+1)) g a) :
    ((cuts k).compose A).size = 35/8 * A.size := by
  rw [VariableCut.size_compose]
  have he := head_law B (fun x => ((keep x).card : ℚ))
  rw [mean] at he
  exact congrArg (· * A.size) he

structure Forest (X Y : Type) [Fintype X] [Fintype Y] (h : ℕ) where
  J : Type
  ft : Fintype J
  de : DecidableEq J
  card : @Fintype.card J ft = 7^h
  fn : (J → X) → Y
  cut : VariableCut fn
  size : @VariableCut.size J X Y ft de _ fn cut = (35/8)^h
  cert : @Flow J X Y de _ _ fn ((2/11)^h)

def forest (h k : ℕ) : Forest (W (k+h)) (W k) h := by
  induction h generalizing k with
  | zero =>
    let C : VariableCut (@root (W k)) :=
      ⟨fun _ => univ,fun _ _ h => ⟨rfl,h () (mem_univ _)⟩⟩
    refine ⟨Unit,inferInstance,inferInstance,by simp,root,C,?_,?_⟩
    · simp [VariableCut.size,C]
    · rw [pow_zero]; exact rootFlow
  | succ h ih =>
    let A := ih (k+1)
    letI := A.ft
    letI := A.de
    haveI : Nonempty (Fin (k+1+h)) := ⟨⟨0,by omega⟩⟩
    rw [show k+(h+1) = k+1+h by omega]
    refine ⟨I × A.J,inferInstance,inferInstance,?_,compW (gate k) A.fn,
      (cuts k).compose A.cut,?_,?_⟩
    · rw [Fintype.card_prod,A.card,pow_succ']; rfl
    · rw [composed_mean A.cut A.cert,A.size,pow_succ']
    · rw [pow_succ']; exact (flow k).compose A.cert

abbrev inputSize (h : ℕ) := (h+1)*7^h
def average (h : ℕ) : ℚ := ((h:ℚ)+1)*(35/8)^h

theorem family (h : ℕ) :
    ∃ (f : Cube (Fin (inputSize h)) → Bool) (P : Cover f),
      scCost P = average h ∧ Nonempty (Certificate f ((2/11)^h)) := by
  let A := forest h 1
  letI := A.ft
  letI := A.de
  let e : A.J × Fin (1+h) ≃ Fin (inputSize h) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod,A.card,Fintype.card_fin,Nat.add_comm 1 h,mul_comm])
  refine ⟨_,((A.cut.expand last).renameBy e).cover,?_,
      ⟨(ReadWord.certificate A.cert last last_fair).renameBy e⟩⟩
  rw [VariableCut.size_cover,VariableCut.size_rename,VariableCut.size_expand,A.size,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one,average]
  ring

theorem cost_lower (h : ℕ) (x y : ℚ) (hy : y ≤ (2/11:ℚ)^h*x) :
    (11/2:ℚ)^h * y ≤ x := by
  have he := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℚ) ≤ (11/2:ℚ)^h)
  rw [← mul_assoc,← mul_pow] at he
  norm_num at he
  exact he

theorem explicit_hard (h : ℕ) :
    ∃ (f : Cube (Fin (inputSize h)) → Bool) (P : Cover f),
      Balanced f ∧ scCost P = average h ∧ avgCoins f ((11/2)^h) ∧
      ∀ t : Tree (Fin (inputSize h)) Bool, (11/2:ℚ)^h * (1-2*err f t) ≤ cost t := by
  obtain ⟨f,P,hs,⟨B⟩⟩ := family h
  have ht (t : Tree (Fin (inputSize h)) Bool) :
      (11/2:ℚ)^h * (1-2*err f t) ≤ cost t := cost_lower h _ _ (B.deterministic t)
  exact ⟨f,P,B.balanced,hs,coins_of_tree ht,ht⟩

end Hypercube.Seven
