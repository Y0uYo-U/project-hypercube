import Hypercube.ReserveCost
import Hypercube.SevenLaw

/-! For a zero-length output alphabet mere uniformity cannot locate the
selected cell. A deterministic report still records its completion. -/
namespace Hypercube.Renew
open Finset Function Word
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
  [DecidableEq Y] {f : (I → Y) → Z} {g : (J → X) → Y} {a b : ℚ}

def Marked (P : VariableCut f) (A : Flow I Y Z f a) :=
  ∀ (x : I → Y) (r : I → Option Y), (∀ i ∈ P.keep x, r i = some (x i)) →
    A.emit r = some (f x)

omit [DecidableEq Y] in
theorem mark_comp (P : VariableCut f) (A : Flow I Y Z f a) (m : Marked P A)
    (Q : VariableCut g) (B : Flow J X Y g b) (n : Marked Q B) :
    Marked (P.compose Q) (A.compose B) := by
  intro x r h
  apply m (fun i => g (block x i)) (B.status r)
  intro i hi
  apply n (block x i) (block r i)
  intro j hj
  exact h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)

omit [Fintype I] [Nonempty Y] in
theorem mark_hard (P : VariableCut f) (A : Flow I Y Z f a) (m : Marked P A)
    (r : I → Option Y) (x : I → Y) (h : Veil.left P r (Veil.view r x) = ∅) : 1 ≤ A.p r := by
  have he : A.emit r = some (f (Veil.view r x)) := by
    apply m
    intro i hi
    cases e : r i
    · have hh : i ∈ Veil.left P r (Veil.view r x) := mem_filter.mpr ⟨hi,e⟩
      simp [h] at hh
    · simp [Veil.view,e]
  simpa only [he,seen_some] using A.dom r

open Seven in
theorem mark_seven (k : ℕ) : Marked (Seven.cuts k) (Seven.flow k) := by
  intro x r h
  let u : Cube Seven.I := fun i => x i 0
  have hh (i) (hi : i ∈ Seven.keep u) : Seven.heads r i = some (u i) := by
    simp only [Seven.heads,h i hi,Option.map_some,u]
  have he : Seven.keep u = Seven.required (Seven.heads r) := by
    apply Seven.stable
    intro i hi
    simp [fill,hh i hi]
  have hd : Seven.ready (Seven.heads r) := by
    intro i hi
    change i ∈ Seven.required (Seven.heads r) at hi
    rw [← he] at hi
    simp [hh _ hi]
  change Seven.showWord (Seven.heads r) (Seven.tails r) = some (Seven.gate k x)
  rw [Seven.showWord,if_pos hd,←he]
  apply congrArg some
  apply combine_congr
  intro i hi
  funext j
  simp [Seven.tails,h _ hi]

def fourCut (k : ℕ) : VariableCut (Word.gate k) := ⟨(Word.cuts k).keep,(Word.cuts k).stable⟩

open Matching in
theorem mark_four (k : ℕ) : Marked (fourCut k) (Word.flow k) := by
  intro x r h
  let u : Cube I4 := fun i => x i 0
  have hh (i) (hi : i ∈ Matching.keep u) : Word.heads r i = some (u i) := by
    simp only [Word.heads,h i hi,Option.map_some,u]
  have he : Matching.keep u = Word.required (Word.heads r) := by
    apply (Matching.cuts.stable _ _ ?_).1
    intro i hi
    simp [fill,hh i hi]
  have hd : Word.ready (Word.heads r) := by
    intro i hi
    change i ∈ Word.required (Word.heads r) at hi
    rw [← he] at hi
    simp [hh _ hi]
  change Word.showWord (Word.heads r) (Word.tails r) = some (Word.gate k x)
  rw [Word.showWord,if_pos hd,←he]
  apply congrArg some
  apply combine_congr
  intro i hi
  funext j
  simp [Word.tails,h _ hi]

end Hypercube.Renew
