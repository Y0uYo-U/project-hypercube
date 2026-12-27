import Hypercube.DegreeMoment
import Hypercube.OddTotal
import Hypercube.Route
import Hypercube.Schedule

namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f : Cube (I ⊕ J) → Bool}

theorem avg_exchange {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℚ) :
    avg (fun x => avg (F x)) = avg (fun y => avg (fun x => F x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]; ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
def Cover.onLeft (P : Cover f) (z : Cube J) : Cover (fun _ : Cube I => false) where
  atInput x := P.atInput (Sum.elim x z) ∘ Sum.inl
  contains x i b h := P.contains (Sum.elim x z) (.inl i) b h
  constant x y h := by
    have he : Mem (P.atInput (Sum.elim x z)) (Sum.elim y z) := by
      rintro (i|j) b hb
      · exact h i b hb
      · exact P.contains (Sum.elim x z) (.inr j) b hb
    exact ⟨by rw [(P.constant _ _ he).1],rfl⟩

omit [DecidableEq I] in
theorem width_indicator (r : Face I) :
    width r = ∑ i, if (r i).isSome then 1 else 0 := by
  simpa only [width,Nat.cast_id] using
    (sum_boole (R := ℕ) (fun i => (r i).isSome = true) univ).symm

omit [DecidableEq I] [DecidableEq J] in
theorem width_union (r : Face (I ⊕ J)) :
    width r = width (r ∘ Sum.inl) + width (r ∘ Sum.inr) := by
  rw [width_indicator,Fintype.sum_sum_type,width_indicator,width_indicator]; rfl

omit [DecidableEq I] in
theorem width_le_card (r : Face I) : width r ≤ Fintype.card I := card_le_univ _

def toggle (x : Cube I) (i : I) := update x i (!(x i))
def toggleEquiv (i : I) : Cube I ≃ Cube I :=
  Involutive.toPerm (fun x => toggle x i) (by
    intro x; simp [toggle])

theorem exit_flip (P : Cover f) (x : Cube I) (z : Cube J) (j : J) :
    exits (P.atInput (Sum.elim x z)) (Sum.elim x (toggle z j)) =
      if (P.atInput (Sum.elim x z) (.inr j)).isSome then 1 else 0 := by
  cases hj : P.atInput (Sum.elim x z) (.inr j) with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    apply exits_eq
    rintro (i|l) b hb
    · exact P.contains (Sum.elim x z) (.inl i) b hb
    · have hn : l ≠ j := fun he => by rw [he,hj] at hb; contradiction
      change toggle z j l = b
      rw [toggle,update_of_ne hn]
      exact P.contains _ (.inr l) b hb
  | some b =>
    change _ = 1
    apply exits_ne
    intro h
    have h1 : z j = b := P.contains _ (.inr j) b hj
    have h2 : toggle z j j = b := h _ _ hj
    simp [toggle,h1] at h2

theorem xor_change (x y : Cube I) (i : I) (h : x i ≠ y i)
    (hu : ∀ j, j ≠ i → x j = y j) : xorAll x ≠ xorAll y := by
  intro he
  have hs := congrArg sign he
  rw [xor_character,xor_character,sign_parity,sign_parity,
    ← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => sign (y j)) (mem_univ i)] at hs
  have hp : ∏ j ∈ univ.erase i, sign (x j) = ∏ j ∈ univ.erase i, sign (y j) :=
    prod_congr rfl fun j hj => congrArg sign (hu j (mem_erase.mp hj).1)
  rw [hp] at hs
  have hn : ∏ j ∈ univ.erase i, sign (y j) ≠ 0 := prod_ne_zero_iff.mpr (by
    intro j _; cases y j <;> norm_num [sign])
  exact h (Word.sign_inj (mul_right_cancel₀ hn (mul_left_cancel₀ (by norm_num) hs)))

end Hypercube
