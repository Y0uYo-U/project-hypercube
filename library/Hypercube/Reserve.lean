import Hypercube.OneLeft
import Hypercube.SoftTruth

namespace Hypercube.Renew
open Finset Function

variable {I H T Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Nonempty H] [Fintype T] [Nonempty T]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {f : (I → H) → Y} (P : VariableCut f)

abbrev Args (I H T : Type) := I ⊕ Bool → H × T
abbrev Obs (I H T : Type) := I ⊕ Bool → Option (H × T)

def takeHeads (x : Args I H T) (i : I) : H := (x (.inl i)).1
def given (r : Obs I H T) (i : I) := (r (.inl i)).map Prod.fst
def paid (r : Obs I H T) : Bool := (r (.inr false)).isSome || (r (.inr true)).isSome
def charged (r : Obs I H T) : ℚ := if paid r then 1 else 0

def pair (h : I ⊕ Bool → H) (t : I ⊕ Bool → T) : Args I H T := fun i => (h i,t i)

omit [DecidableEq H] [Nonempty H] [Nonempty T] in
theorem avg_parts (F : Args I H T → ℚ) :
    avg F = avg (fun h => avg (fun t => F (pair h t))) := by
  let e := Equiv.arrowProdEquivProdArrow (I ⊕ Bool) (fun _ => H) (fun _ => T)
  rw [← avg_reindex e F,avg_pair]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype T] [Nonempty T] in
theorem projected (r : Obs I H T) (x : Args I H T) :
    takeHeads (Veil.view r x) = Veil.view (given r) (takeHeads x) := by
  funext i
  cases he : r (.inl i) <;> simp [takeHeads,Veil.view,given,he]

omit [DecidableEq H] in
theorem forget (F : (I → H) → ℚ) :
    avg (fun x : Args I H T => F (takeHeads x)) = avg F := by
  rw [avg_parts]
  have he (h : I ⊕ Bool → H) (t : I ⊕ Bool → T) : takeHeads (pair h t) = h ∘ Sum.inl := rfl
  simp only [he,avg_const]
  let e := Equiv.sumArrowEquivProdArrow I Bool H
  rw [← avg_reindex e,avg_pair]
  have hz (h : I → H) (b : Bool → H) : e.symm (h,b) ∘ Sum.inl = h := rfl
  simp only [hz,avg_const]

def signal (r : Obs I H T) (x : Args I H T) : Bool :=
  paid r && decide ((Veil.left P (given r) (takeHeads x)).card ≤ 1)

omit [Fintype I] [DecidableEq I] [Fintype H] [Nonempty H]
    [Fintype T] [Nonempty T] in
theorem signal_off (x : Args I H T) : signal P (fun _ => none) x = false := rfl

omit [Fintype I] [DecidableEq I] [Fintype H] [Nonempty H]
    [Fintype T] [Nonempty T] in
theorem signal_on (x : Args I H T) : signal P (fun i => some (x i)) x = true := by
  simp [signal,paid,Veil.left,given]

omit [Fintype I] [Fintype H] [Nonempty H] [Fintype T] [Nonempty T] in
theorem persists (r : Obs I H T) (i : I ⊕ Bool) (a : H × T) (x : Args I H T)
    (_ : r i = none) (h : signal P r x = true) :
    signal P (update r i (some a)) x = true := by
  simp only [signal,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  constructor
  · rcases i with i|b
    · simpa [paid] using h.1
    cases b <;> simp [paid]
  · apply le_trans _ h.2
    apply card_le_card
    intro j hj
    rw [Veil.left,mem_filter] at hj ⊢
    refine ⟨hj.1,?_⟩
    by_cases he : Sum.inl j = i
    · subst i; simp [given] at hj
    simpa [given,he] using hj.2

def Guard (g : Args I H T → Z) :=
  ∀ (r : Obs I H T) (h : I ⊕ Bool → H),
    signal P r (Veil.view r (pair h (fun _ => Classical.choice (inferInstance : Nonempty T)))) = false →
    ∀ F : Z → ℚ, avg (fun t => F (g (Veil.view r (pair h t)))) = avg F

noncomputable def event {g : Args I H T → Z} (hg : Guard P g) : Veil.Event g where
  tag := signal P
  start := signal_off P
  finish := signal_on P
  up := persists P
  secret := by
    intro r F
    unfold Veil.cond
    rw [avg_parts,avg_parts (fun x => if signal P r (Veil.view r x) then 0 else avg F)]
    apply congrArg avg
    funext h
    let t₀ : I ⊕ Bool → T := fun _ => Classical.choice (inferInstance : Nonempty T)
    have he (t : I ⊕ Bool → T) :
        signal P r (Veil.view r (pair h t)) = signal P r (Veil.view r (pair h t₀)) := by
      unfold signal
      rw [projected,projected]
      rfl
    simp_rw [he]
    cases hz : signal P r (Veil.view r (pair h t₀)) with
    | true => simp
    | false => simpa using hg r h hz F

end Hypercube.Renew
