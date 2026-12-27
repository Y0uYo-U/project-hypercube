import Hypercube.Veil

namespace Hypercube.Soft
open Finset Function Veil
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {a : ℚ} {f : (I → X) → Y}

def replace (F : Y → ℚ) (o : Option Y) := o.elim (avg F) F

theorem harmonic (A : Soft I X Y f a) (F : Y → ℚ) (r : I → Option X) :
    (A.report r).E (replace F) = Veil.cond r (fun x => F (f x)) := by
  by_cases h : ∃ i, r i = none
  · obtain ⟨i,hi⟩ := h
    have small (z : X) :
        (univ.filter fun j => update r i (some z) j = none).card <
        (univ.filter fun j => r j = none).card := by
      apply card_lt_card
      constructor
      · intro j hj
        by_cases e : j = i
        · subst j; simp at hj
        · simpa [e] using hj
      · intro hs
        have he := hs (show i ∈ univ.filter fun j => r j = none by simp [hi])
        simp at he
    obtain ⟨q,_,hq⟩ := A.reveal r i hi
    have ht := hq (replace F)
    have he : avg (fun y => replace F (some y)) = replace F none := rfl
    rw [he,sub_self,mul_zero,add_zero] at ht
    rw [← ht, ← avg_split r i hi]
    apply congrArg avg
    funext z
    exact harmonic A F (update r i (some z))
  push Not at h
  obtain ⟨x⟩ := ‹Nonempty X›
  let z := view r (fun _ => x)
  have he : r = fun i => some (z i) := by
    funext i
    cases hi : r i
    · exact (h i hi).elim
    · simp [z,view,hi]
  rw [he,A.full,Law.E_point]
  exact (avg_const (X := I → X) _).symm
termination_by (univ.filter fun j => r j = none).card
decreasing_by all_goals exact small _

theorem uniform (A : Soft I X Y f a) (F : Y → ℚ) :
    avg (fun x => F (f x)) = avg F := by
  have h := A.harmonic F (fun _ => none)
  rw [A.empty,Law.E_point] at h
  exact h.symm

theorem hard (A : Soft I X Y f a) (π : Y → Bool)
    (hp : avg (fun y => sign (π y)) = 0) (r : I → Option X)
    (hf : ∀ x y, f (view r x) = f (view r y)) : 1 ≤ A.p r := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let z := f (view r (fun _ => x))
  let F := fun y => sign (π y)
  have hh : (A.report r).E (replace F) = sign (π z) := by
    rw [A.harmonic]
    unfold Veil.cond
    have he (y : I → X) : f (view r y) = z := hf y _
    simp only [he,avg_const]
    rfl
  have hle (y : Option Y) : |replace F y| ≤ seen y := by
    cases y with
    | none => change |avg (fun y => sign (π y))| ≤ 0; simp [hp]
    | some y => change |sign (π y)| ≤ 1; simp
  have he := ((A.report r).abs (replace F)).trans
    (((A.report r).mono hle).trans (A.dom r))
  simpa only [hh,abs_sign] using he

end Hypercube.Soft
