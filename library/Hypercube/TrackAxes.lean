import Hypercube.Tracking

namespace Hypercube.Renew
open Function Finset Word

variable {I J K X Y Z V : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype X] {d : ℕ} {L a : ℚ}

def send (U : Blank I X) (e : I ≃ J) : Blank J X where
  keep x := (U.keep (x ∘ e)).image e
  stable x y h := by
    obtain ⟨he,_⟩ := U.stable (x ∘ e) (y ∘ e) (fun i hi => h _ (mem_image_of_mem e hi))
    exact ⟨by rw [he],rfl⟩

def axes (e : I ≃ J) : (J → X) ≃ (I → X) :=
  ⟨fun x => x ∘ e,fun y => y ∘ e.symm,fun x => by funext i; simp,fun y => by funext i; simp⟩

theorem lift_axes {f : (I → X) → Y} {g : (J → X) → Z}
    (P : VariableCut f) (Q : VariableCut g) (e : I ≃ J) (h : Ready P L d a)
    (he : ∀ x j, j ∈ Q.keep x ↔ e.symm j ∈ P.keep (x ∘ e)) : Ready Q L d a := by
  have hm (x : J → X) : Q.keep x = (P.keep (x ∘ e)).image e := by
    ext i
    rw [he,mem_image]
    exact ⟨fun hh => ⟨_,hh,e.apply_symm_apply _⟩,by rintro ⟨k,hk,rfl⟩; simpa⟩
  obtain ⟨hs,U,hw,hh⟩ := h
  refine ⟨?_,send U e,?_,?_⟩
  · intro t ht hp
    rw [pgf]
    simp only [hm,card_image_of_injective _ e.injective]
    exact (avg_equiv (axes e) (fun x => (1+t)^(P.keep x).card)).le.trans (hs t ht hp)
  · intro x
    simp only [send,card_image_of_injective _ e.injective]
    exact hw _
  rw [← avg_equiv (axes e) (miss P U L d)] at hh
  apply le_trans _ hh
  apply avg_mono
  intro x
  by_cases hf : smallCell P U L d (x ∘ e)
  · have hq : smallCell Q (send U e) L d x := by
      rw [smallCell,hm,card_image_of_injective _ e.injective]
      exact ⟨by rw [hf.1]; rfl,hf.2⟩
    rw [miss,if_pos hq]
    exact miss_nn ..
  change _ ≤ miss P U L d (x ∘ e)
  unfold miss
  rw [if_neg hf]
  split <;> norm_num

def unit (X : Type) : VariableCut (@root X) :=
  ⟨fun _ => univ,fun _ _ h => ⟨rfl,h () (mem_univ _)⟩⟩

theorem ready_unit {g : (J → X) → Y} (B : VariableCut g) (h : Ready B L d a) :
    Ready ((unit Y).compose B) L d a := by
  let e : J ≃ Unit × J := ⟨fun i => ((),i),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  apply lift_axes B _ e h
  rintro x ⟨⟨⟩,j⟩
  simp only [VariableCut.compose,unit,joined_mem,mem_univ,true_and]
  rfl

theorem ready_assoc {f : (I → Z) → V} {g : (J → Y) → Z} {u : (K → X) → Y}
    (A : VariableCut f) (B : VariableCut g) (C : VariableCut u)
    (h : Ready (A.compose (B.compose C)) L d a) :
    Ready ((A.compose B).compose C) L d a := by
  apply lift_axes _ _ (Equiv.prodAssoc I J K).symm h
  rintro x ⟨⟨i,j⟩,k⟩
  simp only [VariableCut.compose,Equiv.symm_symm,Equiv.prodAssoc_apply,joined_mem,and_assoc]
  rfl

end Hypercube.Renew
