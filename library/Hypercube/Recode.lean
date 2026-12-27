import Hypercube.SoftCompose
import Hypercube.SevenLaw

namespace Hypercube
open Function Finset

variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    {f : (I → X) → Y} {a : ℚ}

def Soft.map (A : Soft I X Y f a) (e : Y ≃ Z) : Soft I X Z (e ∘ f) a where
  report r := (A.report r).mix fun y => Law.point (y.map e)
  p := A.p
  zp := A.zp
  empty := by
    apply Law.one_point
    intro F
    rw [Law.E_mix,A.empty,Law.E_point,Law.E_point]; rfl
  full x := by
    apply Law.one_point
    intro F
    rw [Law.E_mix,A.full,Law.E_point,Law.E_point]; rfl
  initial := A.initial
  dom r := by
    apply le_trans _ (A.dom r)
    rw [Law.E_mix]
    apply Law.mono
    intro o
    cases o <;> simp
  step := A.step
  reveal r i hi := by
    obtain ⟨q,hq,h⟩ := A.reveal r i hi
    refine ⟨q,hq,fun F => ?_⟩
    simp only [Law.E_mix,Law.E_point]
    have he := h (fun y => F (y.map e))
    simp only [Option.map_some,Option.map_none] at he
    rwa [← avg_equiv e (fun z => F (some z))]

def VariableCut.map (P : VariableCut f) (u : Y → Z) : VariableCut (u ∘ f) where
  keep := P.keep
  stable x y h := ⟨(P.stable x y h).1,congrArg u (P.stable x y h).2⟩

omit [Nonempty X] [DecidableEq Y] [DecidableEq Z] in
theorem UniformWord.map {P : VariableCut f} (H : UniformWord P) (e : Y ≃ Z) :
    UniformWord (P.map e) := by
  intro q F
  rw [← avg_equiv e F]
  exact H q (fun y => F (e y))

omit [Nonempty X] [DecidableEq Y] [DecidableEq Z] in
theorem UniformWord.fst {f : (I → X) → Y × Z} {P : VariableCut f}
    [Nonempty Z] (H : UniformWord P) : UniformWord (P.map Prod.fst) := by
  intro q F
  have he := H q (fun y => F y.1)
  rw [avg_pair (fun y : Y × Z => F y.1)] at he
  simp only [avg_const] at he
  exact he

end Hypercube
