import Hypercube.SevenSpill

namespace Hypercube.Seven
open Finset Word

/-- The original and modified versions share the same inputs. Only the
original must have unbiased output and a reveal certificate. -/
structure Coupling (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] (h d : ℕ) where
  J : Type
  ft : Fintype J
  de : DecidableEq J
  card : @Fintype.card J ft = 7^h
  f : (J → X) → Y
  A : VariableCut f
  cert : @Flow J X Y de _ _ f ((2/11)^h)
  independent : @UniformWord J X Y ft de _ _ f A
  moment : @Small J X Y ft de _ f A h
  g : (J → X) → Y
  B : VariableCut g
  cap : limit B h d
  rare : @avg (J → X) (by letI := ft; letI := de; infer_instance) (loss A B h d) ≤ budget d

def coupled (h k d : ℕ) : Coupling (W (k+h)) (W k) h d := by
  induction h generalizing k d with
  | zero =>
    let C : VariableCut (@root (W k)) :=
      ⟨fun _ => univ,fun _ _ h => ⟨rfl,h () (mem_univ _)⟩⟩
    refine ⟨Unit,inferInstance,inferInstance,by simp,root,C,?_,?_,?_,root,C,?_,?_⟩
    · rw [pow_zero]; exact rootFlow
    · intro q F
      let e : (Unit → W k) ≃ W k :=
        ⟨root,fun x _ => x,fun _ => rfl,fun _ => rfl⟩
      have he : avg (fun x => F (root x)) = avg F := avg_equiv e F
      simp [C,pgf,avg_scale,he]
    · intro t _ _
      simp [pgf,C,sq_nonneg]
    · intro x
      simp only [C,card_univ,Fintype.card_unit,Nat.cast_one]
      linarith [threshold_one 0 d]
    · have he (x : Unit → W k) : good C C 0 d x := ⟨rfl,by simpa [C] using threshold_one 0 d⟩
      have hz : loss C C 0 d = fun _ => 0 := funext fun x => if_pos (he x)
      rw [hz]
      simp only [avg,sum_const_zero,zero_div]
      unfold budget; positivity
  | succ h ih =>
    let P := ih (k+1) (d+1)
    letI := P.ft
    letI := P.de
    rw [show k+(h+1) = k+1+h by omega]
    have hm := small_step P.independent P.moment
    refine ⟨I × P.J,inferInstance,inferInstance,?_,_,regular P.A,?_,
      (gate_uniform k).compose P.independent,hm,_,limited P.B h d,cap_step P.cap,
      spill_step P.A P.B h d P.rare hm⟩
    · rw [Fintype.card_prod,P.card,pow_succ']; rfl
    · rw [pow_succ']; exact (flow k).compose P.cert

end Hypercube.Seven
