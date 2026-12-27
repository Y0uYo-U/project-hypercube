import Hypercube.TrackStep
import Hypercube.TrackAxes
import Hypercube.Marked

namespace Hypercube.Renew
open Word Finset Function

def room (b : ℕ) := if b = 0 then (1:ℚ) else 3/4

theorem power_one (b : ℕ) : (1:ℚ) ≤ s^b := one_le_pow₀ (by norm_num [s])

theorem times_one {L : ℚ} (h : 1 ≤ L) (b : ℕ) : 1 ≤ s^b*L :=
  one_le_mul_of_one_le_of_one_le (power_one _) h

def Transfer {J : Type} [Fintype J] [DecidableEq J] {k n : ℕ}
    {f : (J → W n) → W k} (P : VariableCut f) (b : ℕ) :=
  ∀ {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X]
    {g : (K → X) → W n} (B : VariableCut g) {U : ℚ} (d : ℕ),
    1 ≤ U → UniformWord B → Ready B U (d+b) (tax (d+b)) →
    Ready (P.compose B) (s^b*U) d (room b*tax d)

structure Crown (n k b : ℕ) where
  J : Type
  ft : Fintype J
  de : DecidableEq J
  card : @Fintype.card J ft = 7^b
  fn : (J → W n) → W k
  cut : VariableCut fn
  cert : @Flow J (W n) (W k) de _ _ fn ((2/11)^b)
  marked : @Marked J (W n) (W k) de _ _ fn ((2/11)^b) cut cert
  uniform : @UniformWord J (W n) (W k) ft de _ _ fn cut
  up : @Transfer J ft de k n fn cut b

theorem unit_law (k : ℕ) : UniformWord (unit (W k)) := by
  intro q F
  simp only [pgf,unit,card_univ,Fintype.card_unit,pow_one,avg_const,avg_scale]
  let e : (Unit → W k) ≃ W k := ⟨root,fun y _ => y,fun _ => rfl,fun _ => rfl⟩
  exact congrArg (q * ·) (avg_equiv e F)

def plain (k : ℕ) : Crown k k 0 := by
  have h : (2/11:ℚ)^0 = 1 := pow_zero _
  let F : Flow Unit (W k) (W k) root ((2/11)^0) :=
    { rootFlow with zp := by norm_num, step := by rw [h]; exact rootFlow.step }
  refine ⟨Unit,inferInstance,inferInstance,by simp,root,unit _,F,?_,unit_law _,?_⟩
  · intro x r hr
    exact hr () (mem_univ _)
  intro K X ft de fx nx g B U d _ _ ht
  simpa [room] using ready_unit B ht

def grow {k b n : ℕ} (A : Crown n (k+1) b) : Crown n k (b+1) := by
  letI := A.ft
  letI := A.de
  have h : (2/11:ℚ)^(b+1) = 2/11*(2/11)^b := pow_succ' _ _
  let C := (Seven.flow k).compose A.cert
  let F : Flow (Seven.I × A.J) (W n) (W k) (compW (Seven.gate k) A.fn) ((2/11)^(b+1)) :=
    { C with zp := by rw [h]; exact C.zp, step := by rw [h]; exact C.step }
  refine ⟨Seven.I × A.J,inferInstance,inferInstance,?_,_,(Seven.cuts k).compose A.cut,
    F,mark_comp _ _ (mark_seven k) _ _ A.marked,(Seven.gate_uniform k).compose A.uniform,?_⟩
  · rw [Fintype.card_prod,A.card,pow_succ']; rfl
  intro K X ft de fx nx g B U d hU hu ht
  have hr : Ready B U (d+1+b) (tax (d+1+b)) := by rw [show d+1+b = d+(b+1) by omega]; exact ht
  have hh : room b * tax (d+1) ≤ tax (d+1) := by
    unfold room; split <;> linarith [tax_pos (d+1)]
  have hp := relax _ (A.up B (d+1) hU hu hr) hh
  have hw := regular_step _ d (times_one hU b) (A.uniform.compose hu) hp
  rw [pow_succ' s,mul_assoc,room,if_neg (by omega)]
  exact ready_assoc _ _ _ hw

def crown (b k : ℕ) : Crown (k+b) k b := by
  induction b generalizing k with
  | zero => exact plain k
  | succ b ih =>
    rw [show k+(b+1) = k+1+b by omega]
    exact grow (ih (k+1))

end Hypercube.Renew
