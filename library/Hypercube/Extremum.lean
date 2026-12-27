import Hypercube.SharpFee
import Hypercube.PreviewTree
import Mathlib.Data.Real.Archimedean

namespace Hypercube.Preview
open Function Optimum
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The price is in [0,1]. The input parameter p is accuracy. -/
def prices (f : Cube I → Bool) (p : ℝ) : Set ℝ :=
  {κ | 0 ≤ κ ∧ κ ≤ 1 ∧ noGain f (two (2*p-1)) (fee κ)}

def critical (f : Cube I → Bool) (p : ℝ) := sInf (prices f p)
def symmetric (f : Cube I → Bool) := ∀ (e : Equiv.Perm I) (x : Cube I), f (x ∘ e) = f x

theorem symmetric_or : symmetric Switch.either := by
  have he (x : Cube Bool) : Switch.either x = true ↔ ∃ i, x i = true := by
    simp [Switch.either,Bool.exists_bool]
  intro e x
  apply Bool.eq_iff_iff.mpr
  rw [he,he]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨i,h⟩ => ⟨e.symm i,by simpa using h⟩⟩

theorem critical_le (f : Cube I → Bool) {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    critical f p ≤ 2*p-1 := by
  apply csInf_le
  · exact ⟨0,fun _ hx => hx.1⟩
  exact ⟨by linarith,by linarith,upper _ le_rfl⟩

theorem critical_eq {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    critical Switch.either p = 2*p-1 := by
  refine le_antisymm (critical_le _ hp hq) ?_
  apply le_csInf
  · exact ⟨2*p-1,by linarith,by linarith,upper _ le_rfl⟩
  intro b hb
  exact (sharp (u := 2*p-1) (by linarith) (by linarith) b).mp hb.2.2

/-- The two suprema in Questions 7.3 and 7.4 are both maxima. -/
theorem maxima {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    IsGreatest {z : ℝ | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (f : Cube I → Bool), symmetric f ∧ critical f p = z} (2*p-1) ∧
    IsGreatest {z : ℝ | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (f : Cube I → Bool), critical f p = z} (2*p-1) := by
  constructor
  · refine ⟨⟨Bool,inferInstance,inferInstance,Switch.either,symmetric_or,critical_eq hp hq⟩,?_⟩
    rintro z ⟨I,hI,dI,f,_,rfl⟩
    exact critical_le _ hp hq
  · refine ⟨⟨Bool,inferInstance,inferInstance,Switch.either,critical_eq hp hq⟩,?_⟩
    rintro z ⟨I,hI,dI,f,rfl⟩
    exact critical_le _ hp hq

theorem price_equals_value (f : Cube I → Bool) (p κ : ℝ)
    (h : noGain f (two (2*p-1)) (fee κ)) :
    free f (two (2*p-1)) (fee κ) (value f blank) ∧
      (∀ c, free f (two (2*p-1)) (fee κ) c → (value f blank : ℝ) ≤ c) :=
  is_minimum f (by simp [fee]) (by norm_num [fee]) (.inr rfl) h

end
end Hypercube.Preview
