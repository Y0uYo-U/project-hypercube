import Hypercube.Universal
import Hypercube.Seeds

namespace Hypercube.Prediction
open MeasureTheory

variable {D : Type} [Fintype D] [DecidableEq D] {c : ℚ} {g : Cube D → Bool}

theorem coins_iff : avgCoins g c ↔ linear g c := by
  refine ⟨fun h t => ?_, fun h => coins_of_tree h⟩
  have he := h (Measure.dirac ()) (fun _ => t) (integrable_const _) (integrable_const _)
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at he
  exact_mod_cast he

theorem curve (ha : IsA g c) (hc : 0 < c) :
    universal g c ↔ sharpCoins g c := by
  rw [← Optimum.value_eq ha] at hc ⊢
  rw [(criterion g).1]
  refine ⟨fun h => ?_,fun h => coins_iff.mp h.1⟩
  obtain ⟨A⟩ := (sharp_iff (Optimum.attained g) hc).mpr h
  exact ⟨coins_iff.mpr h,fun _ he hh => mix_guess A.low.balanced (Optimum.attained g) he hh⟩

end Hypercube.Prediction
