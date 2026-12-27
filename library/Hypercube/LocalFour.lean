import Hypercube.OddTotal
import Hypercube.LocalCompose

namespace Hypercube.LocalGap
open Finset Function

def pattern (a : Fin 13) : Face U := match a.val with
  | 0 => vec (some false) (some false) (some false) (some true)
  | 1 => vec (some false) (some true) (some true) (some true)
  | 2 => vec (some true) (some false) (some false) (some false)
  | 3 => vec (some true) (some false) (some false) (some true)
  | 4 => vec (some false) (some false) (some false) (some false)
  | 5 => vec (some false) (some false) (some true) (some true)
  | 6 => vec (some false) (some true) (some false) (some true)
  | 7 => vec (some false) (some true) (some true) (some false)
  | 8 => vec (some false) none none (some false)
  | 9 => vec (some true) (some true) none none
  | 10 => vec (some true) none (some true) none
  | 11 => vec none (some false) (some true) none
  | _ => vec none (some true) (some false) none

def tickets (x : A) (a : Fin 13) : ℕ :=
  if fits (pattern a) x then (if a.val < 4 then 2 else 1) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem four_check :
    (∀ a b c d : Bool, ∑ i, tickets (vec a b c d) i = 2) ∧
    (∀ a b c d : Bool, ∀ i : Fin 13, fits (pattern i) (vec a b c d) →
       g (vec a b c d) = decide (i.val < 3)) ∧
    enumerate (fun x => ∑ i, tickets x i * width (pattern i)) = 88 := by decide +kernel

theorem two (x : A) : ∑ i, tickets x i = 2 := by
  have h := four_check.1 (x 0) (x 1) (x 2) (x 3)
  rwa [eta] at h

theorem label (x : A) (i : Fin 13) (h : fits (pattern i) x) :
    g x = decide (i.val < 3) := by
  have he := four_check.2.1 (x 0) (x 1) (x 2) (x 3) i
  rw [eta] at he
  exact he h

def dist (x : A) : Law (Fin 13) where
  p i := tickets x i / 2
  nn i := by positivity
  one := by rw [show (∑ i, (tickets x i : ℚ)/2) =
      ∑ i, (tickets x i : ℚ) * (2:ℚ)⁻¹ by simp [div_eq_mul_inv],
      ← sum_mul,← Nat.cast_sum,two]; norm_num

theorem fits_agree (z : Face U) (x y : A) (h : ∀ i ∈ fixed z, x i = y i) :
    fits z x = fits z y := by
  have aux (a b : A) (he : ∀ i ∈ fixed z, a i = b i) (ha : Mem z a) : Mem z b := by
    intro i c hc
    rw [← he i (by simp [hc])]; exact ha i c hc
  apply Bool.eq_iff_iff.mpr
  rw [fits_iff,fits_iff,fiber_iff,fiber_iff]
  exact ⟨aux x y h,aux y x (fun i hi => (h i hi).symm)⟩

def four_local : Local g :=
  Local.realize dist (fun i => fixed (pattern i)) (by
    intro x y i h
    have he := fits_agree _ _ _ h
    constructor
    · simp only [dist,tickets,he]
    · intro hn
      have hx : fits (pattern i) x := by
        by_contra hh
        apply hn
        simp [dist,tickets,hh]
      exact (label x i hx).trans (label y i (he ▸ hx)).symm)

theorem four_load (x : A) : four_local.load x =
    (↑(∑ i, tickets x i * width (pattern i)):ℚ)/2 := by
  rw [four_local,Local.realize_load,Law.E,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  change (tickets x i:ℚ)/2 * width (pattern i) = _
  ring

theorem four_price : four_local.size = 11/4 := by
  have h : (∑ x, ∑ i, tickets x i * width (pattern i)) = 88 :=
    (list_sum _).trans four_check.2.2
  rw [Local.size,avg,card]
  simp only [four_load,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,h]
  norm_num

end Hypercube.LocalGap
