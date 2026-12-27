import Hypercube.FourCore

namespace Hypercube.LocalGap
open Function Finset

def fits (z : Face U) (x : A) : Bool :=
  ((z 0).getD (x 0) == x 0) && ((z 1).getD (x 1) == x 1) &&
  ((z 2).getD (x 2) == x 2) && ((z 3).getD (x 3) == x 3)

theorem fits_iff (z : Face U) (x : A) : fits z x ↔ x ∈ fiber z := by
  rw [fiber_iff]
  simp only [fits,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ i b hi
    calc
      _ = (z i).getD (x i) := by
        fin_cases i
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
      _ = b := by simp [hi]
  · intro h
    have he (i : U) : (z i).getD (x i) = x i := by
      cases hi : z i
      · rfl
      · exact (h i _ hi).symm
    simp only [he,and_self]

def load (z : Face U) (x : A) := enumerate fun y => if fits z y then 0 else edge x y
def how (z : Face U) := (z 0).isSome.toNat+(z 1).isSome.toNat+
  (z 2).isSome.toNat+(z 3).isSome.toNat

def inside (z : Face U) (F : A → ℕ) := enumerate fun x => if fits z x then F x else 0
def check (z : Face U) : Prop :=
   inside z (fun x => 4+load z x) ≤
     inside z (fun x => how z + deg x + 2*mark x) + 4*(inside z mark/2)
instance (z : Face U) : Decidable (check z) := by unfold check; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem faces81 : ∀ a b c d : Option Bool, check (vec a b c d) := by decide +kernel

theorem how_eq (z : Face U) : how z = width z := by
  have h : ∀ a b c d : Option Bool, how (vec a b c d) = width (vec a b c d) := by decide +kernel
  have e := h (z 0) (z 1) (z 2) (z 3)
  rwa [eta] at e

theorem inside_sum (z : Face U) (F : A → ℕ) : inside z F = ∑ x ∈ fiber z, F x := by
  rw [inside,← list_sum]
  simp only [fits_iff,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem odd_bound (z : Face U) :
    ∑ x ∈ fiber z, (4+load z x) ≤
    (∑ x ∈ fiber z, (width z + deg x + 2*mark x)) + 4*((∑ x ∈ fiber z, mark x)/2) := by
  have he := faces81 (z 0) (z 1) (z 2) (z 3)
  rw [eta] at he
  simpa only [check,inside_sum,how_eq] using he

theorem load_eq (z : Face U) (x : A) : (load z x : ℚ) = ∑ y, W x y * exits z y := by
  rw [load,← list_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  simp only [fits_iff,exits,W]
  split <;> simp

end Hypercube.LocalGap
