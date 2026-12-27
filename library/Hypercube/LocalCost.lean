import Hypercube.LocalRoute

namespace Hypercube.LocalGap
open Finset Function
variable {T M : Type} [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M]
   (P : Cover (fun _ : Cube (V T M) => false))

def coreCharge (u : Cube (V T M)) :=
    ∑ i, ∑ y, W (first u i) y * exits (P.atInput u) (go u (.inl (i,y)))

def maskCharge (u : Cube (V T M)) :=
    ∑ j, weight u (.inr j) * exits (P.atInput u) (go u (.inr j))

def leftSize (u : Cube (V T M)) := (width (P.atInput u ∘ Sum.inl) : ℚ)
def rightSize (u : Cube (V T M)) := (width (P.atInput u ∘ Sum.inr) : ℚ)

theorem core_exit (x : T → A) (z : Cube M) (i : T) (y : A) :
    exits (P.atInput (pack x z)) (pack (update x i y) z) =
      exits (((P.onLeft z).slice x i).atInput (x i)) y := by
  rw [Cover.slice_self]
  change _ = exits (block (P.atInput (pack x z) ∘ Sum.inl) i) y
  have he : Mem (P.atInput (pack x z)) (pack (update x i y) z) ↔
      Mem (block (P.atInput (pack x z) ∘ Sum.inl) i) y := by
    constructor
    · intro h j b hb
      have hi := h (.inl (i,j)) b hb
      simpa [pack] using hi
    · rintro h (⟨l,j⟩ | a) b hb
      · by_cases hl : l = i
        · subst l; simpa [pack] using h j b hb
        · simpa [pack,hl] using P.contains (pack x z) (.inl (l,j)) b hb
      · exact P.contains (pack x z) (.inr a) b hb
  by_cases h : Mem (P.atInput (pack x z)) (pack (update x i y) z)
  · rw [exits_eq _ _ h,exits_eq _ _ (he.mp h)]
  · rw [exits_ne _ _ h,exits_ne _ _ (mt he.mpr h)]

theorem core_cost (z : Cube M) :
    avg (fun x => coreCharge P (pack x z)) ≤ avg (fun x => leftSize P (pack x z)) := by
  let e : (T → A) ≃ Cube (T × U) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  have he : avg (fun x => leftSize P (pack x z)) = scCost (P.onLeft z) :=
    avg_equiv e (fun x => (width ((P.onLeft z).atInput x):ℚ))
  rw [he,Cover.slice_cost]
  simp only [coreCharge,go,first_pack,second_pack,core_exit]
  rw [VariableCut.sum_avg (fun i x => ∑ y, W (x i) y *
      exits (((P.onLeft z).slice x i).atInput (x i)) y)]
  apply sum_le_sum
  intro i _
  rw [resample_avg i]
  apply avg_mono
  intro x
  simp only [Cover.slice,update_self,update_idem]
  exact cuts_bound ((P.onLeft z).slice x i)

theorem core_mean : avg (coreCharge P) ≤ avg (leftSize P) := by
  rw [avg_pack,avg_pack,avg_exchange (fun x z => coreCharge P (pack x z)),
     avg_exchange (fun x z => leftSize P (pack x z))]
  exact avg_mono (core_cost P)

theorem mask_id (x : T → A) (z : Cube M) :
    maskCharge P (pack x z) = (rest x / (Fintype.card M:ℚ)) * rightSize P (pack x z) := by
  simp only [maskCharge,weight,go,first_pack,second_pack,← mul_sum]
  simp only [pack,exit_flip]
  rw [rightSize,width_indicator,Nat.cast_sum]
  simp only [Function.comp_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem mask_cost [Nonempty M] (hm : Fintype.card M = 7*Fintype.card T)
    (x : T → A) (z : Cube M) :
    maskCharge P (pack x z) ≤ rightSize P (pack x z) + allowance x := by
  have hm' : (Fintype.card M:ℚ) = 7 * (Fintype.card T:ℚ) := by exact_mod_cast hm
  have h₁ : rest x ≤ (Fintype.card M:ℚ) + allowance x := by
    unfold rest mass
    linarith only [gap_bound x,hm']
  have h₂ : rightSize P (pack x z) ≤ (Fintype.card M:ℚ) := by
    unfold rightSize
    exact_mod_cast width_le_card _
  have h₃ : 0 ≤ rightSize P (pack x z) := Nat.cast_nonneg _
  rw [mask_id,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (allowance_nn x)]

theorem mask_mean [Nonempty M] (hm : Fintype.card M = 7*Fintype.card T)
    (ht : Fintype.card T = replicas) :
    avg (maskCharge P) ≤ avg (rightSize P) + 1/1024 := by
  rw [avg_pack,avg_pack]
  apply le_trans (avg_mono (fun x => avg_mono (mask_cost P hm x)))
  simp only [avg_add,avg_const]
  exact add_le_add_left (small_allowance ht) _

theorem total_cost [Nonempty M] [Nonempty T] (hm : Fintype.card M = 7*Fintype.card T)
    (ht : Fintype.card T = replicas) :
    (route T M).charge P ≤ scCost P + 1/1024 := by
  have he : scCost P = avg (leftSize P) + avg (rightSize P) := by
    simp only [scCost,width_union,Nat.cast_add,avg_add]
    rfl
  have hr : (route T M).charge P = avg (coreCharge P) + avg (maskCharge P) := by
    rw [Route.charge,← avg_add]
    congr 1
    funext u
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    rfl
  rw [he,hr]
  linarith only [mask_mean P hm ht,core_mean P]


theorem factor_bound (T : Type) [Fintype T] : price T * (1+1/1024) ≤ mass T := by
  unfold price mass
  linarith only [Nat.cast_nonneg (α := ℚ) (Fintype.card T)]

theorem scaled [Nonempty M] [Nonempty T] (hm : Fintype.card M = 7*Fintype.card T)
    (ht : Fintype.card T = replicas) :
    price T * ((route T M).charge P / mass T) ≤ scCost P := by
  rcases P.nontrivial with h|h
  · simp [Route.charge,h,scCost]
    apply le_trans (b := avg (fun _ : Cube (V T M) => (0:ℚ)))
    · simp
    exact avg_mono fun _ => Nat.cast_nonneg _
  · rw [← mul_div_assoc,div_le_iff₀ (route T M).pos]
    have he : (route T M).charge P ≤ (1+1/1024) * scCost P := by
      linarith only [h,total_cost P hm ht]
    have hp : 0 ≤ price T := by unfold price; positivity
    linarith only [mul_le_mul_of_nonneg_left he hp,
      mul_le_mul_of_nonneg_right (factor_bound T) (zero_le_one.trans h)]

noncomputable def witness [Nonempty M] [Nonempty T] (hm : Fintype.card M = 7*Fintype.card T)
    (ht : Fintype.card T = replicas) :
    Opposite (gate T M) (price T) (Cube (V T M) × Moves T M) :=
  (route T M).opposite (by unfold price; positivity) (fun P => scaled P hm ht)

end Hypercube.LocalGap
