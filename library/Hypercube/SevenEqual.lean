import Hypercube.SevenPair
import Hypercube.SevenSize
import Hypercube.Pad

namespace Hypercube.Seven
open Finset Word Function

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {k : ℕ} {a b : (J → Cube K) → W k}

theorem cheap_error (A : VariableCut a) (B : VariableCut b) (π : W k → Bool) (j d : ℕ) :
    gap (ReadWord.function a π) (ReadWord.function b π) ≤ avg (loss A B j d) := by
  let e : Cube (J × K) ≃ (J → Cube K) :=
    ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  rw [← avg_equiv e (loss A B j d)]
  apply avg_mono
  intro x
  change (if π (a (e x)) = π (b (e x)) then (0:ℚ) else 1) ≤ _
  by_cases h : good A B j d (e x)
  · have he : a (e x) = b (e x) := congrArg Prod.fst h.1
    rw [he,if_pos rfl]
    exact loss_nonneg ..
  · rw [loss,if_neg h]; split <;> norm_num

variable {h d : ℕ} {g : (J → W (1+h)) → W 1}
theorem equal_width (B : VariableCut g) (cap : limit B h d)
    (hc : Fintype.card (J × Fin (1+h) ⊕ Unit) = N h)
    (x : Cube (J × Fin (1+h) ⊕ Unit)) :
    ((B.expand last).addBit.keep x).card ≤ D h d := by
  apply le_min
  · rw [← hc]; exact card_le_univ _
  rw [VariableCut.addBit_card]
  apply Nat.succ_le_succ
  let y : J → W (1+h) := fun i => block (x ∘ Sum.inl) i
  change (joined (B.keep y) (fun _ => (univ : Finset (Fin (1+h))))).card ≤ _
  rw [joined_size _ _ (fun _ => card_univ),Fintype.card_fin]
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply le_trans _ (Nat.le_ceil _)
  rw [← scale_id]
  exact mul_le_mul_of_nonneg_right (cap y) (by positivity)

theorem paired (h d : ℕ) :
    ∃ (f g : Cube (Fin (N h)) → Bool),
      Nonempty (Certificate f ((2/11)^h)) ∧ Balanced g ∧
      Nonempty (Partition g (D h d)) ∧ gap f g ≤ budget d := by
  let P := coupled h 1 d
  letI := P.ft
  letI := P.de
  have hc : Fintype.card (P.J × Fin (1+h) ⊕ Unit) = N h := by
    rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,P.card,Fintype.card_fin,
      Nat.add_comm 1 h,Nat.mul_comm]; rfl
  let e := Fintype.equivFinOfCardEq hc
  let F := ReadWord.function P.f last
  let G := ReadWord.function P.g last
  let hC := (ReadWord.certificate P.cert last last_fair).addBit
  have hl : D h d ≤ Fintype.card (P.J × Fin (1+h) ⊕ Unit) := by rw [hc]; exact min_le_left ..
  let C := (P.B.expand last).addBit.pad hl (equal_width P.B P.cap hc)
  refine ⟨rename e (masked F),rename e (masked G),⟨hC.renameBy e⟩,?_,
    ⟨(C.renameBy e).partition⟩,?_⟩
  · apply balanced_of_zero
    rw [← masked_fair (J := Unit) G]
    exact avg_equiv (pullback e) (fun x => sign (masked G x))
  · rw [gap_rename,gap_mask]
    exact (cheap_error P.A P.B last h d).trans P.rare

end Hypercube.Seven
