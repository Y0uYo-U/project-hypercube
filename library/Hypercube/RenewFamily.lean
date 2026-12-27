import Hypercube.NewStack
import Hypercube.BlockLimit
import Hypercube.SevenHard

namespace Hypercube.Renew
open Function Finset Word

def leafCount (l t : ℕ) := 7^t*groups 7 l
def large (l t : ℕ) := s^t*scale l
def input (l t : ℕ) := leafCount l t*9+1
def width (l t d : ℕ) := min (input l t) (⌈16*cap (large l t) d * 9⌉₊+1)

noncomputable def chain (l : ℕ) :
    Stack (W (len (l+1))) (groups 7 l) (tri l) (scale l) := by
  induction l with
  | zero => exact seed
  | succ l ih => exact boost (b := l+1) (by omega) ih

noncomputable def finalWord (l t : ℕ) (ht : t ≤ l) :
    Stack (W ((len (l+1)-t-1)+1)) (leafCount l t) (t+tri l) (large l t) := by
  apply finish
  rw [show len (l+1) - t - 1 + 1 + t = len (l+1) by unfold len; omega]
  exact chain l

def firstBit {k : ℕ} (x : W (k+1)) := x 0

theorem fair (k : ℕ) : avg (fun x : W (k+1) => sign (firstBit x)) = 0 := by
  rw [mean_head k]
  simp [firstBit,unpack,sign]

variable {I : Type} [Fintype I] [DecidableEq I]
    {k : ℕ} {f : (I → Raw) → W (k+1)} (A : VariableCut f) (Q : Blank I Raw)

theorem price_loss (L : ℚ) (d : ℕ) (z : Raw) :
    gap (ReadWord.function f firstBit)
      (ReadWord.function (fun x => f (canonical Q x z)) firstBit) ≤
      avg (miss A Q L d) := by
  let e : Cube (I × Fin 9) ≃ (I → Raw) := ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  rw [←avg_equiv e (miss A Q L d)]
  apply avg_mono
  intro x
  change (if firstBit (f (e x)) = firstBit (f (canonical Q (e x) z)) then (0:ℚ) else 1) ≤ _
  by_cases h : smallCell A Q L d (e x)
  · rw [if_pos (congrArg firstBit (agree A Q (e x) z h.1))]
    exact miss_nn ..
  rw [miss,if_neg h]; split <;> norm_num

theorem price_width {l t d : ℕ} (B : VariableCut f)
    (hw : ∀ x, ((B.keep x).card:ℚ) ≤ 16*cap (large l t) d)
    (hc : Fintype.card (I × Fin 9 ⊕ Unit) = input l t)
    (x : Cube (I × Fin 9 ⊕ Unit)) :
    ((B.expand firstBit).addBit.keep x).card ≤ width l t d := by
  apply le_min
  · rw [← hc]; exact card_le_univ _
  rw [VariableCut.addBit_card]
  apply Nat.succ_le_succ
  let y : I → Raw := fun i => block (x ∘ Sum.inl) i
  change (joined (B.keep y) (fun _ => (univ : Finset (Fin 9)))).card ≤ _
  rw [joined_size _ _ (fun _ => card_univ),Fintype.card_fin]
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (hw y) (by norm_num : (0:ℚ) ≤ 9)).trans (Nat.le_ceil _)

theorem equal (l t d : ℕ) (ht : t ≤ l) :
    ∃ (f g : Cube (Fin (input l t)) → Bool),
      Nonempty (Certificate f ((2/11)^(t+tri l))) ∧ Balanced g ∧
      Nonempty (Partition g (width l t d)) ∧ gap f g ≤ tax d := by
  let P := finalWord l t ht
  letI := P.ft
  letI := P.de
  have hc : Fintype.card (P.I × Fin 9 ⊕ Unit) = input l t := by
    rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,P.card,Fintype.card_fin]; rfl
  obtain ⟨Q,hw,hm⟩ := (P.ready d).2
  let z : Raw := fun _ => false
  let B := readOn (f := P.fn) Q z
  let e := Fintype.equivFinOfCardEq hc
  let F := ReadWord.function P.fn firstBit
  let G := ReadWord.function (fun x => P.fn (canonical Q x z)) firstBit
  let hC := (P.cert.certificate firstBit (fair _)).addBit
  have hl : width l t d ≤ Fintype.card (P.I × Fin 9 ⊕ Unit) := by rw [hc]; exact min_le_left ..
  let C := (B.expand firstBit).addBit.pad hl (price_width B hw hc)
  refine ⟨rename e (masked F),rename e (masked G),⟨hC.renameBy e⟩,?_,
    ⟨(C.renameBy e).partition⟩,?_⟩
  · apply balanced_of_zero
    rw [← masked_fair (J := Unit) G]
    exact avg_equiv (pullback e) (fun x => sign (masked G x))
  · rw [gap_rename,gap_mask]
    exact (price_loss P.cut Q (large l t) d z).trans hm

theorem hard (l t d : ℕ) (ht : t ≤ l) :
    ∃ g : Cube (Fin (input l t)) → Bool, Balanced g ∧
      Nonempty (Partition g (width l t d)) ∧
      coinBound g ((11/2)^(t+tri l)) (1-2*tax d) ∧
      ∀ a : Tree (Fin (input l t)) Bool,
        (11/2:ℚ)^(t+tri l)*(1-2*tax d-2*err g a) ≤ cost a := by
  obtain ⟨f,g,⟨C⟩,hb,hP,hg⟩ := equal l t d ht
  have h (a : Tree (Fin (input l t)) Bool) :
      (11/2:ℚ)^(t+tri l)*(1-2*tax d-2*err g a) ≤ cost a := by
    apply Seven.cost_lower
    linarith only [C.deterministic a,hg,err_triangle f g a]
  exact ⟨g,hb,hP,integrate_affine h,h⟩

end Hypercube.Renew
