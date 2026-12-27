import Hypercube.SevenTrim
import Hypercube.SevenTail

namespace Hypercube.Seven
open Word Finset Function

variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    {f g : (J → X) → Y}

def tag (A : VariableCut f) (x : J → X) := (f x,(A.keep x).card)

def tagged (A : VariableCut f) : VariableCut (tag A) where
  keep := A.keep
  stable x y h := by
    obtain ⟨hs,hf⟩ := A.stable x y h
    exact ⟨hs,by simp [tag,hs,hf]⟩

def limit (B : VariableCut g) (j d : ℕ) :=
  ∀ x, ((B.keep x).card : ℚ) ≤ 16*threshold j d

def good (A : VariableCut f) (B : VariableCut g) (j d : ℕ) (x : J → X) :=
  tag A x = tag B x ∧ ((A.keep x).card : ℚ) ≤ threshold j d

variable [DecidableEq Y]
instance (A : VariableCut f) (B : VariableCut g) (j d : ℕ) (x : J → X) :
    Decidable (good A B j d x) := by unfold good; infer_instance

def loss (A : VariableCut f) (B : VariableCut g) (j d : ℕ) (x : J → X) : ℚ :=
  if good A B j d x then 0 else 1

omit [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X] in
theorem loss_nonneg (A : VariableCut f) (B : VariableCut g) (j d : ℕ) (x : J → X) :
    0 ≤ loss A B j d x := by unfold loss; split <;> norm_num

variable {k : ℕ} {a b : (J → X) → W (k+1)}

abbrev regular (A : VariableCut a) := (cuts k).compose A
abbrev limited (B : VariableCut b) (j d : ℕ) :=
  (trim k (threshold j (d+1))).compose (tagged B)

omit [Fintype J] [Fintype X] [Nonempty X] in
theorem cap_step {B : VariableCut b} {j d : ℕ} (h : limit B j (d+1)) :
    limit (limited B j d) (j+1) d := by
  intro x
  let z : Tagged k := fun i => tag B (block x i)
  change ((joined (select (threshold j (d+1)) z)
      (fun i => B.keep (block x i))).card : ℚ) ≤ _
  rw [VariableCut.joined_total]
  apply le_trans _ (threshold_step j d)
  exact clip_total (by linarith [threshold_one j (d+1)]) z (fun i => h (block x i))

omit [Fintype J] [Fintype X] [Nonempty X] in
theorem no_change (A : VariableCut a) (B : VariableCut b) (j d : ℕ) (x : I × J → X)
    (h : ∀ i, good A B j (d+1) (block x i)) :
    tag (regular A) x = tag (limited B j d) x := by
  let z : Tagged k := fun i => tag B (block x i)
  have hz : (fun i => tag A (block x i)) = z := funext fun i => (h i).1
  have he : (fun i => a (block x i)) = (fun i => (z i).1) :=
    congrArg (fun f : Tagged k => fun i => (f i).1) hz
  have hs : safe (threshold j (d+1)) z := by
    intro i _
    rw [heavy,← hz]
    simpa [tag] using (h i).2
  have hc : (fun i => (A.keep (block x i)).card) = (fun i => (B.keep (block x i)).card) := by
    funext i
    exact congrArg Prod.snd ((h i).1)
  unfold tag
  refine Prod.ext ?_ ?_
  · change gate k (fun i => a (block x i)) = output (threshold j (d+1)) z
    rw [output,if_pos hs,he]
  · change (joined ((cuts k).keep fun i => a (block x i))
      (fun i => A.keep (block x i))).card =
      (joined (select (threshold j (d+1)) z) (fun i => B.keep (block x i))).card
    rw [select,if_pos hs,he]
    apply Nat.cast_injective (R := ℚ)
    rw [VariableCut.joined_total,VariableCut.joined_total]
    exact sum_congr rfl (fun i _ => congrArg Nat.cast (congrFun hc i))

omit [Fintype J] [Fintype X] [Nonempty X] in
theorem loss_step (A : VariableCut a) (B : VariableCut b) (j d : ℕ) (x : I × J → X) :
    loss (regular A) (limited B j d) (j+1) d x ≤
      overflow (regular A) (j+1) d x + ∑ i, loss A B j (d+1) (block x i) := by
  have hn : 0 ≤ ∑ i, loss A B j (d+1) (block x i) :=
    sum_nonneg fun _ _ => loss_nonneg ..
  have ho : 0 ≤ overflow (regular A) (j+1) d x := by unfold overflow; split <;> norm_num
  by_cases h : ∀ i, good A B j (d+1) (block x i)
  · unfold overflow
    split
    · rw [loss]
      split <;> linarith
    · rename_i hl
      rw [loss,if_pos (show good (regular A) (limited B j d) (j+1) d x from
        ⟨no_change A B j d x h,not_lt.mp hl⟩)]
      exact le_add_of_nonneg_right hn
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have he : loss A B j (d+1) (block x i) = 1 := if_neg hi
    have hl := single_le_sum (f := fun l => loss A B j (d+1) (block x l))
      (fun _ _ => loss_nonneg ..) (mem_univ i)
    simp only [he] at hl
    rw [loss]; split <;> linarith

theorem avg_one_block (F : (J → X) → ℚ) (i : I) :
    avg (fun x : I × J → X => F (block x i)) = avg F := by
  let e : (I → J → X) ≃ (I × J → X) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [← avg_equiv e]
  change avg (fun x : I → J → X => F (x i)) = avg F
  rw [resample_avg i]
  simp only [update_self,avg_const]

theorem spill_step (A : VariableCut a) (B : VariableCut b) (j d : ℕ)
    (h : avg (loss A B j (d+1)) ≤ budget (d+1))
    (hp : Small (regular A) (j+1)) :
    avg (loss (regular A) (limited B j d) (j+1) d) ≤ budget d := by
  apply le_trans (avg_mono (loss_step A B j d))
  rw [avg_add,VariableCut.sum_avg (fun i x => loss A B j (d+1) (block x i))]
  simp only [avg_one_block,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [tail hp d,h]

end Hypercube.Seven
