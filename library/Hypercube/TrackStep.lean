import Hypercube.Tracking
namespace Hypercube.Renew
open Finset Function Word Seven
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    {k : ℕ} {f : (J → X) → W (k+1)} (P : VariableCut f) {L : ℚ}

theorem small_step (hu : UniformWord P) (h : tiny P L) (hL : 1 ≤ L) :
    tiny (regular P) (s*L) := by
  intro t ht hm
  have he : t*L = t*(s*L)/s := by unfold s; ring
  have hz := h t ht (by unfold s at hm; linarith [mul_nonneg ht (zero_le_one.trans hL)])
  rw [pgf_compose _ hu,gate_pgf]
  apply (branch_mono _ hz).trans
  · rw [he]
    exact scale_bound _ (mul_nonneg ht (mul_nonneg (by norm_num [s]) (zero_le_one.trans hL))) hm
  rw [← avg_const (X := J → X) (0:ℚ),pgf]
  exact avg_mono fun x => by positivity

variable (Q : Blank J X) (z : X)

def patch (_P : VariableCut f) (Q : Blank J X) (z : X) (T : ℚ) :=
  (Seven.trim k T).compose (tagged (readOn (f := f) Q z))

omit [Fintype X] [Nonempty X] [Fintype J] in
theorem width_step (d : ℕ) (hL : 1 ≤ L)
    (h : ∀ x, ((Q.keep x).card:ℚ) ≤ 16*cap L (d+1)) (x : I × J → X) :
    (((patch P Q z (cap L (d+1))).keep x).card:ℚ) ≤ 16*cap (s*L) d := by
  let y : Tagged k := fun i => tag (readOn (f := f) Q z) (block x i)
  change ((joined (select (cap L (d+1)) y) (fun i => Q.keep (block x i))).card:ℚ) ≤ _
  rw [VariableCut.joined_total]
  apply le_trans _ (Renew.cap_step hL d)
  exact clip_total (by linarith [cap_one hL (d+1)]) y (fun i => h (block x i))

omit [Fintype X] [Nonempty X] [Fintype J] in
theorem patch_exact (d : ℕ) (x : I × J → X)
    (h : ∀ i, smallCell P Q L (d+1) (block x i)) :
    (regular P).keep x = (patch P Q z (cap L (d+1))).keep x := by
  let y : Tagged k := fun i => tag (readOn (f := f) Q z) (block x i)
  have hf : (fun i => f (block x i)) = fun i => (y i).1 :=
    funext fun i => agree P Q (block x i) z (h i).1
  have hk : (fun i => P.keep (block x i)) = fun i => Q.keep (block x i) :=
    funext fun i => (h i).1
  have hs : safe (cap L (d+1)) y := by
    intro i _
    change decide (cap L (d+1) < (↑(Q.keep (block x i)).card:ℚ)) = false
    rw [← (h i).1]
    simpa using (h i).2
  change joined ((Seven.cuts k).keep fun i => f (block x i))
      (fun i => P.keep (block x i)) =
    joined (select (cap L (d+1)) y) (fun i => Q.keep (block x i))
  rw [select,if_pos hs,hf,hk]
  rfl

omit [Fintype X] [Nonempty X] [Fintype J] in
theorem patch_loss (L : ℚ) (d : ℕ) (x : I × J → X) :
    miss (regular P) (erase (patch P Q z (cap L (d+1)))) (s*L) d x ≤
      bad (regular P) (s*L) d x + ∑ i, miss P Q L (d+1) (block x i) := by
  have hn : 0 ≤ ∑ i, miss P Q L (d+1) (block x i) :=
    sum_nonneg fun _ _ => miss_nn ..
  have ho : 0 ≤ bad (regular P) (s*L) d x := by unfold bad; split <;> norm_num
  by_cases h : ∀ i, smallCell P Q L (d+1) (block x i)
  · unfold bad
    split
    · rw [miss]; split <;> linarith
    · rename_i hl
      rw [miss,if_pos (show smallCell (regular P) (erase (patch P Q z (cap L (d+1)))) (s*L) d x from
        ⟨patch_exact P Q z d x h,not_lt.mp hl⟩)]
      exact le_add_of_nonneg_right hn
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : miss P Q L (d+1) (block x i) = 1 := if_neg hi
  have hl := single_le_sum (f := fun l => miss P Q L (d+1) (block x l))
    (fun _ _ => miss_nn ..) (mem_univ i)
  simp only [he] at hl
  rw [miss]; split <;> linarith

theorem regular_step (d : ℕ) (hL : 1 ≤ L) (hu : UniformWord P)
    (h : Ready P L (d+1) (tax (d+1))) :
    Ready (regular P) (s*L) d (3/4*tax d) := by
  obtain ⟨hs,Q,hw,hm⟩ := h
  have hp := Renew.small_step P hu hs hL
  obtain ⟨z⟩ := ‹Nonempty X›
  refine ⟨hp,erase (patch P Q z (cap L (d+1))),width_step P Q z d hL hw,?_⟩
  apply le_trans (avg_mono (patch_loss P Q z L d))
  rw [avg_add,VariableCut.sum_avg (fun i x => miss P Q L (d+1) (block x i))]
  simp only [avg_one_block,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have h1 : 1 ≤ s*L := one_le_mul_of_one_le_of_one_le (by norm_num [s]) hL
  linarith only [Renew.tail _ h1 hp d,hm]

end Hypercube.Renew
