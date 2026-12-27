import Hypercube.SevenWords
import Hypercube.Schedule

namespace Hypercube
open Function Finset Tree
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f g : Cube I → Bool} {a : ℚ}

noncomputable def VariableCut.pad {D : ℕ} (B : VariableCut g)
    (hd : D ≤ Fintype.card I) (h : ∀ x, (B.keep x).card ≤ D) : Cuts g D where
  keep x := (exists_superset_card_eq (h x) hd).choose
  size x := (exists_superset_card_eq (h x) hd).choose_spec.2
  stable x y H := by
    have he := B.stable x y (fun i hi => H i ((exists_superset_card_eq (h x) hd).choose_spec.1 hi))
    refine ⟨?_,he.2⟩
    exact congrArg (fun s : {s : Finset I // s.card ≤ D} =>
      (exists_superset_card_eq s.2 hd).choose) (show (⟨B.keep x,h x⟩ : {s : Finset I // s.card ≤ D}) =
        ⟨B.keep y,h y⟩ from Subtype.ext he.1)

noncomputable def VariableCut.addBit (B : VariableCut g) :
    VariableCut (masked g : Cube (I ⊕ Unit) → Bool) where
  keep x := insert (Sum.inr ()) ((B.keep (x ∘ Sum.inl)).image Sum.inl)
  stable x y h := by
    obtain ⟨hs,hg⟩ := B.stable (x ∘ Sum.inl) (y ∘ Sum.inl)
      (fun i hi => h _ (mem_insert_of_mem (mem_image_of_mem _ hi)))
    have he : x ∘ Sum.inr = y ∘ Sum.inr := funext fun () => h _ (mem_insert_self ..)
    exact ⟨by rw [hs],by rw [masked,masked,hg,he]⟩

omit [Fintype I] in
theorem VariableCut.addBit_card (B : VariableCut g) (x : Cube (I ⊕ Unit)) :
    (B.addBit.keep x).card = (B.keep (x ∘ Sum.inl)).card + 1 := by
  simp only [addBit]
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective]

noncomputable def Certificate.addBit (B : Certificate f a) :
    Certificate (masked f : Cube (I ⊕ Unit) → Bool) a where
  m := Hypercube.mean (masked f)
  p r := B.p (r ∘ Sum.inl)
  rate_nonneg := B.rate_nonneg
  m_blank := masked_fair f
  p_blank := B.p_blank
  m_full x := by simp [Hypercube.mean,condAvg]
  bound r := mean_bound _ _
  dom r := by
    rw [masked_mean]
    have he : Hypercube.mean f (r ∘ Sum.inl) = B.m (r ∘ Sum.inl) := B.mean _
    rw [he]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mean_bound _ _)).trans (B.dom _)
  fair r i hi := cond_split r i hi _
  step := by
    rintro r (i|j) hi
    · simp only [left_left]
      exact B.step (r ∘ Sum.inl) i hi
    · simp only [right_left]
      linarith [B.rate_nonneg]

theorem balanced_of_zero (h : avg (fun x => sign (f x)) = 0) : Balanced f := by
  have hs (x : Cube I) : sign (f x) = 2 * (if f x then 1 else 0) - 1 := by
    cases e : f x <;> norm_num [sign]
  have pos : (0 : ℚ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  simp only [avg, hs, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, card_univ, mul_one] at h
  have he := sub_eq_zero.mp ((div_eq_iff pos.ne').mp h |>.trans (zero_mul _))
  unfold Balanced
  exact_mod_cast he

def gap (f g : Cube I → Bool) := avg (fun x => if f x = g x then (0:ℚ) else 1)

theorem gap_mask (f g : Cube I → Bool) :
    gap (masked f : Cube (I ⊕ Unit) → Bool) (masked g) = gap f g := by
  rw [gap,Abstain.avg_union]
  have he (x : Cube I) (y : Cube Unit) : masked f (Sum.elim x y) = masked g (Sum.elim x y)
      ↔ f x = g x := by
    change xor (f x) (xorAll y) = xor (g x) (xorAll y) ↔ _
    cases f x <;> cases g x <;> cases xorAll y <;> decide
  simp only [he,avg_const,gap]

def pullback (e : I ≃ J) : Cube J ≃ Cube I := ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
    fun x => by funext i; simp,fun y => by funext i; simp⟩

theorem gap_rename (e : I ≃ J) : gap (rename e f) (rename e g) = gap f g :=
  avg_equiv (pullback e) (fun x => if f x = g x then (0:ℚ) else 1)

theorem err_triangle (f g : Cube I → Bool) (t : Tree I Bool) :
    err f t ≤ err g t + gap f g := by
  rw [err,err,gap,← avg_add]
  apply avg_mono
  intro x
  cases f x <;> cases g x <;> cases t.eval x <;> norm_num

end Hypercube
