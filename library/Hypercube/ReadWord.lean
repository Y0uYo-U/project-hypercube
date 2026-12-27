import Hypercube.Flow
import Hypercube.Verify

/-! Read-a-word relaxation. At the first touch of a word we may read the
whole word, remembering the other bits privately. Conditional expectations
implement this relaxation without any change to the tested bit tree. -/
namespace Hypercube
open Function Finset

variable {I J X Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Nonempty X] [Fintype Y]

theorem resample_avg (i : I) (g : (I → X) → ℚ) :
    avg g = avg (fun x => avg (fun z => g (update x i z))) := by
  have hs := sum_exchange i (fun x (_ : X) => g x)
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold avg
  simp only [sum_const,nsmul_eq_mul,card_univ,←mul_sum] at hs
  simp only [div_eq_mul_inv,← sum_mul,hs]
  rw [mul_comm (Fintype.card X : ℚ) _,mul_assoc _ _ (Fintype.card X : ℚ)⁻¹,mul_inv_cancel₀ hc,mul_one]

namespace ReadWord

def touch (r : Face (I × J)) (i : I) := ∃ j : J, (r (i,j)).isSome = true

instance (r : Face (I × J)) (i : I) : Decidable (touch r i) := by
  unfold touch; infer_instance

def mask (r : Face (I × J)) (x : Cube (I × J)) (i : I) : Option (Cube J) :=
  if touch r i then some (block x i) else none

def lift (F : (I → Option (Cube J)) → ℚ) (r : Face (I × J)) :=
  condAvg r (fun x => F (mask r x))

def force (r : Face (I × J)) (i : I) (x : Cube (I × J)) :=
  update (mask r x) i (some (block x i))

omit [Fintype I] in
theorem mask_ask (r : Face (I × J)) (i : I) (j : J) (z : Bool)
    (x : Cube (I × J)) : mask (update r (i,j) (some z)) x = force r i x := by
  funext k
  by_cases he : k = i
  · subst k
    have ht : touch (update r (i,j) (some z)) i := ⟨j, by simp⟩
    simp [mask,force,ht]
  · have ht : touch (update r (i,j) (some z)) k ↔ touch r k := by
      simp [touch,he]
    rw [force,update_of_ne he,mask,mask]
    simp only [ht]

theorem lift_split (F : (I → Option (Cube J)) → ℚ) (r : Face (I × J))
    (i : I) (j : J) (hi : r (i,j) = none) :
    lift F (update r (i,j) (some false)) + lift F (update r (i,j) (some true)) =
      2 * condAvg r (fun x => F (force r i x)) := by
  simp only [lift,mask_ask]
  exact cond_split r (i,j) hi _

omit [Fintype I] [DecidableEq J] in
theorem force_read (r : Face (I × J)) (i : I) (hi : touch r i) (x : Cube (I × J)) :
    force r i x = mask r x := by
  have hm : mask r x i = some (block x i) := by simp [mask,hi]
  rw [force,←hm,update_eq_self]

omit [Fintype I] [DecidableEq J] in
theorem force_fresh (r : Face (I × J)) (i : I) (hi : ¬touch r i)
    (x : I → Cube J) (z : Cube J) :
    force r i (fill r (uncurry (update x i z))) =
      update (mask r (fill r (uncurry x))) i (some z) := by
  have hf (j : J) : r (i,j) = none := by
    cases he : r (i,j)
    · rfl
    · exact (hi ⟨j,by simp [he]⟩).elim
  funext k
  by_cases hk : k = i
  · subst k
    rw [force,update_self,update_self]
    congr 1
    funext j
    simp [block,fill,hf,uncurry]
  · rw [force,update_of_ne hk,update_of_ne hk]
    have he : block (fill r (uncurry (update x i z))) k =
        block (fill r (uncurry x)) k := by
      funext j
      simp [fill,block,uncurry,hk]
    simp only [mask,he]

theorem fresh_avg (F : (I → Option (Cube J)) → ℚ) (r : Face (I × J))
    (i : I) (hi : ¬ touch r i) :
    condAvg r (fun x => F (force r i x)) =
      condAvg r (fun x => avg (fun z => F (update (mask r x) i (some z)))) := by
  let e : (I → Cube J) ≃ Cube (I × J) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  unfold condAvg
  rw [← avg_equiv e,← avg_equiv e (fun x => avg (fun z => F (update (mask r (fill r x)) i (some z))))]
  conv_lhs => rw [resample_avg i]
  simp only [e,Equiv.coe_fn_mk,force_fresh r i hi]

theorem step {F : (I → Option (Cube J)) → ℚ} {a : ℚ} (ha : 0 ≤ a)
    (h : ∀ r i, r i = none → avg (fun z => F (update r i (some z))) ≤ F r+a) :
    Step a (lift F) := by
  rintro r ⟨i,j⟩ hi
  rw [lift_split _ _ _ _ hi]
  by_cases ht : touch r i
  · simp only [force_read r i ht,lift]
    linarith
  rw [fresh_avg F r i ht]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hu : ∀ x, mask r (fill r x) i = none := by intro x; simp [mask,ht]
  have hl := avg_mono fun x => h _ i (hu x)
  rw [avg_add,avg_const] at hl
  exact hl

theorem fair {F : (I → Option (Cube J)) → ℚ}
    (h : ∀ r i, r i = none → avg (fun z => F (update r i (some z))) = F r) :
    Harmonic (lift F) := by
  rintro r ⟨i,j⟩ hi
  rw [lift_split _ _ _ _ hi]
  by_cases ht : touch r i
  · simp only [force_read r i ht,lift]
  rw [fresh_avg F r i ht]
  have hu (x : Cube (I × J)) : mask r x i = none := by simp [mask,ht]
  simp only [h _ i (hu _),lift]

@[simp] theorem lift_blank (F : (I → Option (Cube J)) → ℚ) :
    lift F blank = F (fun _ => none) := by
  have hv (x : Cube (I × J)) : mask blank x = fun _ => none := by
    funext i; simp [mask,touch,blank]
  simp [lift,hv]

theorem lift_full [Nonempty J] (F : (I → Option (Cube J)) → ℚ) (x : Cube (I × J)) :
    lift F (full x) = F (fun i => some (block x i)) := by
  have hv : mask (full x) x = fun i => some (block x i) := by
    funext i; simp [mask,touch,full]
  simp [lift,condAvg,hv]

def reward (π : Y → Bool) : Option Y → ℚ
  | none => 0
  | some y => sign (π y)

omit [Fintype Y] in
theorem reward_bdd (π : Y → Bool) (o : Option Y) : |reward π o| ≤ seen o := by
  cases o <;> simp [reward]

def function (g : (I → Cube J) → Y) (π : Y → Bool) (x : Cube (I × J)) :=
  π (g (fun i => block x i))

def certificate [Nonempty J] {g : (I → Cube J) → Y} {a : ℚ}
    (B : Flow I (Cube J) Y g a) (π : Y → Bool) (hπ : avg (fun y => sign (π y)) = 0) :
    Certificate (function g π) a where
  m := lift (reward π ∘ B.emit)
  p := lift B.p
  rate_nonneg := B.zp
  m_blank := by rw [lift_blank,Function.comp_apply,B.empty]; rfl
  p_blank := by rw [lift_blank,B.initial]
  m_full x := by rw [lift_full, Function.comp_apply,B.full]; rfl
  bound r := by
    apply avg_abs_const
    intro x
    apply (reward_bdd π _).trans
    unfold seen
    split <;> norm_num
  dom r := avg_abs fun _ => (reward_bdd π _).trans (B.dom _)
  fair := by
    apply fair
    intro r i hi
    obtain ⟨q,hq⟩ := B.reveal r i hi
    have hm := hq.2.2 (reward π)
    simpa only [reward,hπ,sub_zero,mul_zero,add_zero] using hm
  step := step B.zp B.step

end ReadWord
end Hypercube
