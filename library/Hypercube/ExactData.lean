import Hypercube.Mask

namespace Hypercube
open Function Finset Tree
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Cube I → Bool} {c : ℚ}

/-- Exact-only certificate. Intermediate progress may be negative,
unlike the progress used for the small-bias result. -/
structure ExactData (g : Cube I → Bool) (c : ℚ) where
  p : Face I → ℚ
  zero : p blank = 0
  step : Step 1 p
  done : ∀ r, (∀ x y, g (fill r x) = g (fill r y)) → c ≤ p r
  t : Tree I Bool
  clean : t.once
  exact : t.eval = g
  length : t.expLen = c

theorem mean_known (r : Face I) (hc : ∀ x y, g (fill r x) = g (fill r y)) :
    |mean g r| = 1 := by
  have hf (x : Cube I) := hc x (fun _ => false)
  simp only [mean,condAvg,hf,avg_const,abs_sign]

def Profile.data (P : Profile g c) {k : ℕ} (h : P.Enough k) : ExactData g c where
  p := P.p
  zero := P.zero
  step := P.step
  done r hc := by
    have he := h r
    rw [mean_known r hc,one_mul] at he
    linarith
  t := P.t
  clean := P.clean
  exact := P.exact
  length := P.length

theorem ExactData.isA (P : ExactData g c) : IsA g c := by
  refine ⟨⟨P.t,P.exact,(cost_once _ P.clean).trans P.length⟩,?_⟩
  intro t ht
  let pay : Cube I → Bool → ℚ := fun _ _ => c
  let ok : Cube I → Bool → Prop := fun x b => b = g x
  have leaf : ∀ r b, (∀ x, ok (fill r x) b) → condAvg r (fun x => pay x b) ≤ P.p r := by
    intro r b hb
    simpa only [condAvg,pay,avg_const] using P.done r (fun x y => (hb x).symm.trans (hb y))
  have h := global_gain 1 (by norm_num) pay ok P.p P.step leaf t blank
    (fun x => congrFun ht x)
  rw [condAvg_blank,P.zero] at h
  unfold gain pay at h
  rw [avg_sub,avg_const] at h
  simpa only [one_mul] using (sub_nonpos.mp h)

theorem fixed_mask {r : Face (I ⊕ J)}
    (h : ∀ x y, masked g (fill r x) = masked g (fill r y)) :
    (fixed (r ∘ Sum.inr) : Finset J) = univ ∧
    (∀ x y, g (fill (r ∘ Sum.inl) x) = g (fill (r ∘ Sum.inl) y)) := by
  constructor
  · apply Subset.antisymm (subset_univ _)
    by_contra hn
    have he := mean_known r h
    rw [mask_mean_zero g r hn,abs_zero] at he
    norm_num at he
  · intro x y
    have he := h (Sum.elim x (fun _ => false)) (Sum.elim y (fun _ => false))
    change xor (g (fill (r ∘ Sum.inl) x)) (xorAll (fill (r ∘ Sum.inr) (fun _ => false))) =
      xor (g (fill (r ∘ Sum.inl) y)) (xorAll (fill (r ∘ Sum.inr) (fun _ => false))) at he
    cases hz : xorAll (fill (r ∘ Sum.inr) (fun _ => false)) <;> simpa [hz] using he

noncomputable def ExactData.mask (P : ExactData g c) (J : Type) [Fintype J] [DecidableEq J] :
    ExactData (masked g : Cube (I ⊕ J) → Bool) (c + Fintype.card J) where
  p r := P.p (r ∘ Sum.inl) + ((fixed (r ∘ Sum.inr)).card : ℚ)
  zero := by
    change P.p blank + ((fixed (blank : Face J)).card : ℚ) = 0
    simp [P.zero]
  step := by
    rintro r (i|j) h
    · simp only [left_left,left_right]
      linarith [P.step (r ∘ Sum.inl) i h]
    · simp only [right_left,right_right,fixed_card (r ∘ Sum.inr) j h,Nat.cast_add,
        Nat.cast_one]
      exact le_of_eq (by ring)
  done r hc := by
    obtain ⟨hh,he⟩ := fixed_mask hc
    rw [hh,card_univ]
    exact add_le_add (P.done _ he) (le_refl _)
  t := P.t.maskTree J
  clean := mask_once _ _ P.clean
  exact := by
    funext x
    rw [Tree.mask_eval,P.exact]
  length := by rw [mask_len,P.length]

end Hypercube
