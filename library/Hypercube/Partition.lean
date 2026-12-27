import Hypercube.Compose
import Hypercube.Six

namespace Hypercube

open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D E : ℕ} {f : Cube I → Bool} {g : Cube J → Bool}

/-- Each input specifies a set. Any completion of that restriction must
specify exactly the same set, as well as the same Boolean answer. -/
structure Cuts (f : Cube I → Bool) (D : ℕ) where
  keep : Cube I → Finset I
  size : ∀ x, (keep x).card = D
  stable : ∀ x y, (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ f x = f y

def Cuts.cell (A : Cuts f D) (x : Cube I) : Face I :=
  fun i => if i ∈ A.keep x then some (x i) else none

omit [Fintype I] in
theorem Cuts.cell_eq (A : Cuts f D) (x y : Cube I) (h : Mem (A.cell x) y) :
    A.cell x = A.cell y ∧ f x = f y := by
  have he (i : I) (hi : i ∈ A.keep x) : x i = y i :=
    (h i (x i) (by simp [cell,hi])).symm
  obtain ⟨hs,hf⟩ := A.stable x y he
  refine ⟨?_,hf⟩
  funext i
  unfold cell
  rw [← hs]
  by_cases hi : i ∈ A.keep x
  · simp [hi,he i hi]
  · simp [hi]

def Cuts.partition (A : Cuts f D) : Partition f D where
  cells := univ.image A.cell
  covers x := by
    refine ⟨A.cell x,mem_image_of_mem _ (mem_univ _),?_⟩
    intro i b hb
    unfold cell at hb
    split at hb
    · exact Option.some.inj hb
    · contradiction
  disjoint := by
    intro r hr s hs x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    exact (A.cell_eq u x hx).1.trans (A.cell_eq v x hy).1.symm
  mono := by
    intro r hr x y hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    exact (A.cell_eq u x hx).2.symm.trans (A.cell_eq u y hy).2
  sameWidth := by
    intro r hr
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    have h : (univ.filter fun i => (A.cell u i).isSome) = A.keep u := by
      ext i
      by_cases hi : i ∈ A.keep u <;> simp [cell,hi]
    rw [width,h,A.size]

def joined (S : Finset I) (T : I → Finset J) : Finset (I × J) :=
  S.biUnion fun i => (T i).image (fun j => (i,j))

omit [Fintype I] [Fintype J] in
@[simp] theorem joined_mem (S : Finset I) (T : I → Finset J) (i : I) (j : J) :
    (i,j) ∈ joined S T ↔ i ∈ S ∧ j ∈ T i := by
  simp [joined]

omit [Fintype I] [Fintype J] in
theorem joined_size (S : Finset I) (T : I → Finset J) (h : ∀ i, (T i).card = E) :
    (joined S T).card = S.card * E := by
  unfold joined
  rw [card_biUnion]
  · have e (i : I) : ((T i).image fun j => (i,j)).card = E := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), h]
    simp [e]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    rintro ⟨k,l⟩ hx hy
    simp only [mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨_,_,rfl,_⟩ := hx
    obtain ⟨_,_,rfl,_⟩ := hy
    exact hij rfl

def Cuts.compose (A : Cuts f D) (B : Cuts g E) : Cuts (comp f g) (D*E) where
  keep x := joined (A.keep fun i => g (block x i)) (fun i => B.keep (block x i))
  size x := by rw [joined_size _ _ (fun i => B.size _),A.size]
  stable := by
    intro x y h
    let u : Cube I := fun i => g (block x i)
    let v : Cube I := fun i => g (block y i)
    have hb (i : I) (hi : i ∈ A.keep u) :
        B.keep (block x i) = B.keep (block y i) ∧ u i = v i := by
      apply B.stable
      intro j hj
      exact h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
    obtain ⟨ha,hf⟩ := A.stable u v (fun i hi => (hb i hi).2)
    refine ⟨?_,hf⟩
    ext ⟨i,j⟩
    change (i,j) ∈ joined (A.keep u) _ ↔ (i,j) ∈ joined (A.keep v) _
    rw [joined_mem, joined_mem, ← ha]
    by_cases hi : i ∈ A.keep u
    · simp only [(hb i hi).1]
    · simp [hi]

def rename (e : I ≃ J) (f : Cube I → Bool) (x : Cube J) := f (x ∘ e)

def Cuts.renameBy (A : Cuts f D) (e : I ≃ J) : Cuts (rename e f) D where
  keep x := (A.keep (x ∘ e)).image e
  size x := by rw [card_image_of_injective _ e.injective, A.size]
  stable x y h := by
    obtain ⟨ha,hf⟩ := A.stable (x ∘ e) (y ∘ e) fun i hi =>
      h (e i) (mem_image_of_mem _ hi)
    exact ⟨congrArg (fun s : Finset I => s.image e) ha,hf⟩

omit [Fintype I] [Fintype J] in
theorem pull_update (e : I ≃ J) (r : Face J) (j : J) (z : Bool) :
    update r j (some z) ∘ e = update (r ∘ e) (e.symm j) (some z) := by
  funext i
  by_cases hi : i = e.symm j
  · subst i
    rw [Function.comp_apply, e.apply_symm_apply, update_self, update_self]
  · have hx : e i ≠ j := mt e.apply_eq_iff_eq_symm_apply.mp hi
    simp [hi,hx]

def Certificate.renameBy {a : ℚ} (c : Certificate f a) (e : I ≃ J) :
    Certificate (rename e f) a where
  m r := c.m (r ∘ e)
  p r := c.p (r ∘ e)
  rate_nonneg := c.rate_nonneg
  m_blank := c.m_blank
  p_blank := c.p_blank
  m_full x := c.m_full (x ∘ e)
  bound r := c.bound _
  dom r := c.dom _
  fair := by
    intro r i hi
    dsimp only
    rw [pull_update,pull_update]
    exact c.fair (r ∘ e) (e.symm i) (by simp [hi])
  step := by
    intro r i hi
    dsimp only
    rw [pull_update,pull_update]
    exact c.step (r ∘ e) (e.symm i) (by simp [hi])

namespace Six

theorem size_check : ∀ a b c d e f : Bool, (keep (six a b c d e f)).card = 3 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem stable_check : ∀ a b c d e f u v w : Bool,
    let x := six a b c d e f
    let y := six u v w d e f
    (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ gate x = gate y := by
  decide +kernel

def cuts : Cuts gate 3 where
  keep := keep
  size x := by
    have h := size_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rwa [eta6] at h
  stable x y h := by
    have h0 := stable_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (y 0) (y 1) (y 2)
    dsimp only at h0
    rw [eta6] at h0
    have hm : ∀ i ∈ keep x, x i = six (y 0) (y 1) (y 2) (x 3) (x 4) (x 5) i := by
      intro i hi
      fin_cases i
      · exact h 0 hi
      · exact h 1 hi
      · exact h 2 hi
      all_goals rfl
    obtain ⟨hk,hg⟩ := h0 hm
    have eqk : keep x = keep y := hk
    refine ⟨eqk, hg.trans ?_⟩
    rw [eqk] at h
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp only [gate, six, keep] at h3 h4 h5 ⊢
    split_ifs at * <;> simp_all

end Six
end Hypercube
