import Hypercube.LocalPowers
import Mathlib.Data.Real.Basic

/-! The local-set definition with real probabilities. On a finite cube,
independence is stated by factorization against all two test functions.
The first test can see both the bits in S and the event that S was selected.
The second test can see all other bits. -/
namespace Hypercube
open Function Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

def uniformMean (F : Cube I → ℝ) : ℝ := (∑ x, F x) / Fintype.card (Cube I)

def joinAt (S : Finset I) (x y : Cube I) : Cube I :=
  fun i => if i ∈ S then x i else y i

def switchAt (S : Finset I) : Cube I × Cube I ≃ Cube I × Cube I :=
  let φ : Cube I × Cube I → Cube I × Cube I :=
    fun p => (joinAt S p.1 p.2, joinAt S p.2 p.1)
  have h : Involutive φ := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [φ,joinAt,hi]
  ⟨φ,φ,h,h⟩

theorem uniform_split (S : Finset I) (A B : Cube I → ℝ)
    (ha : ∀ x y, (∀ i ∈ S, x i = y i) → A x = A y)
    (hb : ∀ x y, (∀ i ∉ S, x i = y i) → B x = B y) :
    uniformMean (fun x => A x * B x) = uniformMean A * uniformMean B := by
  have hs := (switchAt S).sum_comp (fun p => A p.1 * B p.2)
  have hi (p : Cube I × Cube I) : A ((switchAt S) p).1 * B ((switchAt S) p).2 =
      A p.1 * B p.1 := by
    refine congrArg₂ (· * ·) (ha _ _ ?_) (hb _ _ ?_)
    · intro i h; simp [switchAt,joinAt,h]
    · intro i h; simp [switchAt,joinAt,h]
  simp only [hi,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,← mul_sum] at hs
  have hp : (0:ℝ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  unfold uniformMean
  rw [div_mul_div_comm,← hs]
  field_simp

def selectMean (p : Cube I → Finset I → ℝ) (S : Finset I)
    (A : Cube I → Bool → ℝ) (x : Cube I) : ℝ :=
  p x S * A x true + (1-p x S) * A x false

def LocalIndep (p : Cube I → Finset I → ℝ) : Prop :=
  ∀ (S : Finset I) (A : Cube I → Bool → ℝ) (B : Cube I → ℝ),
    (∀ x y, (∀ i ∈ S, x i = y i) → A x = A y) →
    (∀ x y, (∀ i ∉ S, x i = y i) → B x = B y) →
    uniformMean (fun x => selectMean p S A x * B x) =
      uniformMean (selectMean p S A) * uniformMean B

theorem local_indep {p : Cube I → Finset I → ℝ}
    (hp : ∀ x y S, (∀ i ∈ S, x i = y i) → p x S = p y S) : LocalIndep p := by
  intro S A B ha hb
  refine uniform_split S _ _ ?_ hb
  intro x y hxy
  simp only [selectMean,hp x y S hxy,ha x y hxy]

structure LocalSet (f : Cube I → Bool) where
  p : Cube I → Finset I → ℝ
  nn : ∀ x S, 0 ≤ p x S
  total : ∀ x, ∑ S, p x S = 1
  indep : LocalIndep p
  witness : ∀ x y S, (∀ i ∈ S, x i = y i) → p x S ≠ 0 → f x = f y

def LocalSet.size (L : LocalSet f) : ℝ :=
  uniformMean (fun x => ∑ S, L.p x S * S.card)

def Local.toSet (L : Local f) : LocalSet f where
  p x S := (L.dist x).p S
  nn x S := by exact_mod_cast (L.dist x).nn S
  total x := by exact_mod_cast (L.dist x).one
  indep := local_indep fun x y S h => by rw [L.locality x y S h]
  witness x y S h hn := L.witness x y S h (by exact_mod_cast hn)

theorem Local.size_set (L : Local f) : L.toSet.size = (L.size : ℝ) := by
  simp only [LocalSet.size,Local.toSet,uniformMean,Local.size,avg,Local.load,Law.E]
  push_cast
  rfl

def ell (f : Cube I → Bool) : ℝ := sInf (Set.range (LocalSet.size (f := f)))

theorem LocalSet.size_nn (L : LocalSet f) : 0 ≤ L.size := by
  unfold size uniformMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun x _ => sum_nonneg fun S _ => mul_nonneg (L.nn _ _) (Nat.cast_nonneg _)

theorem Local.upper (L : Local f) : ell f ≤ L.size := by
  rw [← L.size_set]
  unfold ell
  refine csInf_le ?_ (show L.toSet.size ∈ Set.range (LocalSet.size (f := f)) from ⟨L.toSet,rfl⟩)
  exact ⟨0,by rintro _ ⟨P,rfl⟩; exact P.size_nn⟩

theorem Balanced.varies (hb : Balanced f) (x : Cube I) : ∃ y, f x ≠ f y := by
  by_contra! he
  have hc : 0 < Fintype.card (Cube I) := Fintype.card_pos
  unfold Balanced at hb
  have hn (y : Cube I) : f y = f x := (he y).symm
  cases hx : f x with
  | false =>
    have hu (y : Cube I) : f y = false := (hn y).trans hx
    rw [show (univ.filter fun x => f x = true) = ∅ by ext; simp [hu],card_empty] at hb
    omega
  | true =>
    have hu (y : Cube I) : f y = true := (hn y).trans hx
    rw [show (univ.filter fun x => f x = true) = univ by ext; simp [hu],card_univ] at hb
    omega

theorem Balanced.ell_lower (hb : Balanced f) : 1 ≤ ell f := by
  unfold ell
  refine le_csInf ⟨_,(Local.all f).toSet,rfl⟩ ?_
  rintro _ ⟨L,rfl⟩
  unfold LocalSet.size uniformMean
  have hp : (0:ℝ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hp).mpr
  rw [one_mul,show (Fintype.card (Cube I):ℝ) = ∑ _ : Cube I, (1:ℝ) by simp]
  apply sum_le_sum
  intro x _
  rw [← L.total x]
  apply sum_le_sum
  intro S _
  rcases eq_or_ne S ∅ with h|h
  · obtain ⟨y,hy⟩ := hb.varies x
    have he : L.p x S = 0 := by
      by_contra hn
      exact hy (L.witness x y S (by simp [h]) hn)
    simp [he]
  · exact le_mul_of_one_le_right (L.nn x S)
      (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h))

def Cover.points (f : Cube I → Bool) : Cover f where
  atInput := full
  contains x i b h := Option.some.inj h
  constant x y h := by
    have hxy : y = x := funext fun i => h i (x i) rfl
    rw [hxy]; exact ⟨rfl,rfl⟩

def sc (f : Cube I → Bool) : ℝ := sInf (Set.range (fun P : Cover f => (scCost P : ℝ)))

theorem SCLower.lower {v : ℚ} (h : SCLower f v) : (v:ℝ) ≤ sc f := by
  unfold sc
  refine le_csInf ⟨_,Cover.points f,rfl⟩ ?_
  rintro _ ⟨P,rfl⟩
  change (v:ℝ) ≤ (scCost P : ℝ)
  exact_mod_cast h P

theorem sc_upper (P : Cover f) : sc f ≤ (scCost P:ℝ) := by
  unfold sc
  refine csInf_le ?_ (show (scCost P:ℝ) ∈ Set.range (fun Q : Cover f => (scCost Q : ℝ))
    from ⟨P,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨Q,rfl⟩
  have hp : 0 ≤ scCost Q := by
    unfold scCost avg
    exact div_nonneg (sum_nonneg fun x _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change (0:ℝ) ≤ (scCost Q : ℝ)
  exact_mod_cast hp

theorem LocalGap.ratio_at (h : ℕ) :
    ∃ f : Cube (Fin (765952^h)) → Bool, Balanced f ∧ 1 ≤ ell f ∧
      ell f ≤ 678912^h ∧ (3411968/5:ℝ)^h ≤ sc f ∧
      (196/195:ℝ)^h ≤ sc f / ell f := by
  obtain ⟨f,hb,hs,P,hp⟩ := family h
  have he : ell f ≤ 678912^h := by
    apply P.upper.trans
    rw [hp]
    push_cast
    exact le_rfl
  have hl : (3411968/5:ℝ)^h ≤ sc f := by
    have hv := hs.lower
    push_cast at hv
    exact hv
  refine ⟨f,hb,hb.ell_lower,he,hl,?_⟩
  apply (le_div_iff₀ (zero_lt_one.trans_le hb.ell_lower)).mpr
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (196/195)^h)).trans
  rw [← mul_pow]
  norm_num
  exact hl

theorem LocalGap.ratio (K : ℝ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool), Balanced f ∧ 1 ≤ ell f ∧ K < sc f / ell f := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt K (show (1:ℝ) < 196/195 by norm_num)
  obtain ⟨f,hb,hp,_,_,hl⟩ := ratio_at h
  exact ⟨_,f,hb,hp,hh.trans_le hl⟩

end
end Hypercube
