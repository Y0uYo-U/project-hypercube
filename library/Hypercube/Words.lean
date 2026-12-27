import Hypercube.WordGate

namespace Hypercube.Word
open Finset Function

variable {X : Type} [Fintype X] [Nonempty X]

def root (x : Unit → X) : X := x ()

def rootFlow : Flow Unit X X root 1 where
  emit r := r ()
  p r := seen (r ())
  zp := by norm_num
  empty := rfl
  full _ := rfl
  initial := rfl
  dom _ := le_refl _
  step := by
    rintro r ⟨⟩ h
    simp [h]
  reveal := by
    rintro r ⟨⟩ h
    refine ⟨1,by norm_num,fun e => (e h).elim,?_⟩
    intro F
    simp only [h,update_self]
    ring

def rootCut : WordCut (@root X) 1 where
  keep _ := univ
  size _ := by simp
  stable _ _ h := ⟨rfl,h () (mem_univ _)⟩

/-- The coordinate type is a nested product, renamed only after the
entire tree is assembled. -/
structure Layer (X Y : Type) [Fintype X] [Fintype Y] (n d : ℕ) (a : ℚ) where
  I : Type
  ft : Fintype I
  de : DecidableEq I
  card : @Fintype.card I ft = n
  fn : (I → X) → Y
  cut : WordCut fn d
  cert : @Flow I X Y de _ _ fn a

def build (h k : ℕ) : Layer (W (k+h)) (W k) (4^h) (3^h) ((2/7)^h) := by
  induction h generalizing k with
  | zero =>
    simp only [pow_zero]
    exact ⟨Unit,inferInstance,inferInstance,by simp,root,rootCut,rootFlow⟩
  | succ h ih =>
    let A := ih (k+1)
    letI := A.ft
    letI := A.de
    rw [show k+(h+1) = k+1+h by omega,pow_succ' 3,pow_succ' (2/7 : ℚ)]
    refine ⟨Matching.I4 × A.I,inferInstance,inferInstance,?_,compW (gate k) A.fn,
      (cuts k).compose A.cut,(flow k).compose A.cert⟩
    rw [Fintype.card_prod,A.card,pow_succ']
    rfl

def last (x : W 1) := x 0

theorem last_fair : avg (fun x => sign (last x)) = 0 := by
  rw [mean_head 0]
  simp [last,unpack,sign]

theorem family (h : ℕ) :
    ∃ f : Cube (Fin ((h+1)*4^h)) → Bool,
      Nonempty (Cuts f ((h+1)*3^h)) ∧ Nonempty (Certificate f ((2/7)^h)) := by
  let A := build h 1
  letI := A.ft
  letI := A.de
  let e : A.I × Fin (1+h) ≃ Fin ((h+1)*4^h) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod,A.card,Fintype.card_fin,Nat.add_comm 1 h,mul_comm])
  refine ⟨_,?_,⟨(ReadWord.certificate A.cert last last_fair).renameBy e⟩⟩
  have hc : (h+1)*3^h = 3^h * Fintype.card (Fin (1+h)) := by
    rw [Fintype.card_fin,Nat.add_comm 1 h,mul_comm]
  rw [hc]
  exact ⟨(A.cut.expand last).renameBy e⟩

theorem clear (h : ℕ) (x y : ℚ) (hy : y ≤ (2/7 : ℚ)^h * x) :
    (7/2 : ℚ)^h * y ≤ x := by
  have z := mul_le_mul_of_nonneg_left hy (show 0 ≤ (7/2 : ℚ)^h by positivity)
  rw [← mul_assoc, ← mul_pow] at z
  norm_num at z
  exact z

/-- Deterministic four-way construction without addresses. All (h+1)4^h
inputs are independent raw bits, each query to a bit is charged separately. -/
theorem explicit_hard (h : ℕ) :
    ∃ f : Cube (Fin ((h+1)*4^h)) → Bool,
      Balanced f ∧ Nonempty (Partition f ((h+1)*3^h)) ∧
      (∀ t : Tree (Fin ((h+1)*4^h)) Bool,
        (7/2 : ℚ)^h * (1-2*err f t) ≤ cost t) ∧
      (∀ r : RandomTree (Fin ((h+1)*4^h)),
        (7/2 : ℚ)^h * (1-2*r.err f) ≤ r.cost) := by
  obtain ⟨f,⟨P⟩,⟨B⟩⟩ := family h
  exact ⟨f,B.balanced,⟨P.partition⟩,fun t => clear h _ _ (B.deterministic t),
    fun r => clear h _ _ (B.randomized r)⟩


theorem overhead (h : ℕ) : (h:ℚ)+1 ≤ 4000*(4001/4000:ℚ)^h := by
  have hv (k : ℕ) : (k:ℚ)+4000 ≤ 4000*(4001/4000:ℚ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℚ) k]
  linarith [hv h]

theorem width_est (h : ℕ) :
    ((h:ℚ)+1)*3^h / 4000 ≤ (12003/4000:ℚ)^h := by
  have hx := mul_le_mul_of_nonneg_right (overhead h) (by positivity : (0:ℚ) ≤ 3^h)
  rw [mul_assoc,←mul_pow] at hx
  norm_num at hx
  linarith

theorem power_est (h : ℕ) (x y : ℚ) (he : y ≤ 1/3)
    (hx : (7/2:ℚ)^h * (1-2*y) ≤ x) :
    ((((h+1)*3^h : ℕ) : ℚ)/4000)^57 ≤ (3*x)^50 := by
  have e : (7/2:ℚ)^h ≤ 3*x := by
    have v := mul_le_mul_of_nonneg_left he (show 0 ≤ (7/2:ℚ)^h by positivity)
    linarith
  push_cast
  calc
    _ ≤ ((12003/4000:ℚ)^h)^57 :=
      pow_le_pow_left₀ (div_nonneg (by positivity) (by norm_num)) (width_est h) _
    _ = ((12003/4000:ℚ)^57)^h := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((7/2:ℚ)^50)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((7/2:ℚ)^h)^50 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) e _

theorem explicit_114 (h : ℕ) :
    ∃ (n w : ℕ) (f : Cube (Fin n) → Bool),
      w = (h+1)*3^h ∧ n = (h+1)*4^h ∧ n ≤ w^2 ∧
      Balanced f ∧ Nonempty (Partition f w) ∧
      (∀ t : Tree (Fin n) Bool, err f t ≤ 1/3 →
        ((w:ℚ)/4000)^57 ≤ (3*cost t)^50) ∧
      (∀ r : RandomTree (Fin n), r.err f ≤ 1/3 →
        ((w:ℚ)/4000)^57 ≤ (3*r.cost)^50) := by
  obtain ⟨f,hb,hP,ht,hr⟩ := explicit_hard h
  refine ⟨_,_,f,rfl,rfl,?_,hb,hP,fun t he => power_est h _ _ he (ht t),
    fun r he => power_est h _ _ he (hr r)⟩
  rw [mul_pow,← pow_mul,Nat.mul_comm h 2,pow_mul]
  exact Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
    (Nat.pow_le_pow_left (by decide) h)

end Hypercube.Word
