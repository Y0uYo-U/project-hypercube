import Hypercube.UnionTiles

namespace Hypercube.LocalGap
open Function Finset

abbrev V (T M : Type) := T × U ⊕ M
abbrev Moves (T M : Type) := T × A ⊕ M
variable {T M : Type} [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M]
def mass (T : Type) [Fintype T] : ℚ := 157*(Fintype.card T:ℚ)/16
def price (T : Type) [Fintype T] : ℚ := 49*(Fintype.card T:ℚ)/5
def cheap (T : Type) [Fintype T] : ℚ := 39*(Fintype.card T:ℚ)/4

def pack (x : T → A) (z : Cube M) : Cube (V T M) := Sum.elim (uncurry x) z
def first (u : Cube (V T M)) : T → A := curry (u ∘ Sum.inl)
def second (u : Cube (V T M)) : Cube M := u ∘ Sum.inr

omit [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M] in
@[simp] theorem pack_inv (u : Cube (V T M)) : pack (first u) (second u) = u := by
  funext i; rcases i with ⟨i,j⟩|k <;> rfl
omit [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M] in
@[simp] theorem first_pack (x : T → A) (z : Cube M) : first (pack x z) = x := rfl
omit [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M] in
@[simp] theorem second_pack (x : T → A) (z : Cube M) : second (pack x z) = z := rfl

theorem avg_pack (G : Cube (V T M) → ℚ) :
    avg G = avg (fun x : T → A => avg fun z : Cube M => G (pack x z)) := by
  let e : (T → A) ≃ Cube (T × U) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [Abstain.avg_union,← avg_equiv e]
  rfl

noncomputable def gate (T M : Type) [Fintype T] [Fintype M] : Cube (V T M) → Bool :=
  masked (comp xorAll g)

def rest (x : T → A) : ℚ := mass T - degreeSum x

def go (u : Cube (V T M)) : Moves T M → Cube (V T M)
  | .inl (i,y) => pack (update (first u) i y) (second u)
  | .inr j => pack (first u) (toggle (second u) j)
def weight (u : Cube (V T M)) : Moves T M → ℚ
  | .inl (i,y) => W (first u i) y
  | .inr _ => rest (first u) / (Fintype.card M : ℚ)

omit [DecidableEq T] in
theorem rest_nn (x : T → A) : 0 ≤ rest x := by
  have h := sum_le_card_nsmul (univ : Finset T) (fun i => r (x i)) 9 (fun i _ => degree_le _)
  rw [card_univ,nsmul_eq_mul] at h
  unfold rest mass degreeSum
  linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card T)]

omit [DecidableEq T] [DecidableEq M] in
theorem wt_nn (u : Cube (V T M)) (i : Moves T M) : 0 ≤ weight u i := by
  rcases i with ⟨i,y⟩|j
  · simp only [weight,W]; positivity
  · exact div_nonneg (rest_nn _) (Nat.cast_nonneg _)

omit [DecidableEq T] [DecidableEq M] in
theorem wt_total [Nonempty M] (u : Cube (V T M)) :
    ∑ i, weight u i = mass T := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [weight,degree,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ (show (Fintype.card M:ℚ) ≠ 0 by exact_mod_cast Fintype.card_pos.ne')]
  exact add_sub_cancel _ _

theorem flips (u : Cube (V T M)) (a : Moves T M) (h : weight u a ≠ 0) :
    gate T M u ≠ gate T M (go u a) := by
  have he (x : Cube (V T M)) : gate T M x =
      xor (xorAll (g ∘ first x)) (xorAll (second x)) := rfl
  rw [he,he]
  rcases a with ⟨i,y⟩|j
  · have hc : xorAll (g ∘ first u) ≠ xorAll (g ∘ update (first u) i y) :=
      xor_change _ _ i (by simp only [comp_apply,update_self]; exact edge_diff _ _ h)
        (fun l hl => by simp [hl])
    simp only [go,first_pack,second_pack]
    exact (show ∀ a b c : Bool, a ≠ b → xor a c ≠ xor b c by decide) _ _ _ hc
  · have hc : xorAll (second u) ≠ xorAll (toggle (second u) j) :=
      xor_change _ _ j (by simp [toggle]) (fun l hl => by simp [toggle,hl])
    simp only [go,first_pack,second_pack]
    exact (show ∀ a b c : Bool, b ≠ c → xor a b ≠ xor a c by decide) _ _ _ hc

end Hypercube.LocalGap
