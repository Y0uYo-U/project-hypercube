import Hypercube.Locate

namespace Hypercube
open Finset Function
variable {X I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem avg_mono [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_abs [Fintype X] {f g : X → ℚ} (h : ∀ x, |f x| ≤ g x) :
    |avg f| ≤ avg g := by
  rw [avg,avg,div_eq_mul_inv,div_eq_mul_inv,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _) : (0:ℚ) ≤ (Fintype.card X : ℚ)⁻¹)]
  exact mul_le_mul_of_nonneg_right
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun x _ => h x))) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_abs_const [Fintype X] [Nonempty X] {f : X → ℚ} {c : ℚ}
    (h : ∀ x, |f x| ≤ c) : |avg f| ≤ c :=
  (avg_abs (g := fun _ => c) h).trans_eq (avg_const c)

theorem fubini (r : Face (I ⊕ J)) (g : Cube (I ⊕ J) → ℚ) :
    condAvg r g = condAvg (r ∘ Sum.inl)
      (fun x => condAvg (r ∘ Sum.inr) (fun y => g (Sum.elim x y))) := by
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  have h : ∑ x, g (fill r x) =
      ∑ z : Cube I × Cube J, g (Sum.elim (fill (r ∘ Sum.inl) z.1)
        (fill (r ∘ Sum.inr) z.2)) := by
    apply Fintype.sum_equiv e
    intro x
    congr 1
    funext i
    cases i <;> rfl
  simp only [condAvg,avg,h,Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  ring

@[simp] theorem abs_sign (x : Bool) : |sign x| = 1 := by
  cases x <;> norm_num [sign]

theorem mean_bound (r : Face I) (g : Cube I → Bool) :
    |condAvg r (fun x => sign (g x))| ≤ 1 :=
  avg_abs_const (fun _ => (abs_sign _).le)

variable {D : ℕ} {f : Cube I → Bool} {P : Cuts f D} {a : ℚ}

def massOf (P : Cuts f D) (S : Finset (Face I)) (r : Face I) : ℚ :=
  condAvg r (fun x => if P.cell x ∈ S then 1 else 0)

theorem massOf_le (S : Finset (Face I)) (r : Face I) : massOf P S r ≤ 1 := by
  unfold massOf condAvg
  refine (avg_mono (g := fun _ => 1) ?_).trans_eq (avg_const 1)
  intro x
  dsimp only
  split <;> norm_num

omit [Fintype I] in
theorem witness_coord (P : Cuts f D) (r : Face I) (x y : Cube I)
    (h : P.cell (fill r x) ≠ P.cell (fill r y)) :
    ∃ i, r i = none ∧ P.cell (fill r x) i = some (x i) := by
  by_contra! hn
  apply h
  apply (P.cell_eq _ _ ?_).1
  intro i b hb
  have hc := P.cell_mem _ i _ hb
  cases he : r i with
  | some t => simpa [fill,he] using hc
  | none =>
    have e : x i = b := by simpa [fill,he] using hc
    exact (hn i he (e.symm ▸ hb)).elim

theorem discard (P : Cuts f D) (S : Finset (Face I)) (r : Face I) (u : Face I)
    (h : ∀ x, P.cell (fill r x) ≠ u) : massOf P S r = massOf P (S.erase u) r := by
  simp [massOf,condAvg,h]

theorem split_mass (P : Cuts f D) (S : Finset (Face I)) (r : Face I)
    (i : I) (hi : r i = none) (z : Bool) :
    massOf P S (update r i (some z)) + massOf P S (update r i (some (!z))) =
      2 * massOf P S r := by
  cases z
  · exact cond_split r i hi _
  · rw [add_comm]; exact cond_split r i hi _

/-- Verification costs at most two new fair queries per candidate in
expectation. This induction works for arbitrary previously exposed bits. -/
theorem verify (L : Locator P a) (r : Face I) (S : Finset (Face I)) :
    massOf P S r ≤ L.p r + 2*a*S.card := by
  by_cases hh : ∃ x, P.cell (fill r x) ∈ S
  · obtain ⟨x,hx⟩ := hh
    by_cases he : ∀ y, P.cell (fill r x) = P.cell (fill r y)
    · have hd := L.done r (fun y z => (he y).symm.trans (he z))
      exact (massOf_le S r).trans (hd.trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) L.rate_nonneg)
          (Nat.cast_nonneg _))))
    push Not at he
    obtain ⟨y,hy⟩ := he
    obtain ⟨i,hi,hu⟩ := witness_coord P r x y hy
    have hexc : ∀ w, P.cell (fill (update r i (some (!(x i)))) w) ≠ P.cell (fill r x) := by
      intro w e
      have hm := P.cell_mem (fill (update r i (some (!(x i)))) w) i (x i) (by rw [e,hu])
      simp [fill] at hm
    have lower (z : Bool) :
        Fintype.card I - (fixed (update r i (some z))).card <
        Fintype.card I - (fixed r).card := by
      have hs := card_le_univ (fixed (update r i (some z)))
      rw [fixed_card r i hi] at hs ⊢
      omega
    have hit := verify L (update r i (some (x i))) S
    have miss := verify L (update r i (some (!(x i)))) (S.erase (P.cell (fill r x)))
    rw [← discard P S _ _ hexc] at miss
    have hc : ((S.erase (P.cell (fill r x))).card : ℚ) = S.card - 1 := by
      rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨_,hx⟩),Nat.cast_one]
    rw [hc] at miss
    have hs := split_mass P S r i hi (x i)
    have hv : L.p (update r i (some (x i))) + L.p (update r i (some (!(x i)))) ≤
        2*(L.p r + a) := by
      cases e : x i
      · exact L.step r i hi
      · rw [add_comm]; exact L.step r i hi
    linarith
  · push Not at hh
    have hz : massOf P S r = 0 := by simp [massOf,condAvg,hh]
    rw [hz]
    exact add_nonneg (L.nonneg r) (mul_nonneg (mul_nonneg (by norm_num) L.rate_nonneg)
      (Nat.cast_nonneg _))
termination_by Fintype.card I - (fixed r).card
decreasing_by all_goals exact lower _

end Hypercube
