import Hypercube.Spread
import Hypercube.Quarter

namespace Hypercube.Spread
open Function Finset Optimum
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

theorem frequent (P : Cover f) (y : Cube I) (hp : 0 < width (P.atInput y)) :
    ∃ i ∈ fixed (P.atInput y), 1 ≤ price (width (P.atInput y)) * avg (bit P i) := by
  let m := width (P.atInput y)
  have hm : m = (fixed (P.atInput y)).card := rfl
  have hb := mul_le_mul_of_nonneg_left (many P y) (price_pos hp).le
  rw [show price m * (2*(1-1/(2:ℚ)^m)) = (m:ℚ) from div_mul_cancel₀ _ (denom hp).ne',
    mul_sum] at hb
  by_contra! hn
  have h : (∑ i ∈ fixed (P.atInput y), price m * avg (bit P i)) <
      ∑ _i ∈ fixed (P.atInput y), (1:ℚ) :=
    sum_lt_sum_of_nonempty (card_pos.mp hp) hn
  simp only [sum_const,nsmul_eq_mul,mul_one,← hm] at h
  exact h.not_ge hb

def budget (P : Cover f) (H : ℕ → ℚ) (r : Face I) :=
  avg fun x => H (width ((residual P r).atInput x))

theorem split_price (P : Cover f) (H : ℕ → ℚ) (r : Face I) (i : I) (hi : r i = none) :
    budget P H (update r i (some false)) + budget P H (update r i (some true)) =
    2 * avg (fun x => H (((fixed ((residual P r).atInput x)).erase i).card)) := by
  let g := fun x => H (((fixed (clean r (P.atInput x))).erase i).card)
  have hz (b : Bool) : budget P H (update r i (some b)) =
      condAvg (update r i (some b)) g := by
    unfold budget condAvg
    apply congrArg avg
    funext x
    change H (fixed (clean (update r i (some b)) (P.atInput _))).card = _
    rw [erase]
  rw [hz,hz,cond_split r i hi]
  rfl

theorem descent (P : Cover f) (H : ℕ → ℚ) (r : Face I) (m : ℕ)
    (hmin : ∀ x, m ≤ width ((residual P r).atInput x))
    (hs : ∀ j : ℕ, m ≤ j → price m ≤ H j - H (j-1))
    (i : I) (hi : r i = none) (hc : 1 ≤ price m * avg (bit (residual P r) i)) :
    1 + (budget P H (update r i (some false)) +
      budget P H (update r i (some true)))/2 ≤ budget P H r := by
  rw [split_price _ _ _ _ hi,mul_div_cancel_left₀ _ (by norm_num : (2:ℚ) ≠ 0)]
  rw [← le_sub_iff_add_le]
  apply le_trans hc
  unfold budget
  rw [← avg_scale, ← avg_sub]
  apply avg_mono
  intro x
  let u := (residual P r).atInput x
  change price m * (if i ∈ fixed u then 1 else 0) ≤
    H (fixed u).card - H ((fixed u).erase i).card
  split
  · rename_i h
    rw [card_erase_of_mem h,mul_one]
    exact hs _ (hmin _)
  · rename_i h
    rw [erase_eq_of_notMem h]
    simp

theorem first (P : Cover f) (r : Face I) :
    ∃ y, ∀ x, width ((residual P r).atInput y) ≤ width ((residual P r).atInput x) := by
  obtain ⟨y,_,hy⟩ := exists_min_image (univ : Finset (Cube I))
    (fun z => width ((residual P r).atInput z)) univ_nonempty
  exact ⟨y,fun x => hy x (mem_univ _)⟩

omit [DecidableEq I] in
theorem fresh (P : Cover f) (r : Face I) (y : Cube I) (i : I)
    (hi : i ∈ fixed ((residual P r).atInput y)) : r i = none := by
  cases he : r i with
  | none => rfl
  | some b => simp [residual,clean,he] at hi


theorem fewer (r : Face I) (i : I) (hi : r i = none) (b : Bool) :
    (univ.filter fun j => update r i (some b) j = none).card <
    (univ.filter fun j => r j = none).card := by
  apply card_lt_card
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simp at hj
    · simpa [e] using hj
  · intro h
    have he := h (show i ∈ univ.filter fun j => r j = none by simp [hi])
    simp at he

theorem increment {m j : ℕ} (hp : 0 < m) (hj : m ≤ j) :
    price m ≤ charge j - charge (j-1) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [charge,Nat.add_sub_cancel,add_sub_cancel_left]
    exact price_mono hp hj

theorem upper (P : Cover f) (r : Face I) :
    value f r ≤ budget P charge r := by
  obtain ⟨y,hy⟩ := first P r
  by_cases hz : width ((residual P r).atInput y) = 0
  · have hc : mono f r := fun a b =>
      (clear (residual P r) y hz a).symm.trans (clear (residual P r) y hz b)
    rw [stop r hc]
    unfold budget
    rw [← avg_const (X := Cube I) 0]
    exact avg_mono (fun _ => charge_nonneg _)
  · have hp := Nat.pos_of_ne_zero hz
    obtain ⟨i,hi,hc⟩ := frequent (residual P r) y hp
    have he := fresh P r y i hi
    have hlt (b : Bool) := fewer r i he b
    have hu := descent P charge r _ hy (fun _ => increment hp) i he hc
    have hl := upper P (update r i (some false))
    have hr := upper P (update r i (some true))
    linarith only [bellman f r i he,hl,hr,hu]
termination_by (univ.filter fun j => r j = none).card
decreasing_by all_goals exact hlt _

theorem root (P : Cover f) (H : ℕ → ℚ) :
    budget P H blank = avg (fun x => H (width (P.atInput x))) := by
  have E (x : Cube I) : (residual P blank).atInput x = P.atInput x := by
    funext i
    rfl
  simp only [budget,E]

theorem quadratic (P : Cover f) : value f blank ≤ avg (fun x =>
    let w : ℚ := width (P.atInput x)
    w*(w+1)/4+2) := by
  have h := upper P blank
  rw [root] at h
  apply h.trans
  apply avg_mono
  intro x
  apply (charge_bound _).trans
  exact sub_le_self _ (div_nonneg (by positivity) (by positivity))

end Hypercube.Spread

namespace Hypercube.Spread

/-- R1. Both inequalities in the exact cost estimate, including the
    residual term at every cell width, even width zero. -/
theorem quadratic_sharp {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}
    (P : Cover f) :
    Optimum.value f blank ≤ avg (fun x => charge (width (P.atInput x))) ∧
    avg (fun x => charge (width (P.atInput x))) ≤ avg (fun x =>
      let j := width (P.atInput x)
      (j : ℚ) * (j + 1) / 4 + 2 - ((j : ℚ) + 2) / 2 ^ j) := by
  have h := upper P blank
  rw [root] at h
  exact ⟨h, avg_mono (fun x => charge_bound (width (P.atInput x)))⟩

end Hypercube.Spread
