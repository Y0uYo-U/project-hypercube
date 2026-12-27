import Hypercube.Preview
import Hypercube.Switch

namespace Hypercube.Preview
open Function Finset Optimum
noncomputable section

variable {S : ℝ → Prop} {C : ℝ → ℝ}
def pair (x y : ℝ) : Bool → ℝ := fun b => if b then y else x
@[simp] theorem pair_left (x y z : ℝ) : update (pair x y) false z = pair z y := by
  funext b; cases b <;> simp [pair]
@[simp] theorem pair_right (x y z : ℝ) : update (pair x y) true z = pair x z := by
  funext b; cases b <;> simp [pair]

def dual (S : ℝ → Prop) (C : ℝ → ℝ) (x y c : ℝ) :=
  Expense Switch.either S C (pair x y) c

theorem left {x y u t a b : ℝ}
    (hx : |x| < u) (hu : u ≤ 1) (hs : S u) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ht : (1-t)*(-u)+t*u=x)
    (l : dual S C (-u) y a) (r : dual S C u y b) :
    dual S C x y ((1-t)*a+t*b) := by
  apply Expense.ask (pair x y) false u t a b hx hu hs h0 h1 ht
  · rw [pair_left]; exact l
  · rw [pair_left]; exact r

theorem right {x y u t a b : ℝ}
    (hy : |y| < u) (hu : u ≤ 1) (hs : S u) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ht : (1-t)*(-u)+t*u=y)
    (l : dual S C x (-u) a) (r : dual S C x u b) :
    dual S C x y ((1-t)*a+t*b) := by
  apply Expense.ask (pair x y) true u t a b hy hu hs h0 h1 ht
  · rw [pair_right]; exact l
  · rw [pair_right]; exact r

theorem terminal {x y : ℝ} (h : x = 1 ∨ y = 1 ∨ (x = -1 ∧ y = -1)) :
    dual S C x y (C |x| + C |y|) := by
  have he : (∑ i, C |pair x y i|) = C |x| + C |y| := by
    rw [Fintype.sum_bool]; simp only [pair,if_false,if_true,Bool.false_eq_true]; ring
  rw [← he]
  apply Expense.stop
  intro a b
  rcases h with hx | hy | ⟨hx,hy⟩
  · simp [Switch.either,fill,confirmed,pair,hx]
  · simp [Switch.either,fill,confirmed,pair,hy]
  · norm_num [Switch.either,fill,confirmed,pair,hx,hy]

/-- Two bits suffice for sharpness at every intermediate level.
When the preview favors a one, confirm the same bit. Otherwise first
probe the other bit. -/
theorem or_cost (h0 : C 0 = 0) (h1 : C 1 = 1) (ha : S 1) {u : ℝ}
    (hu : 0 < u) (hv : u < 1) (hs : S u) :
    free Switch.either S C (3/2+(C u-u)/4) := by
  have final (x : ℝ) (hx : x = -1 ∨ x = 1) : dual S C (-1) x 2 := by
    have hh := terminal (S := S) (C := C) (x := -1) (y := x)
      (by rcases hx with h|h; exact Or.inr (Or.inr ⟨rfl,h⟩); exact Or.inr (Or.inl h))
    rcases hx with hx|hx <;> rw [hx] at hh ⊢ <;> norm_num [h1] at hh <;> exact hh
  have last : dual S C (-1) 0 2 := by
    have hh := right (y := 0) (u := 1) (t := 1/2) (by norm_num) le_rfl ha
      (by norm_num) (by norm_num) (by norm_num) (final (-1) (.inl rfl)) (final 1 (.inr rfl))
    norm_num at hh; exact hh
  have high : dual S C u 0 (2-(1+u)/2) := by
    have yes : dual S C 1 0 1 := by
      simpa [h0,h1] using (terminal (S := S) (C := C) (x := 1) (y := 0) (.inl rfl))
    have hh := left (x := u) (u := 1) (t := (1+u)/2)
      (by rwa [abs_of_pos hu]) le_rfl ha (by linarith) (by linarith) (by ring) last yes
    convert hh using 1; ring
  have low : dual S C (-u) 0 (3/2+C u/2) := by
    have z : dual S C (-u) (-1) 2 := by
      have yes : dual S C 1 (-1) 2 := by
        have h := terminal (S := S) (C := C) (x := 1) (y := -1) (.inl rfl)
        norm_num [h1] at h; exact h
      have hh := left (x := -u) (u := 1) (t := (1-u)/2)
        (by rwa [abs_neg,abs_of_pos hu]) le_rfl ha (by linarith) (by linarith) (by ring)
        (final (-1) (.inl rfl)) yes
      convert hh using 1; ring
    have yes : dual S C (-u) 1 (C u+1) := by
      simpa [abs_of_pos hu,h1] using
        (terminal (S := S) (C := C) (x := -u) (y := 1) (.inr (.inl rfl)))
    have hh := right (y := 0) (u := 1) (t := 1/2) (by norm_num) le_rfl ha
      (by norm_num) (by norm_num) (by ring) z yes
    convert hh using 1; ring
  have hh := left (x := 0) (u := u) (t := 1/2) (by rwa [abs_zero]) hv.le hs
    (by norm_num) (by norm_num) (by ring) low high
  have he : pair 0 0 = fun _ => 0 := by funext b; cases b <;> rfl
  unfold dual at hh
  rw [he] at hh
  unfold free
  convert hh using 1; ring

theorem sharp {u : ℝ} (hu : 0 < u) (hv : u < 1) (κ : ℝ) :
    noGain Switch.either (two u) (fee κ) ↔ u ≤ κ := by
  refine ⟨fun h => ?_,upper _⟩
  have he := h _ (or_cost (C := fee κ) (S := two u)
    (by simp [fee]) (by norm_num [fee]) (.inr rfl) hu hv (.inl rfl))
  rw [value_eq Switch.orData.isA] at he
  norm_num [fee,hu.ne',hv.ne] at he
  linarith

theorem universal {u : ℝ} (hu : 0 < u) (hv : u < 1) (κ : ℝ) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (f : Cube I → Bool),
      noGain f (two u) (fee κ)) ↔ u ≤ κ :=
  ⟨fun h => (sharp hu hv κ).mp (h Bool Switch.either),fun h _ _ _ f => upper f h⟩

theorem multi {C : ℝ → ℝ} (h0 : C 0 = 0) (h1 : C 1 = 1) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (f : Cube I → Bool),
      noGain f (fun _ => True) C) ↔ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ C u := by
  constructor
  · intro h u hl hr
    rcases hl.eq_or_lt with e|hu
    · rw [← e,h0]
    rcases hr.eq_or_lt with e|hv
    · rw [e,h1]
    have he := h Bool Switch.either _ (or_cost h0 h1 trivial hu hv trivial)
    rw [value_eq Switch.orData.isA] at he
    push_cast at he
    linarith
  · exact fun h _ _ _ f => bound f (fun t ht hu _ => h t ht hu)

end
end Hypercube.Preview
