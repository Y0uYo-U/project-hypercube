import Hypercube.Soft

/-! Turn a possibly hidden event into a report law. It suffices to prove
that the word is uniform outside the event in every restriction, and
that the event is monotone as information is added. -/
namespace Hypercube.Veil
open Function Finset

variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]

def view (r : I → Option X) (x : I → X) (i : I) := (r i).getD (x i)
def cond (r : I → Option X) (F : (I → X) → ℚ) := avg fun x => F (view r x)

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem after (r : I → Option X) (i : I) (hi : r i = none) (x : I → X) (a : X) :
    view (update r i (some a)) x = view r (update x i a) := by
  funext j
  by_cases h : j = i
  · subst j; simp [view,hi]
  simp [view,h]

theorem avg_split (r : I → Option X) (i : I) (hi : r i = none)
    (F : (I → X) → ℚ) :
    avg (fun a => cond (update r i (some a)) F) = cond r F := by
  unfold cond
  conv => rhs; rw [resample_avg i]
  simp only [after r i hi]
  simpa only [Law.E_fair] using (Law.fair (I → X)).swap_avg (fun a x => F (view r (update x i a)))

omit [Nonempty X] in
theorem cmp (r : I → Option X) {F G : (I → X) → ℚ} (h : ∀ x, F x ≤ G x) :
    cond r F ≤ cond r G := avg_mono (fun _ => h _)

omit [Nonempty X] in
theorem ad (r : I → Option X) (F G : (I → X) → ℚ) :
    cond r (fun x => F x + G x) = cond r F + cond r G := avg_add _ _

omit [Nonempty X] in
theorem subtract (r : I → Option X) (F G : (I → X) → ℚ) :
    cond r (fun x => F x - G x) = cond r F - cond r G := avg_sub _ _

omit [Nonempty X] in
theorem mult (r : I → Option X) (z : ℚ) (F : (I → X) → ℚ) :
    cond r (fun x => z * F x) = z * cond r F := avg_scale _ _

structure Event (g : (I → X) → Y) where
  tag : (I → Option X) → (I → X) → Bool
  start : ∀ x, tag (fun _ => none) x = false
  finish : ∀ x, tag (fun i => some (x i)) x = true
  up : ∀ r i a x, r i = none → tag r x = true → tag (update r i (some a)) x = true
  secret : ∀ r (F : Y → ℚ), cond r (fun x => if tag r x then 0 else F (g x)) =
    cond r (fun x => if tag r x then 0 else avg F)

namespace Event
variable {g : (I → X) → Y} (D : Event g)

def rate (r : I → Option X) := cond r fun x => if D.tag r x then 1 else 0

def law (r : I → Option X) : Law (Option Y) :=
  (Law.fair (I → X)).push fun x =>
    if D.tag r (view r x) then some (g (view r x)) else none

omit [Nonempty Y] in
theorem E (r : I → Option X) (G : Option Y → ℚ) :
    (D.law r).E G = cond r (fun x => G (if D.tag r x then some (g x) else none)) := by
  rw [law,Law.E_push,Law.E_fair]
  rfl

omit [Nonempty Y] in
theorem exposed (r : I → Option X) : (D.law r).E seen = D.rate r := by
  rw [E,rate]
  apply congrArg (cond r)
  funext x
  cases D.tag r x <;> rfl

omit [Nonempty Y] [DecidableEq Y] in
theorem rises (r : I → Option X) (i : I) (hi : r i = none) :
    D.rate r ≤ avg (fun x => D.rate (update r i (some x))) := by
  unfold rate
  conv => lhs; rw [← avg_split r i hi]
  apply avg_mono
  intro x
  apply cmp
  intro y
  cases he : D.tag r y
  · simp; split <;> norm_num
  · simp [D.up r i x y hi he]

omit [Nonempty Y] in
theorem pay (r : I → Option X) (G : Option Y → ℚ) :
    (D.law r).E G = cond r (fun x => G (some (g x))) +
      (G none-avg (fun z => G (some z))) * (1-D.rate r) := by
  let W : Y → ℚ := fun z => G (some z)
  have he (x : I → X) :
      G (if D.tag r x then some (g x) else none) =
      G (some (g x)) - (if D.tag r x then 0 else W (g x)) +
        G none * (1-(if D.tag r x then 1 else 0)) := by
    cases D.tag r x <;> simp [W]
  have hh (x : I → X) :
      (if D.tag r x then 0 else avg W) =
      avg W * (1-(if D.tag r x then 1 else 0)) := by
    cases D.tag r x <;> simp
  rw [E]
  simp_rw [he]
  rw [ad,subtract,D.secret]
  simp_rw [hh]
  rw [mult,mult,subtract]
  have h1 : cond r (fun _ => 1) = 1 := avg_const _
  rw [h1]
  unfold W rate
  ring

def soft (p : (I → Option X) → ℚ) (a : ℚ) (ha : 0 ≤ a)
    (h0 : p (fun _ => none) = 0) (hd : ∀ r, D.rate r ≤ p r)
    (hs : ∀ r i, r i = none →
      avg (fun x => p (update r i (some x))) ≤ p r + a) : Soft I X Y g a where
  report := D.law
  p := p
  zp := ha
  empty := by
    apply Law.one_point
    intro F
    simp [E,cond,D.start]
  full x := by
    apply Law.one_point
    intro F
    have hx (y : I → X) : view (fun i => some (x i)) y = x := rfl
    simp [E,cond,hx,D.finish]
  initial := h0
  dom r := (D.exposed r).le.trans (hd r)
  step := hs
  reveal r i hi := by
    refine ⟨avg (fun x => D.rate (update r i (some x))) - D.rate r,
      sub_nonneg.mpr (D.rises r i hi),?_⟩
    intro F
    simp only [D.pay,avg_add,avg_scale,avg_sub,avg_const,avg_split _ _ hi]
    ring

end Event
end Hypercube.Veil
