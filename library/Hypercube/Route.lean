import Hypercube.PullPrice

namespace Hypercube
open Function Finset

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {g : Cube I → Bool} {c v : ℚ}

/-- A finite list of outgoing moves from each input. We allow zero weights. -/
structure Route (g : Cube I → Bool) (c : ℚ) (D : Type) [Fintype D] where
  go : Cube I → D → Cube I
  wt : Cube I → D → ℚ
  pos : 0 < c
  nn : ∀ x i, 0 ≤ wt x i
  total : ∀ x, ∑ i, wt x i = c
  flips : ∀ x i, wt x i ≠ 0 → g x ≠ g (go x i)
  invariant : ∀ F : Cube I → ℚ,
    avg (fun x => ∑ i, wt x i * F (go x i)) = c * avg F

namespace Route
variable (R : Route g c D)

def law : Law (Cube I × D) where
  p a := (R.wt a.1 a.2 / c) / (Fintype.card (Cube I) : ℚ)
  nn a := div_nonneg (div_nonneg (R.nn _ _) R.pos.le) (by positivity)
  one := by
    rw [Fintype.sum_prod_type]
    simp only [div_eq_mul_inv,← sum_mul,R.total,mul_inv_cancel₀ R.pos.ne',one_mul,
      sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

theorem mean (F : Cube I × D → ℚ) :
    R.law.E F = avg (fun x => ∑ i, R.wt x i * F (x,i)) / c := by
  simp only [Law.E,law,Fintype.sum_prod_type,avg,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  ring

theorem mean_start (F : Cube I → ℚ) : R.law.E (fun a => F a.1) = avg F := by
  rw [R.mean]
  simp only [← sum_mul,R.total,avg_scale]
  exact mul_div_cancel_left₀ _ R.pos.ne'

theorem mean_end (F : Cube I → ℚ) : R.law.E (fun a => F (R.go a.1 a.2)) = avg F := by
  rw [R.mean,R.invariant]
  exact mul_div_cancel_left₀ _ R.pos.ne'

theorem live (a : Cube I × D) (h : R.law.p a ≠ 0) : g a.1 ≠ g (R.go a.1 a.2) := by
  apply R.flips
  intro hz
  apply h; simp [law,hz]

theorem both (R : Route g c D) : ∀ b, ∃ x, g x = b := by
  have hs : ∃ a, R.law.p a ≠ 0 := by
    by_contra hn
    push Not at hn
    have he := R.law.one
    simp [hn] at he
  obtain ⟨a,ha⟩ := hs
  intro b
  by_cases hb : g a.1 = b
  · exact ⟨a.1,hb⟩
  · refine ⟨R.go a.1 a.2,?_⟩
    exact (show ∀ i j b : Bool, i ≠ j → i ≠ b → j = b by decide) _ _ _ (R.live a ha) hb

noncomputable def side (a : Cube I × D) (b : Bool) :=
  if g a.1 = b then a.1 else
    if g (R.go a.1 a.2) = b then R.go a.1 a.2 else (R.both b).choose

theorem value (a : Cube I × D) (b : Bool) : g (R.side a b) = b := by
  unfold side; split
  · assumption
  · split
    · assumption
    · exact (R.both b).choose_spec

theorem side_pair (a : Cube I × D) (h : R.law.p a ≠ 0) :
    (R.side a false = a.1 ∧ R.side a true = R.go a.1 a.2) ∨
    (R.side a true = a.1 ∧ R.side a false = R.go a.1 a.2) := by
  have hh := R.live a h
  cases hx : g a.1 <;> cases hy : g (R.go a.1 a.2) <;> simp_all [side]

theorem live_eq {X : Type} [Fintype X] (P : Law X) {F G : X → ℚ}
    (h : ∀ a, P.p a ≠ 0 → F a = G a) : P.E F = P.E G :=
  le_antisymm (P.mono_live fun a ha => (h a ha).le) (P.mono_live fun a ha => (h a ha).ge)

theorem fair (F : Cube I → ℚ) :
    (R.law.pair (Law.fair Bool)).E (fun u => F (R.side u.1 u.2)) = avg F := by
  rw [Law.E_pair]
  have he : R.law.E (fun a => (F a.1 + F (R.go a.1 a.2)) / 2) = avg F := by
    have ha := R.mean_start F
    have hb := R.mean_end F
    simp only [Law.E,div_eq_mul_inv,← mul_assoc,mul_add,← sum_mul,sum_add_distrib] at *
    linarith
  apply Eq.trans _ he
  apply live_eq
  intro a h
  rw [Law.E_fair,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  rcases R.side_pair a h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
  all_goals ring

def charge (P : Cover (fun _ : Cube I => false)) :=
  avg (fun x => ∑ i, R.wt x i * exits (P.atInput x) (R.go x i))

theorem separation (P : Cover (fun _ : Cube I => false)) :
    (R.law.pair (Law.fair Bool)).E (fun u =>
      exits (P.atInput (R.side u.1 u.2)) (R.side u.1 (!u.2))) = R.charge P / c := by
  rw [Law.E_pair]
  have he := R.mean (fun a => exits (P.atInput a.1) (R.go a.1 a.2))
  apply Eq.trans _ he
  apply live_eq
  intro a h
  rw [Law.E_fair,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  rcases R.side_pair a h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    simp only [Bool.not_true,Bool.not_false,h1,h2,P.exits_symm (R.go a.1 a.2) a.1] <;> ring

noncomputable def opposite (hv : 0 ≤ v)
    (h : ∀ P, v * (R.charge P / c) ≤ scCost P) : Opposite g v (Cube I × D) where
  law := R.law
  endpt := R.side
  pos := hv
  value := R.value
  uniform := R.fair
  bound P := (R.separation P).symm ▸ h P

end Route
end Hypercube
