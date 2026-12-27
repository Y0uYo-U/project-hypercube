import Hypercube.AllOuter

/-! A finite subproblem with optional abstention, as a criterion for
multiplicativity of every sufficiently long parity mask. -/
namespace Hypercube.Abstain
open Function Finset Optimum
variable {I : Type} [Fintype I] [DecidableEq I] {g : Cube I → Bool} {c : ℚ}

abbrev Try (I : Type) := Tree I (Option Bool)

def ok (g : Cube I → Bool) (r : Face I) (t : Try I) : Prop :=
  ∀ x b, t.eval (fill r x) = some b → b = g (fill r x)
def rate (t : Try I) : ℚ :=
  avg fun x => if (t.eval x).isSome then 1 else 0
def fairPrice (g : Cube I → Bool) (c : ℚ) : Prop :=
  ∀ t : Try I, ok g blank t → c * rate t ≤ cost t
def bill (c : ℚ) (t : Try I) (x : Cube I) :=
  (t.queries x : ℚ) + if (t.eval x).isSome then 0 else c
def loss (c : ℚ) (r : Face I) (t : Try I) := condAvg r (bill c t)

theorem at_root (c : ℚ) (t : Try I) :
    loss c blank t = cost t + c - c * rate t := by
  have he : bill c t = fun x =>
      (t.queries x : ℚ) + c - c*(if (t.eval x).isSome then 1 else 0) := by
    funext x
    unfold bill
    split <;> ring
  rw [loss,condAvg_blank,he,avg_sub,avg_add,avg_const,avg_scale]
  rfl

theorem loss_pos (hc : 0 ≤ c) (r : Face I) (t : Try I) :
    0 ≤ loss c r t := by
  rw [← avg_const (X := Cube I) 0]
  apply avg_mono
  intro x
  unfold bill
  split
  · exact add_nonneg (Nat.cast_nonneg _) le_rfl
  · exact add_nonneg (Nat.cast_nonneg _) hc

def scale (v : Tree I Bool) (r : Face I) (t : Try I) : ℕ :=
  ∑ x : Cube I, (Fintype.card (Cube I) * t.queries (fill r x) +
    if (t.eval (fill r x)).isSome then 0 else queries blank v)

theorem scaled (v : Tree I Bool) (r : Face I) (t : Try I) :
    loss (cost v) r t = (scale v r t : ℚ)/(Fintype.card (Cube I) : ℚ)^2 := by
  let D := (Fintype.card (Cube I) : ℚ)
  have hd : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  have hc : cost v * D = (queries blank v : ℚ) := by
    change rest blank v * D = _
    rw [ratio]
    exact div_mul_cancel₀ _ hd.ne'
  have h (x : Cube I) :
      bill (cost v) t (fill r x) * D =
      ((Fintype.card (Cube I) * t.queries (fill r x) +
        if (t.eval (fill r x)).isSome then 0 else queries blank v : ℕ) : ℚ) := by
    unfold bill
    rw [Nat.cast_add,Nat.cast_mul]
    change _ = D * _ + _
    split <;> push_cast <;> linarith
  change (∑ x, bill (cost v) t (fill r x)) / D = (scale v r t : ℚ) / D^2
  rw [sq,← div_div]
  congr 1
  rw [eq_div_iff hd.ne',sum_mul,scale,Nat.cast_sum]
  exact sum_congr rfl fun x _ => h x

theorem best (ha : IsA g c) (r : Face I) :
    ∃ t : Try I, ok g r t ∧ ∀ u, ok g r u → loss c r t ≤ loss c r u := by
  classical
  obtain ⟨v,_,hv⟩ := ha.1
  have h : ∃ n : ℕ, ∃ t : Try I, ok g r t ∧ scale v r t = n :=
    ⟨_,.leaf none,by simp [ok,Tree.eval],rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec h
  refine ⟨t,ht,fun u hu => ?_⟩
  rw [← hv,scaled,scaled,he]
  have hle := Nat.find_min' h (m := scale v r u) ⟨u,hu,rfl⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)

noncomputable def choose (ha : IsA g c) (r : Face I) := Classical.choose (best ha r)
noncomputable def price (ha : IsA g c) (r : Face I) := loss c r (choose ha r)
theorem valid (ha : IsA g c) (r : Face I) : ok g r (choose ha r) :=
  (Classical.choose_spec (best ha r)).1
theorem cheapest (ha : IsA g c) (r : Face I) (t : Try I) (h : ok g r t) :
    price ha r ≤ loss c r t := (Classical.choose_spec (best ha r)).2 _ h
theorem price_le (ha : IsA g c) (r : Face I) : price ha r ≤ c := by
  have h := cheapest ha r (.leaf none) (by simp [ok,Tree.eval])
  simpa [loss,condAvg,bill,Tree.eval,Tree.queries] using h
theorem success (ha : IsA g c) (r : Face I) (h : mono g r) : price ha r ≤ 0 := by
  have hc := cheapest ha r (.leaf (some (g (fill r (fun _ => false))))) (by
    intro x b hb
    cases Option.some.inj hb
    exact h _ _)
  simpa [loss,condAvg,bill,Tree.eval,Tree.queries] using hc

theorem start (ha : IsA g c) (h : fairPrice g c) : price ha blank = c := by
  refine le_antisymm (price_le _ _) ?_
  rw [price,at_root]
  linarith [h _ (valid ha blank)]

omit [Fintype I] in
theorem join {r : Face I} {i : I} (hi : r i = none) (l t : Try I)
    (hl : ok g (update r i (some false)) l) (ht : ok g (update r i (some true)) t) :
    ok g r (.ask i l t) := by
  intro x b h
  have E (v : Bool) (he : x i = v) : fill (update r i (some v)) x = fill r x := by
    rw [fill_update _ _ _ hi,← he,update_eq_self]
  rw [Tree.eval,show fill r x i = x i by simp [fill,hi]] at h
  cases hx : x i
  · have hh := hl x b
    rw [E _ hx] at hh
    exact hh (by simpa [hx] using h)
  · have hh := ht x b
    rw [E _ hx] at hh
    exact hh (by simpa [hx] using h)

theorem first (c : ℚ) (r : Face I) (i : I) (hi : r i = none) (l t : Try I) :
    loss c r (.ask i l t) =
      1+(loss c (update r i (some false)) l+loss c (update r i (some true)) t)/2 := by
  have hx := cond_split r i hi (bill c (.ask i l t))
  have he (b : Bool) :
      condAvg (update r i (some b)) (bill c (.ask i l t)) =
      1+loss c (update r i (some b)) (if b then t else l) := by
    have hz (x : Cube I) : fill (update r i (some b)) x i = b := by simp [fill]
    have eq (x : Cube I) : bill c (.ask i l t) (fill (update r i (some b)) x) =
        1+bill c (if b then t else l) (fill (update r i (some b)) x) := by
      cases b <;> simp [bill,Tree.eval,Tree.queries,hz,add_assoc]
    simp only [loss,condAvg,eq,avg_add,avg_const]
  rw [he,he] at hx
  change _ = 2 * loss c r (.ask i l t) at hx
  simp only [Bool.false_eq_true,if_false,if_true] at hx
  linarith

theorem step (ha : IsA g c) : Step 1 (fun r => c-price ha r) := by
  intro r i hi
  have h := cheapest ha r _ (join hi _ _ (valid ha _) (valid ha _))
  rw [first _ _ _ hi] at h
  dsimp only [price] at h ⊢
  linarith

end Hypercube.Abstain
