import Hypercube.Criterion

/-! A global linear prediction bound is equivalent to a local potential.
The error is averaged over all inputs. No correctness condition is imposed
on a predictor. Its conditional loss is optimized at every restriction. -/
namespace Hypercube.Prediction
open Function Finset Tree Optimum
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Cube J → Bool} {c : ℚ}

def linear (g : Cube J → Bool) (c : ℚ) :=
  ∀ t : Tree J Bool, c*(1-2*err g t) ≤ cost t

def penalty (g : Cube J → Bool) (c : ℚ) (t : Tree J Bool) (x : Cube J) :=
  (t.queries x : ℚ) + 2*c*(if t.eval x = g x then (0:ℚ) else 1)

def risk (g : Cube J → Bool) (c : ℚ) (r : Face J) (t : Tree J Bool) :=
  condAvg r (penalty g c t)

theorem root (g : Cube J → Bool) (c : ℚ) (t : Tree J Bool) :
    risk g c blank t = cost t + 2*c*err g t := by
  unfold risk penalty
  rw [condAvg_blank,avg_add,avg_scale]; rfl

def scale (g : Cube J → Bool) (v : Tree J Bool) (r : Face J) (t : Tree J Bool) : ℕ :=
  ∑ x : Cube J, (Fintype.card (Cube J) * t.queries (fill r x) +
       if t.eval (fill r x) = g (fill r x) then 0 else 2 * queries blank v)

theorem scaled (g : Cube J → Bool) (v : Tree J Bool) (r : Face J) (t : Tree J Bool) :
    risk g (cost v) r t = (scale g v r t : ℚ)/(Fintype.card (Cube J) : ℚ)^2 := by
  let D := (Fintype.card (Cube J) : ℚ)
  have hd : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  have hc : cost v * D = (queries blank v : ℚ) := by
    change rest blank v * D = _
    rw [ratio]
    exact div_mul_cancel₀ _ hd.ne'
  have h (x : Cube J) :
      penalty g (cost v) t (fill r x) * D =
      ((Fintype.card (Cube J) * t.queries (fill r x) +
        if t.eval (fill r x) = g (fill r x) then 0 else 2 * queries blank v : ℕ) : ℚ) := by
    unfold penalty
    rw [Nat.cast_add,Nat.cast_mul]
    change _ = D * _ + _
    split <;> push_cast <;> linarith
  change (∑ x, penalty g (cost v) t (fill r x)) / D = (scale g v r t : ℚ) / D^2
  rw [sq,← div_div]
  congr 1
  rw [eq_div_iff hd.ne',sum_mul,scale,Nat.cast_sum]
  exact sum_congr rfl fun x _ => h x

theorem best (ha : IsA g c) (r : Face J) :
    ∃ t : Tree J Bool, ∀ u, risk g c r t ≤ risk g c r u := by
  classical
  obtain ⟨v,_,hv⟩ := ha.1
  have h : ∃ n : ℕ, ∃ t, scale g v r t = n := ⟨_,v,rfl⟩
  obtain ⟨t,he⟩ := Nat.find_spec h
  refine ⟨t,fun u => ?_⟩
  rw [← hv,scaled,scaled,he]
  have hle := Nat.find_min' h (m := scale g v r u) ⟨u,rfl⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)

noncomputable def choose (ha : IsA g c) (r : Face J) := Classical.choose (best ha r)
noncomputable def price (ha : IsA g c) (r : Face J) := risk g c r (choose ha r)

theorem cheapest (ha : IsA g c) (r : Face J) (t : Tree J Bool) :
    price ha r ≤ risk g c r t := (Classical.choose_spec (best ha r)) t

theorem initial (ha : IsA g c) (h : linear g c) : price ha blank = c := by
  obtain ⟨t,ht,hv⟩ := ha.1
  have hu := cheapest ha blank t
  rw [root,hv,err_zero ht] at hu
  unfold price at hu ⊢
  rw [root] at hu ⊢
  linarith [h (choose ha blank)]

theorem leaf (g : Cube J → Bool) (c : ℚ) (r : Face J) (b : Bool) :
    risk g c r (.leaf b) = c - (c*sign b) * mean g r := by
  have he (x : Cube J) : penalty g c (.leaf b) x = c - (c*sign b) * sign (g x) := by
    cases b <;> cases h : g x <;> simp [penalty,Tree.queries,Tree.eval,sign,h] <;> ring
  simp only [risk,condAvg,he,avg_sub,avg_const,avg_scale,mean]

theorem first (g : Cube J → Bool) (c : ℚ) (r : Face J) (i : J) (hi : r i = none)
    (l t : Tree J Bool) : risk g c r (.ask i l t) =
      1+(risk g c (update r i (some false)) l+risk g c (update r i (some true)) t)/2 := by
  have hx := cond_split r i hi (penalty g c (.ask i l t))
  have he (b : Bool) :
      condAvg (update r i (some b)) (penalty g c (.ask i l t)) =
      1+risk g c (update r i (some b)) (if b then t else l) := by
    have hz (x : Cube J) : fill (update r i (some b)) x i = b := by simp [fill]
    have eq (x : Cube J) : penalty g c (.ask i l t) (fill (update r i (some b)) x) =
        1+penalty g c (if b then t else l) (fill (update r i (some b)) x) := by
      cases b <;> simp [penalty,Tree.eval,Tree.queries,hz,add_assoc]
    simp only [risk,condAvg,eq,avg_add,avg_const]
  rw [he,he] at hx
  change _ = 2 * risk g c r (.ask i l t) at hx
  simp only [Bool.false_eq_true,if_false,if_true] at hx
  linarith

theorem dom (ha : IsA g c) (hc : 0 < c) (r : Face J) :
    |mean g r| ≤ (c-price ha r)/c := by
  have hu := cheapest ha r (.leaf true)
  have hl := cheapest ha r (.leaf false)
  norm_num [leaf,sign] at hu hl
  rw [abs_le]
  constructor
  · rw [neg_le,le_div_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith

noncomputable def certificate (ha : IsA g c) (hc : 0 < c) (h : linear g c) :
    Certificate g (1/c) where
  m := mean g
  p r := (c-price ha r)/c
  rate_nonneg := by positivity
  p_blank := by simp [initial ha h]
  m_blank := by
    have ht := dom ha hc blank
    rw [initial ha h,sub_self,zero_div] at ht
    exact abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))
  m_full x := by simp [mean,condAvg]
  bound r := mean_bound _ _
  dom := dom ha hc
  fair r i hi := cond_split r i hi _
  step := by
    intro r i hi
    have hs := cheapest ha r (.ask i (choose ha (update r i (some false)))
      (choose ha (update r i (some true))))
    rw [first _ _ _ _ hi] at hs
    rw [← add_div,← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hc.le
    unfold price at *
    linarith

theorem sharp_iff (ha : IsA g c) (hc : 0 < c) :
    Nonempty (Sharp g c) ↔ linear g c := by
  refine ⟨fun ⟨A⟩ => A.lower,fun h => ?_⟩
  obtain ⟨t,ht,hv⟩ := ha.1
  exact ⟨⟨certificate ha hc h,hc,t,ht,hv⟩⟩

theorem sufficient (ha : IsA g c) (hc : 0 < c) (h : linear g c) (f : Cube I → Bool) :
    IsA (comp f g) (value f blank * c) := by
  obtain ⟨A⟩ := (sharp_iff ha hc).mpr h
  exact A.any_outer (attained f)

end Hypercube.Prediction
