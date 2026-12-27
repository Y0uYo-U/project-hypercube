import Hypercube.Partition

namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D E : ℕ} {a b : ℚ} {f : Cube I → Bool} {g : Cube J → Bool}

/-- Local certificate for reporting a cell, with a possible abstention.
Unlike a Boolean certificate it has no associated sign. -/
structure Locator (P : Cuts f D) (a : ℚ) where
  p : Face I → ℚ
  rate_nonneg : 0 ≤ a
  start : p blank = 0
  nonneg : ∀ r, 0 ≤ p r
  step : Step a p
  done : ∀ r, (∀ x y, P.cell (fill r x) = P.cell (fill r y)) → 1 ≤ p r

variable {P : Cuts f D}

theorem Locator.lower (L : Locator P a) (t : Tree I (Option (Face I)))
    (ok : ∀ x c, t.eval x = some c → P.cell x = c) :
    avg (fun x => if (t.eval x).isSome then 1 else 0) ≤ a * cost t := by
  let pay : Cube I → Option (Face I) → ℚ := fun _ o => if o.isSome then 1 else 0
  let legal : Cube I → Option (Face I) → Prop := fun x o => ∀ c, o = some c → P.cell x = c
  have leaf : ∀ r o, (∀ x, legal (fill r x) o) →
      condAvg r (fun x => pay x o) ≤ L.p r := by
    intro r o ho
    cases o with
    | none => simpa [pay,condAvg] using L.nonneg r
    | some c =>
      simpa [pay,condAvg] using
        L.done r (fun x y => (ho x c rfl).trans (ho y c rfl).symm)
  have h := global_gain a L.rate_nonneg pay legal L.p L.step
    leaf t blank (fun x => ok x)
  rw [condAvg_blank,L.start] at h
  unfold gain pay at h
  rw [avg_sub,avg_scale] at h
  exact sub_nonpos.mp h

omit [Fintype I] in
theorem Cuts.cell_mem (P : Cuts f D) (x : Cube I) : Mem (P.cell x) x := by
  intro i b h
  unfold cell at h
  split at h
  · exact Option.some.inj h
  · contradiction

omit [Fintype I] in
theorem Cuts.cell_agree (P : Cuts f D) (x y : Cube I) (he : P.cell x = P.cell y)
    (i : I) (hi : i ∈ P.keep x) : x i = y i := by
  have e : P.cell y i = some (x i) := by rw [← he]; simp [cell,hi]
  exact (P.cell_mem y i _ e).symm

omit [Fintype J] in
theorem product_step (L : Locator P a) (B : Certificate g b) :
    Step (a*b) (fun r => extVal (vec B.m r) L.p + a * excess B.m B.p r) := by
  rintro r ⟨i,j⟩ h
  have hv : ∀ k, |vec B.m r k| ≤ 1 := fun k => B.bound (block r k)
  have he := ext_step L.step hv i (vec_other B r i j false) (vec_other B r i j true)
    (vec_fair B r i j h)
  have hp := mul_le_mul_of_nonneg_left (B.step (block r i) j h) L.rate_nonneg
  dsimp only
  rw [excess_eq,excess_eq]
  simp only [vec, block_self] at he ⊢
  linarith

theorem wt_exact (z : Bool) (u : Option Bool) (hn : wt (sign z) u ≠ 0) :
    u = some z := by
  rcases u with _ | (_ | _) <;> cases z <;> norm_num [wt,sign] at *

theorem compose_done (L : Locator P a) (Q : Cuts g E) (B : Certificate g b)
    (r : Face (I × J)) (h : ∀ x y, (P.compose Q).cell (fill r x) = (P.compose Q).cell (fill r y)) :
    1 ≤ extVal (vec B.m r) L.p := by
  let x := fill r (fun _ => false)
  let u : Cube I := fun i => g (block x i)
  have hfixed (i : I) (hi : i ∈ P.keep u) (z : Cube J) :
      g (fill (block r i) z) = u i := by
    have he := h (fun _ => false) (fun t => z t.2)
    have hx : ∀ j ∈ Q.keep (block x i), block x i j = fill (block r i) z j := by
      intro j hj
      exact (P.compose Q).cell_agree _ _ he (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
    exact (Q.stable _ _ hx).2.symm
  have hm (i : I) (hi : i ∈ P.keep u) : vec B.m r i = sign (u i) := by
    rw [vec, ← B.mean,condAvg]
    simp only [hfixed i hi,avg_const]
  rw [← extVal_const (vec B.m r) 1]
  unfold extVal
  apply sum_le_sum
  intro s _
  by_cases hz : mass (vec B.m r) s = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg (fun k => B.bound (block r k)) s)
  apply L.done
  have agree (y : Cube I) : P.cell u = P.cell (fill s y) := by
    apply (P.cell_eq u (fill s y) ?_).1
    intro i z he
    by_cases hi : i ∈ P.keep u
    · have hw : wt (vec B.m r i) (s i) ≠ 0 :=
        fun heq => hz (prod_eq_zero (mem_univ i) heq)
      rw [hm i hi] at hw
      simp [fill, wt_exact (u i) (s i) hw, P.cell_mem u i z he]
    · simp [Cuts.cell,hi] at he
  intro y z
  exact (agree y).symm.trans (agree z)

/-- A multi-valued outer problem and a Boolean inner problem.
A raw query may occur anywhere in the full product at every step. -/
def Locator.compose (L : Locator P a) (Q : Cuts g E) (B : Certificate g b) :
    Locator (P.compose Q) (a*b) where
  p r := extVal (vec B.m r) L.p + a * excess B.m B.p r
  rate_nonneg := mul_nonneg L.rate_nonneg B.rate_nonneg
  start := by
    have h : vec B.m (blank : Face (I × J)) = fun i => center (blank i) := by
      funext i; exact B.m_blank
    have e : excess B.m B.p (blank : Face (I × J)) = 0 := by
      change (∑ _ : I, (B.p blank - |B.m blank|)) = 0
      simp [B.p_blank,B.m_blank]
    rw [h,extVal_point,L.start,e]
    ring
  nonneg r :=
    add_nonneg (extVal_nonneg (fun i => B.bound (block r i)) L.nonneg)
      (mul_nonneg L.rate_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (B.dom _)))
  step := product_step L B
  done r h := (compose_done L Q B r h).trans (le_add_of_nonneg_right
    (mul_nonneg L.rate_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (B.dom _))))

def fixed (r : Face I) : Finset I := univ.filter fun i => (r i).isSome

omit [DecidableEq I] in
@[simp] theorem fixed_iff (r : Face I) (i : I) : i ∈ fixed r ↔ (r i).isSome := by
  simp [fixed]

theorem fixed_insert (r : Face I) (i : I) (z : Bool) :
    fixed (update r i (some z)) = insert i (fixed r) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem fixed_card (r : Face I) (i : I) (hi : r i = none) (z : Bool) :
    (fixed (update r i (some z))).card = (fixed r).card + 1 := by
  rw [fixed_insert,card_insert_of_notMem]
  simp [hi]

theorem Cuts.force_mem (P : Cuts f D) (r : Face I)
    (h : ∀ x y, P.cell (fill r x) = P.cell (fill r y))
    (x : Cube I) : P.keep (fill r x) ⊆ fixed r := by
  intro i hi
  cases he : r i with
  | some b => simp [he]
  | none =>
    have h1 := P.cell_agree _ _ (h x (fun _ => true)) i hi
    have h2 := P.cell_agree _ _ (h x (fun _ => false)) i hi
    have := h1.symm.trans h2
    simp [fill,he] at this

end Hypercube
