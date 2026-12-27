import Hypercube.Dilute
namespace Hypercube.Dilute
open Function Finset
variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

def scope : Option (Finset I) → Finset (Bool ⊕ I)
  | none => (univ : Finset Bool).disjSum ∅
  | some S => ({true} : Finset Bool).disjSum S

omit [Fintype I] in
theorem scope_none : (scope (I := I) none).card = 2 := by simp [scope]
omit [Fintype I] [DecidableEq I] in
theorem scope_some (S : Finset I) : (scope (some S)).card = 1 + S.card := by simp [scope]

omit [Fintype I] [DecidableEq I] in
theorem match_inactive {x y : Cube (Bool ⊕ I)}
    (h : ∀ i ∈ scope none, x i = y i) : ∀ b, x (.inl b) = y (.inl b) :=
  fun b => h _ (inl_mem_disjSum.mpr (mem_univ b))

omit [Fintype I] [DecidableEq I] in
theorem match_active {x y : Cube (Bool ⊕ I)} {S : Finset I}
    (h : ∀ i ∈ scope (some S), x i = y i) :
    x (.inl true) = y (.inl true) ∧ ∀ i ∈ S, (x ∘ Sum.inr) i = (y ∘ Sum.inr) i :=
  ⟨h _ (inl_mem_disjSum.mpr (mem_singleton_self _)),
    fun _ hi => h _ (inr_mem_disjSum.mpr hi)⟩

theorem charge (F : Cube (Bool ⊕ I) → ℚ) (G : Cube I → ℚ)
    (h : ∀ x, F x = if x (.inl true) then 1+G (x ∘ Sum.inr) else 2) :
    avg F = (3+avg G)/2 := by
  rw [split]
  simp only [h,add,bits,Sum.elim_inl,Bool.false_eq_true,if_true,if_false,avg_const,avg_add]
  change (1 + avg G + (1 + avg G) + 2 + 2)/4 = _
  ring

def liftCut (P : VariableCut f) : VariableCut (step f) where
  keep x := if x (.inl true) then scope (some (P.keep (x ∘ Sum.inr))) else scope none
  stable x y h := by
    cases hx : x (.inl true) with
    | true =>
      rw [if_pos hx] at h
      obtain ⟨he,hp⟩ := match_active h
      obtain ⟨hs,hf⟩ := P.stable _ _ hp
      simp [step,← he,hx,hs,hf]
    | false =>
      simp only [hx,Bool.false_eq_true,if_false] at h
      have he := match_inactive h
      simp [step,← he,hx]

theorem cut_price (P : VariableCut f) : (liftCut P).size = (3+P.size)/2 := by
  unfold VariableCut.size
  apply charge
  intro x
  cases h : x (.inl true) <;> simp [liftCut,h,scope_some,scope_none]

def child (L : Local f) (x : Cube (Bool ⊕ I)) : Law (Option (Finset I)) where
  p
    | none => if x (.inl true) then 0 else 1
    | some S => if x (.inl true) then (L.dist (x ∘ Sum.inr)).p S else 0
  nn s := by
    cases s <;> cases h : x (.inl true) <;> simp [Law.nn]
  one := by
    rw [Fintype.sum_option]
    cases x (.inl true) <;> simp [Law.one]

def liftLocal (L : Local f) : Local (step f) :=
  Local.realize (child L) scope (by
    intro x y s h
    cases s with
    | none =>
      have he := match_inactive h
      cases hx : x (.inl true) <;> simp [child,step,← he,hx]
    | some S =>
      obtain ⟨he,hp⟩ := match_active h
      have hw := L.locality _ _ _ hp
      cases hx : x (.inl true) <;> simp [child,step,← he,hx,hw]
      intro hn
      exact L.witness _ _ _ hp (hw ▸ hn))

theorem local_price (L : Local f) : (liftLocal L).size = (3+L.size)/2 := by
  unfold Local.size
  apply charge
  intro x
  rw [liftLocal,Local.realize_load,Law.E,Fintype.sum_option]
  cases hx : x (.inl true) <;>
    simp [child,hx,scope_some,scope_none,mul_add,sum_add_distrib,Law.one,Local.load,Law.E]

end Hypercube.Dilute
