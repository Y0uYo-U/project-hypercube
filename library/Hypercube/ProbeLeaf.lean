import Hypercube.Selector

namespace Hypercube.Probe

def answer (x a b z : Bool) := (a && b) || (z && if x then b else a)
def possible (p : ℚ) (v : Bool) := if v then 0 < p else p < 1
def same (x : Option Bool) (a b z : ℚ) (v : Bool) :=
  ∀ i j k l : Bool, x.getD i = i →
    possible a j → possible b k → possible z l → answer i j k l = v

variable {L u a b z : ℚ}

theorem any (p : ℚ) : ∃ b, possible p b := by
  by_cases h : 0 < p
  · exact ⟨true,h⟩
  · exact ⟨false,show p < 1 by linarith⟩

theorem pair_zero_l (L x : ℚ) (hx : 0 ≤ x) : L * pair 0 x = 0 := by
  simp [pair,min_eq_left hx]

theorem pair_zero_r (L x : ℚ) (hx : 0 ≤ x) : L * pair x 0 = 0 := by
  rw [pair_comm]; exact pair_zero_l _ _ hx

theorem known_zero (L : ℚ) (ha : State u a) (hb : State u b) (hz : State u z)
    (v : Bool) (h : ∀ j k l : Bool, possible a j → possible b k → possible z l →
      (j && (k || l)) = v) :
    known L a b z = 0 := by
  obtain ⟨j,hj⟩ := any a
  obtain ⟨k,hk⟩ := any b
  obtain ⟨l,hl⟩ := any z
  unfold known
  cases v
  · rcases ha.low.eq_or_lt with he|he
    · rw [← he]
      exact pair_zero_l _ _ (hz.low.trans (either_ge hb.low hz.high))
    have b0 : b = 0 := by
      refine le_antisymm (le_of_not_gt fun h0 => ?_) hb.low
      have := h true true l he h0 hl
      contradiction
    have z0 : z = 0 := by
      refine le_antisymm (le_of_not_gt fun h0 => ?_) hz.low
      have := h true k true he hk h0
      cases k <;> contradiction
    rw [b0,z0,show either 0 0 = 0 by simp [either]]
    exact pair_zero_r _ _ ha.low
  · have a1 : a = 1 := by
      refine le_antisymm ha.high (le_of_not_gt fun h0 => ?_)
      have := h false k l h0 hk hl
      contradiction
    have f1 : either b z = 1 := by
      rcases hb.high.eq_or_lt with h1|h1
      · simp [either,h1]
      rcases hz.high.eq_or_lt with h2|h2
      · simp [either,h2]
      have := h j false false hj h1 h2
      cases j <;> contradiction
    simp [a1,f1,pair]

theorem ans_false (j k l : Bool) : answer false j k l = (j && (k || l)) := by
  cases j <;> cases k <;> cases l <;> rfl
theorem ans_true (j k l : Bool) : answer true j k l = (k && (j || l)) := by
  cases j <;> cases k <;> cases l <;> rfl

theorem price_leaf (h : Params L u) (ha : State u a) (hb : State u b) (hz : State u z)
    (x : Option Bool) (v : Bool) (hs : same x a b z v) :
    price L u x a b z = 0 := by
  have h0 (hx : x.getD false = false) : known L a b z = 0 :=
    known_zero L ha hb hz v (fun j k l hj hk hl =>
      (ans_false j k l).symm.trans (hs false j k l hx hj hk hl))
  have h1 (hx : x.getD true = true) : known L b a z = 0 :=
    known_zero L hb ha hz v (fun k j l hk hj hl =>
      (ans_true j k l).symm.trans (hs true j k l hx hj hk hl))
  rcases x with _|(_|_)
  · have nn : ¬ special u a b z := by
      rintro ⟨hzu,ha1,hb1,h2⟩
      have hp : 0 < z := by linarith [h.lo]
      rcases h2 with hp'|hp'
      · have e := (hs false true false true rfl hp' hb1 hp).trans
          (hs true true false true rfl hp' hb1 hp).symm
        contradiction
      · have e := (hs false false true true rfl ha1 hp' hp).trans
          (hs true false true true rfl ha1 hp' hp).symm
        contradiction
    simp [price,h0 rfl,h1 rfl,bonus,nn]
  · exact h0 rfl
  · exact h1 rfl

abbrev Args (K : Type) := Unit ⊕ (K ⊕ (K ⊕ K))

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
noncomputable def tester (x : Cube (Args (I × J))) : Bool :=
  let s := x ∘ Sum.inr
  let w := s ∘ Sum.inr
  answer (x (Sum.inl ())) (pool (s ∘ Sum.inl)) (pool (w ∘ Sum.inl)) (pool (w ∘ Sum.inr))

noncomputable def residual (L u : ℚ) (r : Face (Args (I × J))) : ℚ :=
  let s := r ∘ Sum.inr
  let w := s ∘ Sum.inr
  let r0 := s ∘ Sum.inl
  let r1 := w ∘ Sum.inl
  let r2 := w ∘ Sum.inr
  price L u (r (Sum.inl ())) (prob r0) (prob r1) (prob r2) - sunk r0 - sunk r1 - sunk r2

theorem realize (r : Face (I × J)) (v : Bool) (h : possible (prob r) v) :
    ∃ x, pool (fill r x) = v := by
  cases v
  · exact can_false _ h
  · exact can_true _ h

theorem residual_leaf (L : ℚ) (h : Params L (1-Disjoin.zeroProb (Fintype.card I)))
    (r : Face (Args (I × J))) (v : Bool) (hv : ∀ x, tester (fill r x) = v) :
    residual L (1-Disjoin.zeroProb (Fintype.card I)) r ≤ 0 := by
  let s := r ∘ Sum.inr
  let w := s ∘ Sum.inr
  let r0 := s ∘ Sum.inl
  let r1 := w ∘ Sum.inl
  let r2 := w ∘ Sum.inr
  have he : same (r (Sum.inl ())) (prob r0) (prob r1) (prob r2) v := by
    intro i j k l hi hj hk hl
    obtain ⟨x,hx⟩ := realize _ _ hj
    obtain ⟨y,hy⟩ := realize _ _ hk
    obtain ⟨z,hz⟩ := realize _ _ hl
    rw [← hx,← hy,← hz]
    have ht := hv (Sum.elim (fun _ => i) (Sum.elim x (Sum.elim y z)))
    change answer ((r (Sum.inl ())).getD i) (pool (fill r0 x))
      (pool (fill r1 y)) (pool (fill r2 z)) = v at ht
    rwa [hi] at ht
  have hz := price_leaf h (state_pool r0) (state_pool r1) (state_pool r2) _ _ he
  change price L _ (r (Sum.inl ())) (prob r0) (prob r1) (prob r2) -
    sunk r0 - sunk r1 - sunk r2 ≤ 0
  rw [hz]; linarith [sunk_pos r0,sunk_pos r1,sunk_pos r2]

end Hypercube.Probe
