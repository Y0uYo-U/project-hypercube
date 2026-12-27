import Hypercube.Reserve

/-! Pairwise recovery of a uniform output through translations on two
unobserved tails. No probability or computational assumption. -/
namespace Hypercube.Renew
open Function Finset

variable {I H T Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Nonempty H] [AddCommGroup T] [Fintype T]
  [AddCommGroup Z] [Fintype Z] [DecidableEq Z]
  {f : (I → H) → Y} (P : VariableCut f)

def used (x : I → H) : Finset (I ⊕ Bool) :=
  (P.keep x).image Sum.inl ∪ univ.image Sum.inr

omit [Fintype I] [Fintype H] [DecidableEq H] [Nonempty H] in
@[simp] theorem mem_left (x : I → H) (i : I) :
    Sum.inl i ∈ used P x ↔ i ∈ P.keep x := by simp [used]

omit [Fintype I] [Fintype H] [DecidableEq H] [Nonempty H] in
@[simp] theorem mem_extra (x : I → H) (b : Bool) :
    Sum.inr b ∈ used P x := by simp [used]

structure Code (I T Z : Type) [AddCommGroup T] [AddCommGroup Z] where
  L : I ⊕ Bool → T →+ Z
  masks : ∀ z, ∃ u v, L (.inr false) u + L (.inr true) v = z
  distinct : ∀ i j, i ≠ j → ∀ z, ∃ u v, L (.inl i) u + L (.inl j) v = z

variable (C : Code I T Z)

def total (S : Finset (I ⊕ Bool)) (t : I ⊕ Bool → T) : Z := ∑ i ∈ S, C.L i (t i)

def output (x : Args I H T) := total C (used P (takeHeads x)) fun i => (x i).2

def partition : VariableCut (output (T := T) P C) where
  keep x := used P (takeHeads x)
  stable x y h := by
    have he : P.keep (takeHeads x) = P.keep (takeHeads y) :=
      (P.stable _ _ fun i hi => congrArg Prod.fst (h (.inl i) ((mem_left ..).mpr hi))).1
    have hs : used P (takeHeads x) = used P (takeHeads y) := by rw [used,used,he]
    refine ⟨hs,?_⟩
    rw [output,output,← hs]
    exact sum_congr rfl fun i hi => by simp only [h i hi]

omit [Fintype I] [Fintype H] [DecidableEq H] [Nonempty H] [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem two (S : Finset (I ⊕ Bool)) (r : Obs I H T)
    (i j : I ⊕ Bool) (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j)
    (hr : r i = none) (hs : r j = none) (u v : T) :
    ∃ d : I ⊕ Bool → T, (∀ k, r k ≠ none → d k = 0) ∧
      total C S d = C.L i u + C.L j v := by
  let d := fun k => if k = i then u else if k = j then v else 0
  refine ⟨d,?_,?_⟩
  · intro k hk
    have ha : k ≠ i := by rintro rfl; contradiction
    have hb : k ≠ j := by rintro rfl; contradiction
    simp [d,ha,hb]
  have he (k) : C.L k (d k) =
      (if k = i then C.L i u else 0) + (if k = j then C.L j v else 0) := by
    by_cases ha : k = i
    · subst k; simp [d,hn]
    by_cases hb : k = j
    · subst k; simp [d,ha]
    simp [d,ha,hb]
  simp only [total,he,sum_add_distrib]
  simp [hi,hj]

omit [Fintype I] [Fintype H] [Nonempty H] [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem move (r : Obs I H T) (h : I ⊕ Bool → H) (w : I ⊕ Bool → T)
    (hs : signal P r (Veil.view r (pair h w)) = false) (z : Z) :
    ∃ d : I ⊕ Bool → T, (∀ k, r k ≠ none → d k = 0) ∧
      total C (used P (takeHeads (Veil.view r (pair h w)))) d = z := by
  cases hp : paid r with
  | false =>
    obtain ⟨u,v,he⟩ := C.masks z
    rw [paid,Bool.or_eq_false_iff] at hp
    rw [← he]
    apply two C _ _ _ _ (mem_extra ..) (mem_extra ..) (by simp)
    · simpa using hp.1
    simpa using hp.2
  | true =>
    have hcard : 1 < (Veil.left P (given r) (takeHeads (Veil.view r (pair h w)))).card := by
      simpa [signal,hp] using hs
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hcard
    obtain ⟨u,v,he⟩ := C.distinct i j ne z
    rw [← he]
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    apply two C _ _ _ _ ((mem_left ..).mpr hi) ((mem_left ..).mpr hj) (by simpa)
    · simpa [given] using hr
    simpa [given] using hs

omit [Fintype I] [Fintype H] [DecidableEq H] [Nonempty H] [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem translates (r : Obs I H T) (h : I ⊕ Bool → H) (t d : I ⊕ Bool → T)
    (hd : ∀ i, r i ≠ none → d i = 0) (w : I ⊕ Bool → T) :
    output P C (Veil.view r (pair h (t+d))) =
      output P C (Veil.view r (pair h t)) +
        total C (used P (takeHeads (Veil.view r (pair h w)))) d := by
  have he (v : I ⊕ Bool → T) :
      takeHeads (Veil.view r (pair h v)) = Veil.view (given r) (h ∘ Sum.inl) :=
    projected r (pair h v)
  have hz (i : I ⊕ Bool) : (Veil.view r (pair h (t+d)) i).2 =
      (Veil.view r (pair h t) i).2 + d i := by
    cases hi : r i
    · simp [Veil.view,hi,pair]
    · simp [Veil.view,hi,hd i (by simp [hi])]
  simp only [output,total,he,hz,map_add,sum_add_distrib]

omit [DecidableEq Z] in
theorem even (F : Z → ℚ) (g : (I ⊕ Bool → T) → Z)
    (h : ∀ z, ∃ d, ∀ t, g (t+d) = g t + z) :
    avg (fun x => F (g x)) = avg F := by
  have he (z : Z) : avg (fun t => F (g t+z)) = avg (fun t => F (g t)) := by
    obtain ⟨d,hd⟩ := h z
    simp_rw [← hd]
    exact avg_equiv (Equiv.addRight d) (fun t => F (g t))
  have hz := (Law.fair (I ⊕ Bool → T)).swap_avg (fun z t => F (g t+z))
  have hu (t) : avg (fun z => F (g t+z)) = avg F :=
    avg_equiv (Equiv.addLeft (g t)) _
  simpa only [Law.E_fair,he,hu,avg_const] using hz

omit [Fintype H] [Nonempty H] [DecidableEq Z] in
theorem guarded : Guard P (output P C) := by
  intro r h hs F
  apply even F (fun t => output P C (Veil.view r (pair h t)))
  intro z
  obtain ⟨d,hd,he⟩ := move P C r h _ hs z
  refine ⟨d,fun t => ?_⟩
  exact (translates P C r h t d hd _).trans (congrArg (_ + ·) he)

end Hypercube.Renew
