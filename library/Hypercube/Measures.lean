import Hypercube.Count
import Hypercube.ReadWord

/-! The two original exact measures. Cover allows variable cell width. -/
namespace Hypercube
open Finset Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {f : Cube I → Bool} {g : Cube J → Bool} {d e : ℕ}

structure Cover (f : Cube I → Bool) where
  atInput : Cube I → Face I
  contains : ∀ x, Mem (atInput x) x
  constant : ∀ x y, Mem (atInput x) y → atInput x = atInput y ∧ f x = f y

/-- The width may vary according to the input. A face of width k occurs
with probability 2^(-k), because it includes exactly 2^(N-k) inputs. -/
def scCost (U : Cover f) := avg fun x => (width (U.atInput x) : ℚ)

def IsSC (f : Cube I → Bool) (v : ℚ) : Prop :=
  (∃ U : Cover f, scCost U = v) ∧ (∀ U : Cover f, v ≤ scCost U)

def IsA (f : Cube I → Bool) (v : ℚ) : Prop :=
  (∃ t : Tree I Bool, t.eval = f ∧ cost t = v) ∧
  (∀ t : Tree I Bool, t.eval = f → v ≤ cost t)

/-- No face of smaller codimension is monochromatic, even if it is
not part of any proposed partition. -/
def MinWidth (f : Cube I → Bool) (d : ℕ) : Prop :=
  ∀ r : Face I, (∀ x y, f (fill r x) = f (fill r y)) → d ≤ width r

omit [Fintype I] [DecidableEq I] in
theorem mem_fill (r : Face I) (x : Cube I) : Mem r (fill r x) := by
  intro i b hb; simp [fill,hb]

def Cuts.cover (P : Cuts f d) : Cover f := ⟨P.cell,P.cell_mem,P.cell_eq⟩

theorem sc_exact (P : Cuts f d) (h : MinWidth f d) : IsSC f d := by
  constructor
  · refine ⟨P.cover,?_⟩
    have hd (x : Cube I) : width (P.cover.atInput x) = d :=
      P.partition.sameWidth _ (mem_image_of_mem P.cell (mem_univ x))
    simp [scCost,hd]
  · intro U
    rw [← avg_const (X := Cube I) (d : ℚ)]
    apply avg_mono
    intro x
    have hf (y : Cube I) := (U.constant x _ (mem_fill (U.atInput x) y)).2
    exact_mod_cast h (U.atInput x) (fun y z => (hf y).symm.trans (hf z))

def factored (r : Face (I × J)) (g : Cube J → Bool) (i : I) : Option Bool :=
  if ∀ z, g (fill (block r i) z) = g (fill (block r i) (fun _ => false))
  then some (g (fill (block r i) (fun _ => false))) else none

omit [Fintype I] [DecidableEq I] in
theorem factored_realize (r : Face (I × J)) (g : Cube J → Bool) (i : I) (v : Bool) :
    ∃ y, g (fill (block r i) y) = (factored r g i).getD v := by
  unfold factored
  split
  · exact ⟨fun _ => false,rfl⟩
  · rename_i hn
    push Not at hn
    obtain ⟨z,hz⟩ := hn
    simp only [Option.getD_none]
    by_cases h : g (fill (block r i) (fun _ => false)) = v
    · exact ⟨_,h⟩
    · refine ⟨z,?_⟩
      revert hz h
      generalize g (fill (block r i) z) = c
      generalize g (fill (block r i) (fun _ => false)) = u
      cases c <;> cases u <;> cases v <;> decide

omit [Fintype I] [DecidableEq I] in
theorem lift_outer (r : Face (I × J)) (g : Cube J → Bool) (x : Cube I) :
    ∃ z : Cube (I × J), (fun i => g (block (fill r z) i)) = fill (fun i => factored r g i) x := by
  let h := fun i => factored_realize r g i (x i)
  exact ⟨fun p => Classical.choose (h p.1) p.2,funext fun i => Classical.choose_spec (h i)⟩

theorem width_blocks (r : Face (I × J)) :
    width r = ∑ i, width (block r i) := by
  have he : fixed r = joined univ (fun i => fixed (block r i)) := by
    ext ⟨i,j⟩
    simp [block]
  change (fixed r).card = ∑ i, (fixed (block r i)).card
  rw [he,joined,card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro i _ j _ h
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hi hj
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨y,_,hy⟩ := mem_image.mp hj
    exact h ((Prod.mk.inj (hx.trans hy.symm)).1)

theorem MinWidth.compose (hf : MinWidth f d) (hg : MinWidth g e) :
    MinWidth (comp f g) (d*e) := by
  intro r h
  let u : Face I := fun i => factored r g i
  have hu : d ≤ width u := by
    apply hf
    intro x y
    obtain ⟨a,ha⟩ := lift_outer r g x
    obtain ⟨b,hb⟩ := lift_outer r g y
    change f (fill (fun i => factored r g i) x) = f (fill (fun i => factored r g i) y)
    rw [← ha,← hb]
    exact h a b
  rw [width_blocks]
  apply (Nat.mul_le_mul_right e hu).trans
  change (fixed u).card * e ≤ _
  rw [show (fixed u).card * e = ∑ _ ∈ fixed u, e by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (fixed u))
    (fun i _ _ => Nat.zero_le (width (block r i))))
  apply sum_le_sum
  intro i hi
  have hi' := (fixed_iff u i).mp hi
  unfold u factored at hi'
  split at hi'
  · rename_i he
    exact hg _ (fun x y => (he x).trans (he y).symm)
  · contradiction

omit [DecidableEq I] in
theorem MinWidth.renameBy (hf : MinWidth f d) (e : I ≃ J) : MinWidth (rename e f) d := by
  intro r h
  have hw : width (r ∘ e) = width r := by
    have he : (fixed (r ∘ e)).image e = fixed r := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (fixed_iff _ _).mpr ((fixed_iff (r ∘ e) i).mp hi)
      · intro hj
        exact mem_image.mpr ⟨e.symm j,by simp_all only [fixed_iff,Function.comp_apply,
          e.apply_symm_apply],e.apply_symm_apply _⟩
    exact (card_image_of_injective _ e.injective).symm.trans (congrArg Finset.card he)
  rw [← hw]
  apply hf
  intro x y
  have he (z : Cube I) : fill r (z ∘ e.symm) ∘ e = fill (r ∘ e) z := by
    funext i; simp [fill]
  simpa only [rename,he] using h (x ∘ e.symm) (y ∘ e.symm)

end Hypercube
