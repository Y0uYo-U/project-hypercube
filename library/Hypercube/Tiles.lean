import Hypercube.VariableCut

namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {f : Cube I → Bool} {F : Cube (I × J) → Bool}

def exits (r : Face I) (y : Cube I) : ℚ := if y ∈ fiber r then 0 else 1

theorem exits_eq (r : Face I) (y : Cube I) (h : Mem r y) : exits r y = 0 :=
  if_pos ((fiber_iff ..).mpr h)

theorem exits_ne (r : Face I) (y : Cube I) (h : ¬Mem r y) : exits r y = 1 :=
  if_neg (mt (fiber_iff ..).mp h)

theorem Cover.exits_symm (P : Cover f) (x y : Cube I) :
    exits (P.atInput x) y = exits (P.atInput y) x := by
  by_cases h : P.atInput x = P.atInput y
  · rw [exits_eq _ _ (by rw [h]; exact P.contains y),
      exits_eq _ _ (by rw [← h]; exact P.contains x)]
  · rw [exits_ne _ _ (fun hm => h (P.constant x y hm).1),
      exits_ne _ _ (fun hm => h (P.constant y x hm).1.symm)]

omit [DecidableEq I] in
theorem width_zero_iff (r : Face I) : width r = 0 ↔ r = blank := by
  change (fixed r).card = 0 ↔ _
  rw [Finset.card_eq_zero]
  constructor
  · intro he
    funext i
    have hi : i ∉ fixed r := by rw [he]; simp
    cases h : r i
    · rfl
    · simp [h] at hi
  · rintro rfl; exact fixed_blank

theorem Cover.nontrivial (P : Cover f) :
    (∀ x y, exits (P.atInput x) y = 0) ∨ 1 ≤ scCost P := by
  by_cases h : ∃ x, P.atInput x = blank
  · obtain ⟨x,hx⟩ := h
    left
    intro y z
    have he := (P.constant x y (by rw [hx]; simp [Mem,blank])).1
    rw [← he,hx]; exact exits_eq _ _ (by simp [Mem,blank])
  · right
    rw [scCost,← avg_const (X := Cube I) (1:ℚ)]
    exact avg_mono fun x => by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (mt (width_zero_iff _).mp (show P.atInput x ≠ blank from fun hx => h ⟨x,hx⟩)))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem mem_blocks (r : Face (I × J)) (x : I → Cube J) :
    Mem r (uncurry x) ↔ ∀ i, Mem (block r i) (x i) := by
  constructor
  · exact fun h i j b he => h (i,j) b he
  · rintro h ⟨i,j⟩ b he
    exact h i j b he

omit [Fintype I] [Fintype J] [DecidableEq J] in
def Cover.slice (P : Cover F) (x : I → Cube J) (i : I) :
    Cover (fun _ : Cube J => false) where
  atInput z := block (P.atInput (uncurry (update x i z))) i
  contains z := by
    have hm := (mem_blocks _ (update x i z)).mp (P.contains _) i
    simpa only [update_self] using hm
  constant z w h := by
    refine ⟨?_,rfl⟩
    apply congrArg (fun r => block r i)
    refine (P.constant _ _ ((mem_blocks ..).mpr ?_)).1
    intro j
    by_cases hj : j = i
    · subst j; rw [update_self]; exact h
    · rw [update_of_ne hj]
      have hm := (mem_blocks _ (update x i z)).mp (P.contains _) j
      rwa [update_of_ne hj] at hm

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem Cover.slice_self (P : Cover F) (x : I → Cube J) (i : I) :
    (P.slice x i).atInput (x i) = block (P.atInput (uncurry x)) i := by
  simp only [slice,update_eq_self]

theorem Cover.slice_cost (P : Cover F) :
    scCost P = ∑ i, avg (fun x : I → Cube J => scCost (P.slice x i)) := by
  let e : (I → Cube J) ≃ Cube (I × J) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [scCost,← avg_equiv e]
  simp only [width_blocks,Nat.cast_sum]
  rw [VariableCut.sum_avg (fun i x => (width (block (P.atInput (e x)) i) : ℚ))]
  apply sum_congr rfl
  intro i _
  rw [resample_avg i]; rfl

end Hypercube
