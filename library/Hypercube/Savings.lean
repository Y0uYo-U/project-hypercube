import Hypercube.Schedule

namespace Hypercube.Abstain
open Function Finset Tree Disjoin

variable {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [Fintype J] [DecidableEq J] in
theorem local_cost [Nonempty K] (t : Try J) (v : Tree J Bool) (u : Tree L Bool) (x : Cube J) :
    avg (fun z : Cube K => avg (fun w : Cube L =>
      ((schedule K t v u).queries (Sum.elim (Sum.elim x z) w) : ℚ))) ≤
      (t.queries x : ℚ) + (cost u + failure u.eval * Fintype.card K) +
        (Fintype.card K + cost u/2 - cost u - failure u.eval * Fintype.card K) *
          (if (t.eval x).isSome then 1 else 0) +
        failure u.eval * v.queries x := by
  simp only [work]
  cases h : t.eval x with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false,mul_zero]
    rw [show (fun z : Cube K => avg (fun w : Cube L =>
          (t.queries x : ℚ) + ((u.queries w : ℚ) + ((Fintype.card K : ℚ) + v.queries x) *
            (if u.eval w then 0 else 1)))) =
        fun _ : Cube K => (t.queries x : ℚ) +
          (cost u + ((Fintype.card K : ℚ)+v.queries x)*failure u.eval) from by
            funext z; rw [avg_add,avg_const,residual]]
    rw [avg_const]
    exact le_of_eq (by ring)
  | some b =>
    have he : (fun z : Cube K => avg (fun w : Cube L => (t.queries x : ℚ) +
        ((Fintype.card K : ℚ) + if xor b (xorAll z) then 0 else (u.queries w : ℚ)))) =
        fun z : Cube K => (t.queries x : ℚ) + avg (fun w : Cube L =>
          (Fintype.card K : ℚ) + if xor b (xorAll z) then 0 else (u.queries w : ℚ)) := by
      funext z; rw [avg_add,avg_const]
    rw [he,avg_add,avg_const,success_work]
    simp only [Option.isSome_some,if_true,mul_one]
    have hf : 0 ≤ failure u.eval := by
      rw [← avg_const (X := Cube L) 0]
      apply avg_mono
      intro w
      split <;> norm_num
    linarith [mul_nonneg hf (Nat.cast_nonneg (α := ℚ) (v.queries x))]

theorem schedule_cost (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (t : Try J) (v : Tree J Bool) (u : Tree L Bool) :
    cost (schedule K t v u) ≤ cost t + (cost u + failure u.eval * Fintype.card K) +
      (Fintype.card K + cost u/2 - cost u - failure u.eval * Fintype.card K) * rate t +
      failure u.eval * cost v := by
  rw [cost,avg_union,avg_union]
  have he := avg_mono (local_cost (K := K) t v u)
  simp only [avg_add,avg_const,avg_scale] at he
  exact he

def regroup (I J : Type) : (J ⊕ (I × J)) ≃ ((Unit ⊕ I) × J) where
  toFun := Sum.elim (fun j => (.inl (),j)) (fun p => (.inr p.1,p.2))
  invFun := fun p => Sum.elim (fun _ => .inl p.2) (fun i => .inr (i,p.2)) p.1
  left_inv := by rintro (a|⟨b,c⟩) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem or_sum (f : Cube J → Bool) (x : Cube ((Unit ⊕ I) × J)) :
    comp disj f x =
    (f (x ∘ (regroup I J) ∘ Sum.inl) || comp disj f (x ∘ (regroup I J) ∘ Sum.inr)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [comp,disj,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨(_|i),h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,h⟩
  · rintro (h|⟨i,h⟩)
    · exact ⟨.inl (),h⟩
    · exact ⟨.inr i,h⟩

theorem witness (I K : Type) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Nonempty K]
    (t : Try J) (v : Tree J Bool) (ht : ok v.eval blank t) :
    ∃ T : Tree ((Unit ⊕ I) × (J ⊕ K)) Bool, T.eval = comp disj (masked v.eval) ∧
      cost T ≤ (2 - zeroProb (Fintype.card I)) * (cost v + Fintype.card K) +
        (cost t - (1-zeroProb (Fintype.card I)) * (cost v * rate t)) := by
  let u := (solve I).plug (v.maskTree K)
  have hf : avg (fun x => sign ((v.maskTree K).eval x)) = 0 := by
    simp only [mask_eval]; exact masked_fair v.eval
  have hu : cost u = 2*(1-zeroProb (Fintype.card I)) * (cost v+Fintype.card K) := by
    unfold u
    rw [cost_plug _ _ hf (clean I),Disjoin.length,mask_cost]
  have he : u.eval = comp disj (masked v.eval) := by
    funext x
    unfold u
    rw [eval_plug,Disjoin.solves]
    simp only [mask_eval,comp]
  have hp : failure u.eval = zeroProb (Fintype.card I) := by
    rw [he]; exact failure_comp I (masked_fair _)
  refine ⟨(schedule K t v u).mapCoord (regroup I _),?_,?_⟩
  · funext x
    rw [eval_map,schedule_correct _ _ _ ht,he,or_sum]
    rfl
  · rw [cost_map]
    apply (schedule_cost _ _ _ _).trans
    rw [hu,hp]
    exact le_of_eq (by ring)

end Hypercube.Abstain
