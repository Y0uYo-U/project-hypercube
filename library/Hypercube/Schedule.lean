import Hypercube.Disjoin

/-! After an unsuccessful partial computation, the original input is reused.
Every repeated query is charged. No independence on this branch is assumed. -/
namespace Hypercube
open Function Finset Tree

namespace Tree
variable {I J : Type}

theorem flip_queries (t : Tree I Bool) (x : Cube I) :
    t.flip.queries x = t.queries x := by
  induction t <;> simp_all [flip,queries]

theorem scan_queries (t : Tree I Bool) (l : List I) (x : Cube I) :
    (t.scan l).queries x = l.length + t.queries x := by
  induction l with
  | nil => simp [scan]
  | cons j l ih => simp [scan,queries,flip_queries,ih]; omega

theorem mask_queries [Fintype J] (t : Tree I Bool) (x : Cube (I ⊕ J)) :
    (t.maskTree J).queries x = Fintype.card J + t.queries (x ∘ Sum.inl) := by
  simp [maskTree,scan_queries]

theorem or_queries (t u : Tree I Bool) (x : Cube I) :
    (t.orNext u).queries x = t.queries x + if t.eval x then 0 else u.queries x := by
  rw [orNext,queries_bind]
  cases t.eval x <;> rfl

end Tree

namespace Abstain
open Disjoin
variable {J K L : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

theorem avg_union (f : Cube (J ⊕ K) → ℚ) :
    avg f = avg (fun x => avg (fun y => f (Sum.elim x y))) :=
  fubini blank f

theorem fair_mask (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (b : Bool) :
    avg (fun z : Cube K => sign (xor b (xorAll z))) = 0 := by
  have he : avg (fun z : Cube K => sign (xorAll z)) = 0 := by
    apply xor_unseen blank
    obtain ⟨j⟩ := (inferInstance : Nonempty K)
    intro h
    have hh := (fixed_iff ..).mp (h (mem_univ j))
    contradiction
  simp only [sign_xor,avg_scale,he,mul_zero]

theorem mask_cost (K : Type) [Fintype K] [DecidableEq K] (t : Tree J Bool) :
    cost (t.maskTree K) = cost t + (Fintype.card K : ℚ) := by
  rw [cost,avg_union]
  change avg (fun x : Cube J => avg fun z : Cube K =>
    ((t.maskTree K).queries (Sum.elim x z) : ℚ)) = _
  simp only [mask_queries,Nat.cast_add]
  change avg (fun x : Cube J => avg fun _ : Cube K =>
    (Fintype.card K : ℚ) + (t.queries x : ℚ)) = _
  simp only [avg_const,avg_add]
  exact add_comm _ _

noncomputable def schedule (K : Type) [Fintype K] (t : Try J) (v : Tree J Bool)
    (u : Tree L Bool) : Tree ((J ⊕ K) ⊕ L) Bool :=
  (t.mapCoord (fun j => Sum.inl (Sum.inl j))).bind fun o =>
    match o with
    | some b => (((Tree.leaf b : Tree J Bool).maskTree K).mapCoord Sum.inl).orNext
        (u.mapCoord Sum.inr)
    | none => (u.mapCoord Sum.inr).orNext ((v.maskTree K).mapCoord Sum.inl)

omit [Fintype J] [DecidableEq J] [DecidableEq K] [Fintype L] [DecidableEq L] in
theorem schedule_correct (t : Try J) (v : Tree J Bool) (u : Tree L Bool)
    (ht : ok v.eval blank t) (x : Cube ((J ⊕ K) ⊕ L)) :
    (schedule K t v u).eval x =
      (masked v.eval (x ∘ Sum.inl) || u.eval (x ∘ Sum.inr)) := by
  rw [schedule,eval_bind,eval_map]
  cases h : t.eval (x ∘ (fun j => Sum.inl (Sum.inl j))) with
  | none => rw [or_eval,eval_map,eval_map,mask_eval,Bool.or_comm]
  | some b =>
    have hb := ht _ b h
    rw [or_eval,eval_map,eval_map,mask_eval,hb]
    rfl

omit [Fintype J] [DecidableEq J] [DecidableEq K] [Fintype L] [DecidableEq L] in
theorem work (t : Try J) (v : Tree J Bool) (u : Tree L Bool) (x : Cube J) (z : Cube K)
    (w : Cube L) :
    ((schedule K t v u).queries (Sum.elim (Sum.elim x z) w) : ℚ) = (t.queries x : ℚ) +
    match t.eval x with
    | some b => (Fintype.card K : ℚ) + if xor b (xorAll z) then 0 else (u.queries w : ℚ)
    | none => (u.queries w : ℚ) + ((Fintype.card K : ℚ) + v.queries x) *
        (if u.eval w then 0 else 1) := by
  rw [schedule,queries_bind,queries_map,eval_map,Nat.cast_add]
  congr 1
  rw [show (Sum.elim (Sum.elim x z) w ∘ fun j => Sum.inl (Sum.inl j)) = x from rfl]
  generalize ht : t.eval x = o
  cases o with
  | some b =>
    simp only [or_queries,queries_map,mask_queries,eval_map,mask_eval,Tree.queries,
      Nat.add_zero,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
    rfl
  | none =>
    simp only [or_queries,queries_map,mask_queries,eval_map,Nat.cast_add,Nat.cast_ite,
      Nat.cast_zero]
    change (u.queries w : ℚ) + (if u.eval w then 0 else (Fintype.card K : ℚ) + v.queries x) =
      (u.queries w : ℚ) + _ * _
    split <;> ring

theorem residual (u : Tree L Bool) (a : ℚ) :
    avg (fun w => (u.queries w : ℚ) + a * (if u.eval w then 0 else 1)) =
      cost u + a * failure u.eval := by rw [avg_add,avg_scale]; rfl

theorem success_work [Nonempty K] (u : Tree L Bool) (b : Bool) :
    avg (fun z : Cube K => avg (fun w : Cube L =>
      (Fintype.card K : ℚ) + if xor b (xorAll z) then 0 else (u.queries w : ℚ))) =
      (Fintype.card K : ℚ) + cost u/2 := by
  have he (z : Cube K) : avg (fun w : Cube L =>
      if xor b (xorAll z) then (0:ℚ) else (u.queries w : ℚ)) =
      if xor b (xorAll z) then 0 else cost u := by
    split <;> simp [cost]
  simp only [avg_add,avg_const,he]
  rw [avg_if_fair _ (fair_mask K b),add_zero]

end Abstain
end Hypercube
