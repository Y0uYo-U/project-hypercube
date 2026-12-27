import Hypercube.Measures

/-! An explicit construction of decision trees, to complement lower
bounds. The input to the bottom tree is fresh at each outer query. -/
namespace Hypercube
open Finset Function
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem avg_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : α → ℚ) : avg (fun z => g (e.symm z)) = avg g :=
  avg_equiv e.symm g

namespace Tree
variable {O P : Type}

def useBit (i : I) : Tree I Bool := .ask i (.leaf false) (.leaf true)

def mapCoord (e : I → J) : Tree I O → Tree J O
  | .leaf b => .leaf b
  | .ask i l r => .ask (e i) (l.mapCoord e) (r.mapCoord e)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem eval_map (e : I → J) (t : Tree I O) (x : Cube J) :
    (t.mapCoord e).eval x = t.eval (x ∘ e) := by
  induction t <;> simp_all [mapCoord,eval]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem queries_map (e : I → J) (t : Tree I O) (x : Cube J) :
    (t.mapCoord e).queries x = t.queries (x ∘ e) := by
  induction t <;> simp_all [mapCoord,queries]

theorem cost_map (e : I ≃ J) (t : Tree I O) : cost (t.mapCoord e) = cost t := by
  let a : Cube J ≃ Cube I := ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
    fun x => by funext i; simp,fun y => by funext i; simp⟩
  simp only [cost,queries_map]
  exact avg_equiv a (fun x => t.queries x)

def bind (t : Tree I O) (k : O → Tree I P) : Tree I P :=
  match t with
  | .leaf b => k b
  | .ask i l r => .ask i (l.bind k) (r.bind k)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem eval_bind (t : Tree I O) (k : O → Tree I P) (x : Cube I) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf o => rfl
  | ask i l r hl hr => cases hi : x i <;> simp [bind,eval,hi,hl,hr]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem queries_bind (t : Tree I O) (k : O → Tree I P) (x : Cube I) :
    (t.bind k).queries x = t.queries x + (k (t.eval x)).queries x := by
  induction t with
  | leaf o => simp [bind,eval,queries]
  | ask i l r hl hr => cases hi : x i <;> simp [bind,eval,queries,hi,hl,hr,add_assoc]

def plug (t : Tree I O) (u : Tree J Bool) : Tree (I × J) O :=
  match t with
  | .leaf b => .leaf b
  | .ask i l r => (u.mapCoord (fun j => (i,j))).bind
      (fun b => if b then r.plug u else l.plug u)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem eval_plug (t : Tree I O) (u : Tree J Bool) (x : Cube (I × J)) :
    (t.plug u).eval x = t.eval (fun i => u.eval (block x i)) := by
  induction t with
  | leaf o => rfl
  | ask i l r hl hr =>
    simp only [plug,eval_bind,eval_map,eval]
    change (if u.eval (block x i) then r.plug u else l.plug u).eval x = _
    split <;> assumption

def avoids (i : I) : Tree I O → Prop
  | .leaf _ => True
  | .ask j l r => i ≠ j ∧ l.avoids i ∧ r.avoids i

def once : Tree I O → Prop
  | .leaf _ => True
  | .ask i l r => l.avoids i ∧ r.avoids i ∧ l.once ∧ r.once

def expLen : Tree I O → ℚ
  | .leaf _ => 0
  | .ask _ l r => 1 + (l.expLen+r.expLen)/2

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem same_queries (t : Tree I O) (u : Tree J Bool)
    (x y : Cube (I × J)) (i : I) (h : t.avoids i) (he : ∀ k, i ≠ k → block x k = block y k) :
    (t.plug u).queries x = (t.plug u).queries y := by
  induction t with
  | leaf _ => rfl
  | ask j l r hl hr =>
    rw [avoids] at h
    simp only [plug,queries_bind,eval_map,queries_map]
    change u.queries (block x j) +
      (if u.eval (block x j) then r.plug u else l.plug u).queries x = u.queries (block y j) +
      (if u.eval (block y j) then r.plug u else l.plug u).queries y
    rw [he j h.1]
    split
    · rw [hr h.2.2]
    · rw [hl h.2.1]

end Tree

theorem avg_if_fair {X : Type} [Fintype X] [Nonempty X] (f : X → Bool)
    (hf : avg (fun x => sign (f x)) = 0) (a b : ℚ) :
    avg (fun x => if f x then b else a) = (a+b)/2 := by
  have he (x : X) : (if f x then b else a) = (a+b)/2 + ((b-a)/2)*sign (f x) := by
    cases f x <;> simp [sign] <;> ring
  simp only [he,avg_add,avg_const,avg_scale,hf,mul_zero,add_zero]

theorem avg_blocks (G : Cube (I × J) → ℚ) (i : I) :
    avg G = avg (fun x => avg (fun z => G (uncurry (update (curry x) i z)))) := by
  let e : (I → Cube J) ≃ Cube (I × J) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [← avg_equiv e G]
  exact (resample_avg i (fun x => G (uncurry x))).trans
    (avg_equiv e (fun x => avg (fun z => G (uncurry (update (curry x) i z)))))

open Tree

theorem cost_plug (t : Tree I Bool) (u : Tree J Bool)
    (hf : avg (fun y => sign (u.eval y)) = 0) (ht : t.once) :
    cost (t.plug u) = t.expLen * cost u := by
  induction t with
  | leaf b => simp [cost,plug,queries,expLen]
  | ask i l r hl hr =>
    rw [once] at ht
    let G := fun x => ((Tree.ask i l r).plug u).queries x
    have hx (x : Cube (I × J)) (z : Cube J) :
        G (uncurry (update (curry x) i z)) = u.queries z +
          if u.eval z then (r.plug u).queries x else (l.plug u).queries x := by
      let w := uncurry (update (curry x) i z)
      have he : ∀ k, i ≠ k → block w k = block x k := by
        intro k hk; funext j; simp [block,w,Ne.symm hk]
      have hw : w ∘ (fun j => (i,j)) = z := by funext j; simp [w,uncurry]
      change ((Tree.ask i l r).plug u).queries w = _
      simp only [plug,queries_bind,queries_map,eval_map,hw]
      split
      · rw [r.same_queries u w x i ht.2.1 he]
      · rw [l.same_queries u w x i ht.1 he]
    have inner (x : Cube (I × J)) :
        avg (fun z => (G (uncurry (update (curry x) i z)) : ℚ)) =
          cost u + (1/2)*(((l.plug u).queries x : ℚ) + (r.plug u).queries x) := by
      simp only [hx,Nat.cast_add,Nat.cast_ite,avg_add,avg_if_fair u.eval hf]
      unfold cost; ring
    change avg (fun x => (G x : ℚ)) = _
    rw [avg_blocks _ i]
    simp only [inner,avg_add,avg_const,avg_scale]
    change cost u + _ * (cost (l.plug u) + cost (r.plug u)) = _
    rw [hl ht.2.2.1,hr ht.2.2.2,expLen]
    ring

end Hypercube
