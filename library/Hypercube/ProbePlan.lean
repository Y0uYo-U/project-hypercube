import Hypercube.ProbeTree

namespace Hypercube.Probe
open Tree
variable {K D P : Type}

/-- Guess false. Success on the first pool resolves the second pool.
On failure, resolve the selector before paying for the second pool. -/
def start (v a b z : Tree K Bool) : Tree K Bool :=
  a.bind fun i =>
    if i then b.bind fun j =>
      if j then .leaf true else v.bind fun x => if x then .leaf false else z
    else v.bind fun x =>
      if x then b.bind fun j => if j then z else .leaf false
      else .leaf false

def act (t v a b z : Tree K Bool) : Tree K Bool :=
  t.bind fun p => if p then start v.flip b a z else start v a b z

def firstFee (p x b : Bool) : ℚ := if p && x && !b then 0 else 1
def secondFee (p x a : Bool) : ℚ := if !p && !x && !a then 0 else 1
def thirdFee (x a b : Bool) : ℚ :=
  if (if x then b && !a else a && !b) then 1 else 0
def confirm (a b : Bool) : ℚ := if a && b then 0 else 1

def book (p x a b : Bool) (qx qa qb qz : ℚ) : ℚ :=
  firstFee p x b * qa + secondFee p x a * qb + thirdFee x a b * qz + confirm a b * qx

theorem start_correct (v a b z : Tree K Bool) (y : Cube K) :
    (start v a b z).eval y = answer (v.eval y) (a.eval y) (b.eval y) (z.eval y) := by
  cases hx : v.eval y <;> cases ha : a.eval y <;> cases hb : b.eval y <;>
    simp [start,hx,ha,hb,Tree.eval,answer]

theorem act_correct (t v a b z : Tree K Bool) (y : Cube K) :
    (act t v a b z).eval y = answer (v.eval y) (a.eval y) (b.eval y) (z.eval y) := by
  rw [act,eval_bind]
  split
  · rw [start_correct,flip_eval]
    cases v.eval y <;> simp [answer,Bool.and_comm]
  · exact start_correct .. 

theorem start_fee (v a b z : Tree K Bool) (y : Cube K) :
    ((start v a b z).queries y : ℚ) = book false (v.eval y) (a.eval y) (b.eval y)
      (v.queries y) (a.queries y) (b.queries y) (z.queries y) := by
  cases hx : v.eval y <;> cases ha : a.eval y <;> cases hb : b.eval y <;>
    simp [start,hx,ha,hb,Tree.queries,book,firstFee,secondFee,thirdFee,confirm] <;> ring

theorem act_fee (t v a b z : Tree K Bool) (y : Cube K) :
    ((act t v a b z).queries y : ℚ) = (t.queries y : ℚ) +
      book (t.eval y) (v.eval y) (a.eval y) (b.eval y)
        (v.queries y) (a.queries y) (b.queries y) (z.queries y) := by
  rw [act,queries_bind,Nat.cast_add]
  congr 1
  cases t.eval y
  · exact start_fee ..
  · simp only [if_true,start_fee,flip_eval,flip_queries]
    cases v.eval y <;> cases a.eval y <;> cases b.eval y <;>
      simp [book,firstFee,secondFee,thirdFee,confirm] <;> ring

abbrev Raw (D P : Type) := D ⊕ (P ⊕ (P ⊕ P))

def plan (t v : Tree D Bool) (W : Tree P Bool) : Tree (Raw D P) Bool :=
  act (t.mapCoord Sum.inl) (v.mapCoord Sum.inl)
      (W.mapCoord fun j => Sum.inr (Sum.inl j))
      (W.mapCoord fun j => Sum.inr (Sum.inr (Sum.inl j)))
      (W.mapCoord fun j => Sum.inr (Sum.inr (Sum.inr j)))

theorem plan_fee (t v : Tree D Bool) (W : Tree P Bool)
    (x : Cube D) (a b z : Cube P) :
    ((plan t v W).queries (Sum.elim x (Sum.elim a (Sum.elim b z))) : ℚ) =
      (t.queries x : ℚ) + book (t.eval x) (v.eval x) (W.eval a) (W.eval b)
        (v.queries x) (W.queries a) (W.queries b) (W.queries z) := by
  simp only [plan,act_fee,queries_map,eval_map]
  rfl

def align (K D : Type) : Raw D (K × D) ≃ (Args K × D) where
  toFun
    | .inl d => (.inl (),d)
    | .inr (.inl (k,d)) => (.inr (.inl k),d)
    | .inr (.inr (.inl (k,d))) => (.inr (.inr (.inl k)),d)
    | .inr (.inr (.inr (k,d))) => (.inr (.inr (.inr k)),d)
  invFun
    | (.inl (),d) => .inl d
    | (.inr (.inl k),d) => .inr (.inl (k,d))
    | (.inr (.inr (.inl k)),d) => .inr (.inr (.inl (k,d)))
    | (.inr (.inr (.inr k)),d) => .inr (.inr (.inr (k,d)))
  left_inv := by rintro (d|⟨k,d⟩|⟨k,d⟩|⟨k,d⟩) <;> rfl
  right_inv := by rintro ⟨(⟨⟩|k|k|k),d⟩ <;> rfl

theorem plan_correct {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (t v : Tree D Bool) (W : Tree ((I × J) × D) Bool)
    (he : W.eval = comp pool v.eval) :
    ((plan t v W).mapCoord (align (I × J) D)).eval = comp tester v.eval := by
  funext y
  simp only [plan,eval_map,act_correct,he]
  rfl

end Hypercube.Probe
