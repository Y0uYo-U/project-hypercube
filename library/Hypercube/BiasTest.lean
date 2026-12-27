import Hypercube.ProbeExact

namespace Hypercube.Prediction
open Function Tree Optimum

def universal {D : Type} [Fintype D] [DecidableEq D] (g : Cube D → Bool) (c : ℚ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : Cube I → Bool),
    IsA (comp f g) (value f blank * c)

/-- AND when d is false and OR when d is true. -/
def biasTest (d : Bool) (x : Cube Bool) := if x false = d then d else x true
def progress (d : Bool) (r : Face Bool) : ℚ :=
  if r false = some d ∨ r true = some d ∨
     (r false = some (!d) ∧ r true = some (!d)) then 3/2
  else if r false = none ∧ r true = none then 0 else 1/2

def biasData (d : Bool) : ExactData (biasTest d) (3/2) where
  p := progress d
  zero := by simp [progress,blank]
  step r i hi := by
    have h : ∀ e : Bool, ∀ a b : Option Bool, ∀ i : Bool,
        let u : Face Bool := fun j => if j then b else a
        u i = none → progress e (update u i (some false)) + progress e (update u i (some true)) ≤
          2*(progress e u + 1) := by decide +kernel
    have he : (fun j : Bool => if j then r true else r false) = r := by
      funext b; cases b <;> rfl
    have hf := h d (r false) (r true) i
    dsimp only at hf
    rw [he] at hf
    exact hf (by cases i <;> exact hi)
  done r h := by
    have hb : ∀ e : Bool, ∀ a b : Option Bool,
        let u : Face Bool := fun j => if j then b else a
        biasTest e (fill u (fun _ => false)) = biasTest e (fill u (fun _ => true)) →
          3/2 ≤ progress e u := by decide +kernel
    have he : (fun j : Bool => if j then r true else r false) = r := by
      funext b; cases b <;> rfl
    have hf := hb d (r false) (r true)
    dsimp only at hf
    rw [he] at hf
    exact hf (h _ _)
  t := .ask false (if d then useBit true else .leaf false)
                    (if d then .leaf true else useBit true)
  clean := by cases d <;> simp [once,useBit,avoids]
  exact := by
    funext x
    cases d <;> cases ha : x false <;> cases hb : x true <;>
      simp [useBit,Tree.eval,biasTest,ha,hb]
  length := by cases d <;> norm_num [expLen,useBit]

variable {D : Type} [Fintype D] [DecidableEq D] {c : ℚ} {g : Cube D → Bool}

def dual (D : Type) : D ⊕ D ≃ (Bool × D) where
  toFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  invFun := fun p => if p.1 then .inr p.2 else .inl p.2
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨(_|_),i⟩ <;> rfl

def schedule (d : Bool) (t : Tree D Bool) : Tree (D ⊕ D) Bool :=
  (t.mapCoord Sum.inl).bind fun v => if v = d then .leaf d else t.mapCoord Sum.inr

omit [Fintype D] [DecidableEq D] in
theorem schedule_eval (d : Bool) (t : Tree D Bool) :
    ((schedule d t).mapCoord (dual D)).eval = comp (biasTest d) t.eval := by
  funext x
  simp only [schedule,eval_map,eval_bind]
  change (if t.eval (block x false) = d then Tree.leaf d else t.mapCoord Sum.inr).eval
      (x ∘ dual D) = if t.eval (block x false) = d then d else t.eval (block x true)
  split
  · rfl
  · rw [eval_map]; rfl

theorem schedule_cost (d : Bool) (t : Tree D Bool) :
    cost (schedule d t) = cost t + cost t * avg (fun x => if t.eval x = d then (0:ℚ) else 1) := by
  have he (x y : Cube D) : ((schedule d t).queries (Sum.elim x y) : ℚ) =
      (t.queries x : ℚ) + (t.queries y : ℚ) * (if t.eval x = d then 0 else 1) := by
    simp only [schedule,queries_bind,queries_map,eval_map,Nat.cast_add]
    rw [show Sum.elim x y ∘ Sum.inl = x from rfl]
    split <;> simp [Tree.queries]
  rw [cost,Abstain.avg_union]
  simp only [he,avg_add,avg_const,Probe.scale_right,avg_scale]
  rfl

theorem bias_price (ha : IsA g c) (hc : 0 < c) (d : Bool)
    (h : IsA (comp (biasTest d) g) (value (biasTest d) blank * c)) :
    1/2 ≤ avg (fun x => if g x = d then (0:ℚ) else 1) := by
  obtain ⟨t,ht,he⟩ := ha.1
  have hr := schedule_eval d t
  rw [ht] at hr
  have hu := h.2 _ hr
  rw [value_eq (biasData d).isA,cost_map,schedule_cost,ht,he] at hu
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem balance (ha : IsA g c) (hc : 0 < c)
    (h : ∀ d, IsA (comp (biasTest d) g) (value (biasTest d) blank * c)) :
    avg (fun x => sign (g x)) = 0 := by
  have hs (d : Bool) : 1/2 ≤ avg (fun x => (1/2:ℚ) - (sign d / 2) * sign (g x)) := by
    have he (x : Cube D) : (1/2:ℚ) - (sign d / 2) * sign (g x) =
        if g x = d then (0:ℚ) else 1 := by
      cases d <;> cases g x <;> norm_num [sign]
    simp only [he]
    exact bias_price ha hc d (h d)
  have h0 := hs false
  have h1 := hs true
  simp only [avg_sub,avg_const,avg_scale,sign] at h0 h1
  norm_num at h0 h1
  unfold sign
  linarith

end Hypercube.Prediction
