import Hypercube.JoinTree

namespace Hypercube.Tree
open Function

variable {I J : Type}

def disjoint (t u : Tree I Bool) := ∀ i, t.avoids i ∨ u.avoids i

theorem disjoint.symm {t u : Tree I Bool} (h : t.disjoint u) : u.disjoint t :=
  fun i => (h i).symm

def separate (B : I → Tree J Bool) := ∀ i j, i ≠ j → (B i).disjoint (B j)

/-- Substitute arbitrary independent subtrees for the nominal variables. -/
def byTasks (B : I → Tree J Bool) : Tree I Bool → Tree J Bool
  | .leaf x => .leaf x
  | .ask i l r => (B i).bind (fun b => if b then byTasks B r else byTasks B l)

def weighted (c p : I → ℚ) : Tree I Bool → ℚ
  | .leaf _ => 0
  | .ask i l r => c i + (1-p i)*weighted c p l + p i * weighted c p r

theorem tasks_eval (B : I → Tree J Bool) (t : Tree I Bool) (x : Cube J) :
    (t.byTasks B).eval x = t.eval (fun i => (B i).eval x) := by
  induction t with
  | leaf _ => rfl
  | ask i l r hl hr => rw [byTasks,eval_bind,Tree.eval]; split <;> assumption

theorem tasks_avoid (B : I → Tree J Bool) (t : Tree I Bool) (j : J)
    (h : ∀ i, t.avoids i ∨ (B i).avoids j) : (t.byTasks B).avoids j := by
  induction t with
  | leaf _ => trivial
  | ask i l r hl hr =>
    have hx := (h i).resolve_left (by simp [avoids])
    rw [byTasks]
    apply bind_avoids _ _ j hx
    intro b
    split
    · apply hr
      intro k; exact (h k).imp_left fun h => (show _ ∧ _ ∧ _ from h).2.2
    · apply hl
      intro k; exact (h k).imp_left fun h => (show _ ∧ _ ∧ _ from h).2.1

theorem tasks_once (B : I → Tree J Bool) (t : Tree I Bool) (hb : ∀ i, (B i).once)
    (hd : separate B) (ht : t.once) : (t.byTasks B).once := by
  induction t with
  | leaf _ => trivial
  | ask i l r hl hr =>
    rw [once] at ht
    rw [byTasks]
    apply bind_once _ _ (hb _)
    · intro b; split
      · exact hr ht.2.2.2
      · exact hl ht.2.2.1
    · intro j
      by_cases hj : (B i).avoids j
      · exact Or.inl hj
      right
      have ho (u : Tree I Bool) (he : u.avoids i) : (u.byTasks B).avoids j := by
        apply tasks_avoid
        intro k
        by_cases hk : i = k
        · subst k; exact Or.inl he
        · exact Or.inr ((hd i k hk j).resolve_left hj)
      intro b
      split
      · exact ho r ht.2.1
      · exact ho l ht.1

theorem tasks_len (B : I → Tree J Bool) (t : Tree I Bool) (c p : I → ℚ)
    (hc : ∀ i, (B i).expLen = c i) (hp : ∀ i, (B i).massTrue = p i) :
    (t.byTasks B).expLen = t.weighted c p := by
  induction t with
  | leaf _ => rfl
  | ask i l r hl hr =>
    simp only [byTasks,bind_len,Bool.false_eq_true,if_false,if_true,weighted,hl,hr,hc,hp]

theorem plug_as_tasks (t : Tree I Bool) (u : Tree J Bool) :
    t.plug u = t.byTasks (fun i => u.onBlock i) := by
  induction t with
  | leaf _ => rfl
  | ask i l r hl hr =>
    rw [plug,byTasks]
    simp only [hl,hr,onBlock]

theorem plug_once (t : Tree I Bool) (u : Tree J Bool) (ht : t.once) (hu : u.once) :
    (t.plug u).once := by
  rw [plug_as_tasks]
  exact tasks_once _ _ (fun i => block_once i u hu)
    (fun _ _ h => blocks_disjoint _ _ h) ht

theorem plug_avoids (t : Tree I Bool) (u : Tree J Bool) {i : I} (j : J) (h : t.avoids i) :
    (t.plug u).avoids (i,j) := by
  rw [plug_as_tasks]
  apply tasks_avoid
  intro k
  by_cases hk : i = k
  · subst k; exact Or.inl h
  · exact Or.inr (block_external u j hk)

end Hypercube.Tree
