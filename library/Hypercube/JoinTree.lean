import Hypercube.Scan

namespace Hypercube.Tree
open Function

variable {I J : Type}

def massTrue : Tree I Bool → ℚ
  | .leaf b => if b then 1 else 0
  | .ask _ l r => (l.massTrue+r.massTrue)/2

@[simp] theorem flip_mass (t : Tree I Bool) : t.flip.massTrue = 1-t.massTrue := by
  induction t with
  | leaf b => cases b <;> norm_num [flip,massTrue]
  | ask i l r hl hr => rw [flip,massTrue,hl,hr,massTrue]; ring

@[simp] theorem map_mass (t : Tree I Bool) (e : I → J) :
    (t.mapCoord e).massTrue = t.massTrue := by
  induction t <;> simp_all [mapCoord,massTrue]

theorem scan_mass (t : Tree I Bool) (l : List I) (hn : l ≠ []) :
    (t.scan l).massTrue = 1/2 := by
  cases l with
  | nil => contradiction
  | cons i l => rw [scan,massTrue,flip_mass]; ring

theorem mask_mass (J : Type) [Fintype J] [Nonempty J] (t : Tree I Bool) :
    (t.maskTree J).massTrue = 1/2 := by
  apply scan_mass
  simp [Finset.univ_nonempty.ne_empty]

theorem bind_len (t : Tree I Bool) (k : Bool → Tree I Bool) :
    (t.bind k).expLen = t.expLen + (1-t.massTrue)*(k false).expLen +
        t.massTrue*(k true).expLen := by
  induction t with
  | leaf b => cases b <;> simp [bind,expLen,massTrue]
  | ask i l r hl hr => rw [bind,expLen,hl,hr,expLen,massTrue]; ring

theorem bind_avoids (t : Tree I Bool) (k : Bool → Tree I Bool) (i : I)
    (ht : t.avoids i) (hk : ∀ b, (k b).avoids i) : (t.bind k).avoids i := by
  induction t with
  | leaf b => exact hk b
  | ask j l r hl hr =>
    rw [avoids] at ht
    rw [bind,avoids]
    exact ⟨ht.1,hl ht.2.1,hr ht.2.2⟩

theorem bind_once (t : Tree I Bool) (k : Bool → Tree I Bool)
    (ht : t.once) (hk : ∀ b, (k b).once)
    (hd : ∀ i, t.avoids i ∨ ∀ b, (k b).avoids i) : (t.bind k).once := by
  induction t with
  | leaf b => exact hk b
  | ask j l r hl hr =>
    rw [once] at ht
    have hn : ∀ b, (k b).avoids j := (hd j).resolve_left (by simp [avoids])
    rw [bind,once]
    refine ⟨bind_avoids l k j ht.1 hn,bind_avoids r k j ht.2.1 hn,
      hl ht.2.2.1 (fun i => ?_),hr ht.2.2.2 (fun i => ?_)⟩
    · rcases hd i with he|he
      · rw [avoids] at he; exact Or.inl he.2.1
      · exact Or.inr he
    · rcases hd i with he|he
      · rw [avoids] at he; exact Or.inl he.2.2
      · exact Or.inr he

theorem mask_avoids (J : Type) [Fintype J] (t : Tree I Bool) (i : I)
    (ht : t.avoids i) : (t.maskTree J).avoids (Sum.inl i) := by
  apply scan_avoids
  · exact (map_avoids _ _ Sum.inl_injective _).mpr ht
  · simp

def orNext (t u : Tree I Bool) : Tree I Bool :=
  t.bind (fun b => if b then .leaf true else u)

@[simp] theorem or_eval (t u : Tree I Bool) (x : Cube I) :
    (t.orNext u).eval x = (t.eval x || u.eval x) := by
  rw [orNext,eval_bind]
  cases t.eval x <;> rfl

theorem or_length (t u : Tree I Bool) :
    (t.orNext u).expLen = t.expLen + (1-t.massTrue)*u.expLen := by
  simp [orNext,bind_len,expLen]

theorem or_once (t u : Tree I Bool) (ht : t.once) (hu : u.once)
    (hd : ∀ i, t.avoids i ∨ u.avoids i) : (t.orNext u).once := by
  apply bind_once _ _ ht
  · intro b; cases b <;> simp [once,hu]
  · intro i
    rcases hd i with h|h
    · exact Or.inl h
    · right; intro b; cases b <;> simp [avoids,h]

theorem or_avoids (t u : Tree I Bool) (i : I) (ht : t.avoids i) (hu : u.avoids i) :
    (t.orNext u).avoids i := by
  apply bind_avoids _ _ i ht
  intro b; cases b <;> simp [avoids,hu]

def onBlock (i : I) (t : Tree J Bool) : Tree (I × J) Bool := t.mapCoord fun j => (i,j)

@[simp] theorem block_len (i : I) (t : Tree J Bool) :
    (t.onBlock i).expLen = t.expLen := map_length _ _

@[simp] theorem block_mass (i : I) (t : Tree J Bool) :
    (t.onBlock i).massTrue = t.massTrue := map_mass _ _

@[simp] theorem block_eval (i : I) (t : Tree J Bool) (x : Cube (I × J)) :
    (t.onBlock i).eval x = t.eval (block x i) := eval_map _ _ _

theorem block_once (i : I) (t : Tree J Bool) (ht : t.once) :
    (t.onBlock i).once := (t.map_once _ (fun _ _ e => (Prod.mk.inj e).2)).mpr ht

theorem block_avoids (i : I) (t : Tree J Bool) (j : J) (h : t.avoids j) :
    (t.onBlock i).avoids (i,j) := (t.map_avoids (fun k => (i,k))
      (fun _ _ e => (Prod.mk.inj e).2) j).mpr h

theorem block_external {i k : I} (t : Tree J Bool) (j : J) (h : k ≠ i) :
    (t.onBlock i).avoids (k,j) := t.outside _ _ (fun _ e => h (Prod.mk.inj e).1)

theorem blocks_disjoint {i k : I} (t u : Tree J Bool) (h : i ≠ k) :
    ∀ v, (t.onBlock i).avoids v ∨ (u.onBlock k).avoids v := by
  rintro ⟨a,j⟩
  by_cases ha : a = i
  · subst a; exact Or.inr (block_external _ _ h)
  · exact Or.inl (block_external _ _ ha)

end Hypercube.Tree
