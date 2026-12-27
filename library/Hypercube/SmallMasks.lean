import Hypercube.Equal
import Hypercube.ExactData
import Hypercube.OuterMask

namespace Hypercube.Equal
open Tree Function

abbrev I (k : ℕ) := Fin 3 ⊕ Fin k
abbrev Parts (k : ℕ) := Fin 3 × I k

/-- Tasks 0 and 3 compute full children. Task 1 previews child 1 by
reading only its parity bits; task 2 confirms it by testing equality. -/
noncomputable def whole (k : ℕ) := solve.maskTree (Fin k)
noncomputable def peek (k : ℕ) := (throwBit (Fin 3)).maskTree (Fin k)
def checkEq (k : ℕ) : Tree (I k) Bool := solve.mapCoord Sum.inl
noncomputable def task (k : ℕ) (i : Fin 4) : Tree (Parts k) Bool :=
  match i.val with
  | 0 => (whole k).onBlock 0
  | 1 => (peek k).onBlock 1
  | 2 => (checkEq k).onBlock 1
  | _ => (whole k).onBlock 2

def decideFour : Tree (Fin 4) Bool :=
  .ask 0
    (.ask 1
      (.ask 3 (useBit 2).flip (.leaf false))
      (.ask 2 (.leaf false) (useBit 3).flip))
    (.ask 1
      (.ask 2 (.leaf false) (useBit 3))
      (.ask 3 (.leaf false) (useBit 2).flip))

def taskCost (k : ℕ) (i : Fin 4) : ℚ :=
  if i.val = 1 then k else if i.val = 2 then 5/2 else 5/2+k

def taskProb (i : Fin 4) : ℚ := if i.val = 2 then 1/4 else 1/2

theorem eval_four (x : Cube (Fin 4)) : decideFour.eval x =
    gate (triple (x 0) (xor (x 1) (x 2)) (x 3)) := by
  have he : ∀ a b c d : Bool, decideFour.eval (Matching.input a b c d) =
      gate (triple a (xor b c) d) := by decide +kernel
  have h := he (x 0) (x 1) (x 2) (x 3)
  rwa [Matching.eta4] at h

theorem tasks_correct (k : ℕ) :
    (decideFour.byTasks (task k)).eval = comp gate (H k) := by
  funext x
  rw [tasks_eval,eval_four,comp]
  have he (i : Fin 3) : (whole k).eval (block x i) = H k (block x i) := by
    rw [whole,mask_eval,solve_works]; rfl
  change gate (triple (((whole k).onBlock 0).eval x)
    (xor (((peek k).onBlock 1).eval x) (((checkEq k).onBlock 1).eval x))
    (((whole k).onBlock 2).eval x)) = _
  simp only [block_eval,he,peek,checkEq,mask_eval,eval_map,solve_works]
  have hm := eta3 (fun i => H k (block x i))
  rw [← hm]
  unfold throwBit H masked
  simp only [Tree.eval,Bool.false_xor]
  rw [Bool.xor_comm (xorAll _)]

theorem whole_once (k : ℕ) : (whole k).once := mask_once _ _ profile.clean

theorem single (k : ℕ) (i : Fin 4) : (task k i).once := by
  fin_cases i
  · exact block_once _ _ (whole_once k)
  · exact block_once _ _ (mask_once _ _ (by trivial))
  · exact block_once _ _ ((map_once _ _ Sum.inl_injective).mpr profile.clean)
  · exact block_once _ _ (whole_once k)

theorem compatible (k : ℕ) : ((peek k).onBlock (1 : Fin 3)).disjoint
    ((checkEq k).onBlock (1 : Fin 3)) := by
  rintro ⟨j,z⟩
  by_cases h : j = 1
  · subst j
    cases z with
    | inl i => exact Or.inl (block_avoids _ _ _ (mask_avoids _ _ _ (by trivial)))
    | inr j => exact Or.inr (block_avoids _ _ _ (outside _ _ _ (by simp)))
  · exact Or.inl (block_external _ _ h)

theorem separate_tasks (k : ℕ) : separate (task k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals first
    | exact compatible k
    | exact (compatible k).symm
    | exact blocks_disjoint _ _ (by decide)

theorem all_once (k : ℕ) : (decideFour.byTasks (task k)).once := by
  apply tasks_once _ _ (single k) (separate_tasks k)
  simp [decideFour,once,useBit,avoids]

theorem task_cost (k : ℕ) (i : Fin 4) : (task k i).expLen = taskCost k i := by
  have hl : solve.expLen = 5/2 := profile.length
  fin_cases i <;> norm_num [Fin.val_ofNat,task,whole,checkEq,peek,taskCost,mask_len,hl,throwBit,expLen]

theorem task_prob (k : ℕ) (hk : 0 < k) (i : Fin 4) :
    (task k i).massTrue = taskProb i := by
  letI : NeZero k := ⟨hk.ne'⟩
  fin_cases i <;> norm_num [Fin.val_ofNat,task,whole,checkEq,peek,taskProb,mask_mass,solve,useBit,massTrue]

theorem steps (k : ℕ) (hk : 0 < k) :
    (decideFour.byTasks (task k)).expLen = (5/2:ℚ)*(5/2+k) + (2*k-5)/16 := by
  rw [tasks_len _ _ _ _ (task_cost k) (task_prob k hk)]
  norm_num [decideFour,weighted,useBit,Tree.flip,taskCost,taskProb,Fin.val_ofNat]
  ring

noncomputable def fast (k : ℕ) : Tree (I k × I k) Bool :=
  Tree.attach (Fin k) (whole k) (decideFour.byTasks (task k))

theorem computes (k : ℕ) : (whole k).eval = H k := by
  funext x
  rw [whole,mask_eval,solve_works]; rfl

theorem value (k : ℕ) : IsA (H k) (5/2+k) := by
  have hv := ((profile.data (enough 3 (by decide))).mask (Fin k)).isA
  rwa [Fintype.card_fin] at hv

theorem saves (k : ℕ) (hk : 0 < k) :
    cost (fast k) = (5/2+(k:ℚ))^2 + (2*k-5)/16 := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hf : avg (fun y => sign ((whole k).eval y)) = 0 := by
    rw [computes]
    exact masked_fair gate
  have he : cost (whole k) = 5/2+k := by
    rw [cost_once _ (whole_once k),whole,mask_len,Fintype.card_fin]
    exact congrArg (· + (k:ℚ)) profile.length
  rw [fast,attach_cost _ _ _ (whole_once k) (all_once k) hf,Fintype.card_fin,he,steps k hk]
  ring

theorem strict (k : ℕ) (hk : 0 < k) (hsmall : k < 3) :
    IsA (H k) (5/2+k) ∧
    (fast k).eval = comp (H k) (H k) ∧
    cost (fast k) < (5/2+(k:ℚ))^2 := by
  refine ⟨value k,attach_correct _ _ _ (computes k) (tasks_correct k),?_⟩
  rw [saves k hk]
  have h2 : (k:ℚ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  linarith


noncomputable def join2 (J : Type) [Fintype J] :
    J × J ≃ Fin (Fintype.card J^2) :=
  let e : J ≃ J × Fin 1 :=
    ⟨fun i => (i,0),Prod.fst,fun _ => rfl,by rintro ⟨i,j⟩; exact Prod.ext rfl (Subsingleton.elim _ _)⟩
  (Equiv.prodCongr (Equiv.refl J) (e.trans (powEquiv J 0))).trans (powEquiv J 1)

theorem power_two {J : Type} [Fintype J] (f : Cube J → Bool) :
    power f 2 = rename (join2 J) (comp f f) := by
  rfl

theorem threshold (k : ℕ) (hp : 1 ≤ k) :
    (∀ h : ℕ, IsA (power (H k) h) (((k:ℚ)+5/2)^h)) ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra! hsmall
    obtain ⟨_,he,hs⟩ := strict k hp hsmall
    have hu : ((fast k).mapCoord (join2 (I k))).eval = power (H k) 2 := by
      rw [power_two]
      funext x
      rw [eval_map,he]
      rfl
    have hv := (h 2).2 _ hu
    rw [cost_map,add_comm (k:ℚ)] at hv
    exact (not_lt.mpr hv) hs
  · exact fun hk h => (all_depths k hk h).2.1

end Hypercube.Equal
