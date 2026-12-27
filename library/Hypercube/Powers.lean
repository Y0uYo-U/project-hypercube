import Hypercube.Exact
import Hypercube.MatchLocator

namespace Hypercube
open Function Finset Tree

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {f : Cube I → Bool} {g : Cube J → Bool} {v w : ℚ} {d e : ℕ}

/-- Exact cost and a sharp linear error tradeoff; no partition required. -/
structure Sharp (f : Cube I → Bool) (v : ℚ) where
  low : Certificate f (1/v)
  positive : 0 < v
  tree : Tree I Bool
  computes : tree.eval = f
  value : cost tree = v

def Tight.sharp (T : Tight f v d) : Sharp f v :=
  ⟨T.low,T.positive,T.tree,T.computes,T.value⟩

namespace Sharp

theorem lower (T : Sharp f v) (t : Tree I Bool) : v*(1-2*err f t) ≤ cost t := by
  have h := T.low.deterministic t
  rw [one_div,← div_eq_inv_mul] at h
  simpa only [mul_comm _ v] using (le_div_iff₀ T.positive).mp h

theorem exact_cost (T : Sharp f v) : IsA f v := by
  refine ⟨⟨T.tree,T.computes,T.value⟩,?_⟩
  intro t ht
  simpa only [err_zero ht,mul_zero,sub_zero,mul_one] using T.lower t

def compose (T : Sharp f v) (U : Sharp g w) (h : T.tree.once) : Sharp (comp f g) (v*w) where
  low := by rw [show 1/(v*w)=1/v*(1/w) by ring]; exact T.low.compose U.low
  positive := mul_pos T.positive U.positive
  tree := T.tree.plug U.tree
  computes := by
    funext x
    rw [eval_plug,T.computes,U.computes]
    rfl
  value := by
    have hm : avg (fun x => sign (U.tree.eval x)) = 0 := by rw [U.computes]; exact U.low.zero_mean
    rw [cost_plug T.tree U.tree hm h,←cost_once _ h,T.value,U.value]

def renameBy (T : Sharp f v) (e : I ≃ J) : Sharp (rename e f) v where
  low := T.low.renameBy e
  positive := T.positive
  tree := T.tree.mapCoord e
  computes := by
    funext x
    rw [eval_map,T.computes]
    rfl
  value := (cost_map e T.tree).trans T.value

end Sharp

def project (x : Cube (Fin 1)) := x 0

def projection : Sharp project 1 where
  low := by
    let m : Face (Fin 1) → ℚ := fun r => center (r 0)
    refine ⟨m,fun r => |m r|,by norm_num,rfl,abs_zero,fun x => rfl,?_,fun _ => le_refl _,?_,?_⟩
    · intro r; unfold m
      rcases r 0 with _|(_|_) <;> norm_num [center,sign]
    · intro r i hi
      fin_cases i
      change r 0 = none at hi
      norm_num [m,center,hi,sign]
    · intro r i hi
      fin_cases i
      change r 0 = none at hi
      norm_num [m,center,hi,sign]
  positive := by norm_num
  tree := useBit 0
  computes := by
    funext x; cases h : x 0 <;> simp [useBit,Tree.eval,project,h]
  value := by simp [cost,useBit,queries]

def projectionCut : Cuts project 1 where
  keep _ := {0}
  size _ := card_singleton _
  stable _ _ h := ⟨rfl,h 0 (mem_singleton_self _)⟩

theorem projectionWidth : MinWidth project 1 := by
  intro r h
  have hv := h (fun _ => true) (fun _ => false)
  have hs : 0 ∈ fixed r := by
    cases he : r 0 with
    | some b => simp [he]
    | none => simp [project,fill,he] at hv
  exact card_pos.mpr ⟨0,hs⟩

noncomputable def powEquiv (I : Type) [Fintype I] (h : ℕ) :
    I × Fin (Fintype.card I^h) ≃ Fin (Fintype.card I^(h+1)) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,pow_succ'])

/-- Depth zero is one bit; each further level is a disjoint composition,
with a harmless bijective renaming. -/
noncomputable def power (f : Cube I → Bool) : (h : ℕ) → Cube (Fin (Fintype.card I^h)) → Bool
  | 0 => project
  | h+1 => rename (powEquiv I h) (comp f (power f h))

noncomputable def Sharp.powered (T : Sharp f v) (ho : T.tree.once) (h : ℕ) :
    Sharp (power f h) (v^h) := by
  induction h with
  | zero => rw [pow_zero v]; exact projection
  | succ h ih =>
    rw [pow_succ' v]
    exact (T.compose ih ho).renameBy (powEquiv I h)

noncomputable def Tight.powered (T : Tight f v d) (ho : T.tree.once) (h : ℕ) :
    Tight (power f h) (v^h) (d^h) := by
  let S := T.sharp.powered ho h
  refine ⟨S.low,S.positive,?_,?_,S.tree,S.computes,S.value⟩
  · induction h with
    | zero => rw [pow_zero d]; exact projectionCut
    | succ h ih =>
      rw [pow_succ' d]
      exact (T.faces.compose ih).renameBy (powEquiv I h)
  · induction h with
    | zero => rw [pow_zero d]; exact projectionWidth
    | succ h ih =>
      rw [pow_succ' d]
      exact (T.narrow.compose ih).renameBy (powEquiv I h)

namespace Six

theorem exact_powers (h : ℕ) :
    Balanced (power gate h) ∧ Nonempty (Partition (power gate h) (3^h)) ∧
      MinWidth (power gate h) (3^h) ∧ IsSC (power gate h) (↑(3^h : ℕ)) ∧
      IsA (power gate h) ((13/4)^h) ∧
      ∀ t : Tree (Fin (Fintype.card Six.I^h)) Bool,
        (13/4:ℚ)^h * (1-2*err (power gate h) t) ≤ cost t := by
  let T := tight.powered solve_once h
  exact ⟨T.low.balanced,⟨T.faces.partition⟩,T.narrow,T.exact_width,T.exact_cost,T.sharp.lower⟩


/-- Both optima, with an arbitrarily large ratio. -/
theorem ratio (K : ℚ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool) (a sc : ℚ),
      Balanced f ∧ IsA f a ∧ IsSC f sc ∧ 0 < sc ∧ K*sc < a := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt K (show (1:ℚ) < 13/12 by norm_num)
  obtain ⟨hb,_,_,hw,ha,_⟩ := exact_powers h
  refine ⟨_,_,_,_,hb,ha,hw,by positivity,?_⟩
  have hz := mul_lt_mul_of_pos_right hh (by positivity : (0:ℚ) < 3^h)
  rw [←mul_pow] at hz
  push_cast
  norm_num at hz
  exact hz

end Six
end Hypercube
