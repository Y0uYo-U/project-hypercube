import Hypercube.Tasks
import Hypercube.Mask

namespace Hypercube.Tree
open Function

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {f : Cube I → Bool} {g : Cube J → Bool}

def throwBit (I : Type) : Tree I Bool := .leaf false

def leftCoord (K : Type) (p : I × J) : (I ⊕ K) × J := (Sum.inl p.1,p.2)

noncomputable def before (I K : Type) [Fintype K] (u : Tree J Bool) :
    Tree ((I ⊕ K) × J) Bool := ((throwBit I).maskTree K).plug u

noncomputable def attach (K : Type) [Fintype K] (u : Tree J Bool)
    (t : Tree (I × J) Bool) : Tree ((I ⊕ K) × J) Bool :=
  (before I K u).bind fun b =>
    if b then (t.mapCoord (leftCoord K)).flip else t.mapCoord (leftCoord K)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem attach_once (K : Type) [Fintype K] (u : Tree J Bool) (t : Tree (I × J) Bool)
    (hu : u.once) (ht : t.once) : (attach K u t).once := by
  have hl := (t.map_once (leftCoord K) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [leftCoord] using h)).mpr ht
  apply bind_once
  · exact plug_once _ _ (mask_once K _ (by trivial)) hu
  · intro b; split
    · exact (flip_once _).mpr hl
    · exact hl
  · rintro ⟨i,j⟩
    cases i with
    | inl i => exact Or.inl (plug_avoids _ u j (mask_avoids _ _ _ (by trivial)))
    | inr i =>
      have he : (t.mapCoord (leftCoord K)).avoids (Sum.inr i,j) :=
        outside _ _ _ (by simp [leftCoord])
      right
      intro b
      split
      · exact (flip_avoids _ _).mpr he
      · exact he

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem attach_correct (K : Type) [Fintype K] (u : Tree J Bool) (t : Tree (I × J) Bool)
    (hu : u.eval = g) (ht : t.eval = comp f g) :
    (attach K u t).eval = comp (masked f : Cube (I ⊕ K) → Bool) g := by
  funext x
  have he : (t.mapCoord (leftCoord K)).eval x =
      f (fun i => g (block x (Sum.inl i))) := by rw [eval_map,ht]; rfl
  have hp : (before I K u).eval x = xorAll (fun j : K => g (block x (Sum.inr j))) := by
    rw [before,eval_plug,mask_eval,hu]
    change xor false _ = _
    simp
    rfl
  rw [attach,eval_bind,hp]
  change (if _ then (t.mapCoord _).flip else t.mapCoord _).eval x =
    xor (f (fun i => g (block x (Sum.inl i)))) (xorAll (fun j : K => g (block x (Sum.inr j))))
  cases ha : xorAll (fun j : K => g (block x (Sum.inr j))) <;>
    simp [he]

theorem attach_cost (K : Type) [Fintype K] [DecidableEq K] (u : Tree J Bool)
    (t : Tree (I × J) Bool) (hu : u.once) (ht : t.once)
    (hf : avg (fun y => sign (u.eval y)) = 0) :
    cost (attach K u t) = (Fintype.card K : ℚ)*cost u + t.expLen := by
  have hb : ((throwBit I).maskTree K).once := mask_once _ _ (by trivial)
  have he : (before I K u).expLen = (Fintype.card K : ℚ)*cost u := by
    rw [before,← cost_once _ (plug_once _ _ hb hu),cost_plug _ _ hf hb,mask_len]
    simp [throwBit,expLen]
  rw [cost_once _ (attach_once K u t hu ht),attach,bind_len,he]
  simp only [Bool.false_eq_true,if_false,if_true,flip_length,map_length]
  ring

end Hypercube.Tree
