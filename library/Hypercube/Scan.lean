import Hypercube.Powers
import Hypercube.Address

namespace Hypercube
open Finset Function Tree
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem xor_character (x : Cube J) :
    sign (xorAll x) = (-1:ℚ)^(Fintype.card J+1) * sign (parity univ x) := by
  simpa [xorAll,sign_parity] using list_character x univ.toList (nodup_toList _)

theorem xor_unseen (r : Face J) (hn : ¬ (univ : Finset J) ⊆ fixed r) :
    condAvg r (fun y => sign (xorAll y)) = 0 := by
  have h := parity_zero univ r hn
  simp only [condAvg] at *
  simp only [xor_character,avg_scale,h,mul_zero]

noncomputable def masked (g : Cube I → Bool) (x : Cube (I ⊕ J)) :=
  xor (g (x ∘ Sum.inl)) (xorAll (x ∘ Sum.inr))

namespace Tree

def flip : Tree I Bool → Tree I Bool
  | .leaf b => .leaf (!b)
  | .ask i l r => .ask i l.flip r.flip

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flip_eval (t : Tree I Bool) (x : Cube I) : t.flip.eval x = !(t.eval x) := by
  induction t with
  | leaf _ => rfl
  | ask i l r hl hr => cases hi : x i <;> simp [flip,Tree.eval,hi,hl,hr]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flip_length (t : Tree I Bool) : t.flip.expLen = t.expLen := by
  induction t <;> simp_all [expLen,flip]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flip_avoids (t : Tree I Bool) (i : I) : t.flip.avoids i ↔ t.avoids i := by
  induction t <;> simp_all [avoids,flip]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flip_once (t : Tree I Bool) : t.flip.once ↔ t.once := by
  induction t <;> simp_all [once,flip]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem map_length (t : Tree I Bool) (e : I → J) : (t.mapCoord e).expLen = t.expLen := by
  induction t <;> simp_all [expLen,mapCoord]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem map_avoids (t : Tree I Bool) (e : I → J) (he : Injective e) (i : I) :
    (t.mapCoord e).avoids (e i) ↔ t.avoids i := by
  induction t <;> simp_all [avoids,mapCoord,he.eq_iff]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem map_once (t : Tree I Bool) (e : I → J) (he : Injective e) :
    (t.mapCoord e).once ↔ t.once := by
  induction t <;> simp_all [once,mapCoord,map_avoids _ e he]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem outside (t : Tree I Bool) (e : I → J) (j : J) (h : ∀ i, j ≠ e i) :
    (t.mapCoord e).avoids j := by
  induction t <;> simp_all [avoids,mapCoord]

/-- Read all the listed positions and xor them into a terminal result. -/
def scan (t : Tree I Bool) : List I → Tree I Bool
  | [] => t
  | i :: l => .ask i (t.scan l) (t.scan l).flip

omit [Fintype I] [DecidableEq I] in
theorem scan_eval (t : Tree I Bool) (l : List I) (x : Cube I) :
    (t.scan l).eval x = xor (t.eval x) (xorList x l) := by
  induction l with
  | nil => simp [scan,xorList]
  | cons i l ih =>
    simp only [scan,Tree.eval,flip_eval,ih,xorList]
    cases x i <;> cases t.eval x <;> cases xorList x l <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem scan_length (t : Tree I Bool) (l : List I) :
    (t.scan l).expLen = t.expLen + l.length := by
  induction l with
  | nil => simp [scan]
  | cons i l ih => simp [scan,expLen,ih]; ring

omit [Fintype I] [DecidableEq I] in
theorem scan_avoids (t : Tree I Bool) (l : List I) (i : I)
    (ht : t.avoids i) (hi : i ∉ l) : (t.scan l).avoids i := by
  induction l <;> simp_all [scan,avoids]

omit [Fintype I] [DecidableEq I] in
theorem scan_once (t : Tree I Bool) (l : List I) (ht : t.once)
    (hn : l.Nodup) (ha : ∀ i ∈ l, t.avoids i) : (t.scan l).once := by
  induction l with
  | nil => exact ht
  | cons i l ih =>
    obtain ⟨he,h⟩ := List.nodup_cons.mp hn
    have hs := ih h (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    have hv := t.scan_avoids l i (ha i (by simp)) he
    simp [scan,once,hs,hv]

noncomputable def maskTree (J : Type) [Fintype J] (t : Tree I Bool) : Tree (I ⊕ J) Bool :=
  (t.mapCoord Sum.inl).scan (univ.toList.map Sum.inr)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem mask_eval (t : Tree I Bool) (x : Cube (I ⊕ J)) :
    (t.maskTree J).eval x = masked t.eval x := by
  have he (l : List J) : xorList x (l.map Sum.inr) = xorList (x ∘ Sum.inr) l := by
    induction l <;> simp_all [xorList]
  rw [maskTree,scan_eval,eval_map,he]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem mask_once (J : Type) [Fintype J] (t : Tree I Bool) (ht : t.once) :
    (t.maskTree J).once := by
  apply scan_once
  · exact (t.map_once _ Sum.inl_injective).mpr ht
  · exact List.Nodup.map Sum.inr_injective (nodup_toList _)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact outside _ _ _ (by simp)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem mask_len (J : Type) [Fintype J] (t : Tree I Bool) :
    (t.maskTree J).expLen = t.expLen + Fintype.card J := by
  simp [maskTree,scan_length]

end Tree
end Hypercube
