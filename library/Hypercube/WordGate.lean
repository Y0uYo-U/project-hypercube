import Hypercube.WordCut
import Hypercube.MatchLocator

namespace Hypercube.Word
open Finset Function Matching
variable {k : ℕ}

def gate (k : ℕ) (x : I4 → W (k+1)) : W k :=
  combine (keep (fun i => x i 0)) (fun i j => x i j.succ)

def cuts (k : ℕ) : WordCut (gate k) 3 where
  keep x := keep (fun i => x i 0)
  size x := Matching.cuts.size (fun i => x i 0)
  stable x y h := by
    have hs : keep (fun i => x i 0) = keep (fun i => y i 0) :=
      (Matching.cuts.stable _ _ (fun i hi => congrFun (h i hi) 0)).1
    refine ⟨hs,?_⟩
    unfold gate
    rw [← hs]
    apply combine_congr
    intro i hi
    rw [h i hi]

def heads (r : I4 → Option (W (k+1))) : Face I4 :=
  fun i => (r i).map (fun z => z 0)

def tails (r : I4 → Option (W (k+1))) : I4 → W k :=
  fun i j => ((r i).getD (fun _ => false)) j.succ

def required (u : Face I4) := keep (fill u (fun _ => false))
def ready (u : Face I4) : Prop := ∀ i ∈ required u, u i ≠ none
instance (u : Face I4) : Decidable (ready u) := by unfold ready; infer_instance

def showWord (u : Face I4) (v : I4 → W k) : Option (W k) :=
  if ready u then some (combine (required u) v) else none

def emit (k : ℕ) (r : I4 → Option (W (k+1))) := showWord (heads r) (tails r)

theorem update_heads (r : I4 → Option (W (k+1))) (i : I4) (b : Bool) (z : W k) :
    heads (update r i (some (unpack k (b,z)))) = update (heads r) i (some b) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [heads,unpack]
  · simp [heads,hj]

theorem update_tails (r : I4 → Option (W (k+1))) (i : I4) (b : Bool) (z : W k) :
    tails (update r i (some (unpack k (b,z)))) = update (tails r) i z := by
  funext j
  by_cases hj : j = i
  · subst j; funext l; simp [tails,unpack]
  · rw [update_of_ne hj]; funext l; simp [tails,hj]

theorem keep_stable (u v : Face I4) (h : ∀ i ∈ required u, u i = v i) :
    required u = required v := by
  apply (Matching.cuts.stable (fill u (fun _ => false)) (fill v (fun _ => false)) ?_).1
  intro i hi
  simp [fill, h i hi]

theorem ready_shift (u v : Face I4) (hu : ready u) (h : ∀ i ∈ required u, u i = v i) :
    ready v := by
  intro i hi
  rw [← keep_stable _ _ h] at hi
  rw [← h i hi]; exact hu i hi

theorem ready_pay (u : Face I4) (hu : ready u) : 1 ≤ locator.p u := by
  have he : edge (fill u (fun _ => false)) = edge (fill u (fun _ => true)) := by
    apply same
    intro i hi
    have hh := hu i hi
    cases e : u i
    · exact (hh e).elim
    · simp [fill,e]
  simp [locator,credit,he]

theorem no_empty : ¬ready blank := by
  intro h
  have hp := ready_pay _ h
  rw [locator.start] at hp
  norm_num at hp

theorem ready_fixed (u : Face I4) (v : I4 → W k) (i : I4) (hi : u i = none)
    (hu : ready u) (b : Bool) (z : W k) :
    showWord (update u i (some b)) (update v i z) = showWord u v := by
  have hn : i ∉ required u := fun h => hu i h hi
  have ha (j : I4) (hj : j ∈ required u) : u j = update u i (some b) j := by
    rw [update_of_ne (show j ≠ i from fun e => hn (e ▸ hj))]
  rw [showWord,showWord,if_pos (ready_shift _ _ hu ha),if_pos hu,←keep_stable _ _ ha]
  apply congrArg some
  exact combine_congr _ _ _ fun j hj => update_of_ne (show j ≠ i from fun e => hn (e ▸ hj)) _ _

theorem new_member (u : Face I4) (i : I4) (b : Bool) (hu : ¬ready u)
    (hr : ready (update u i (some b))) : i ∈ required (update u i (some b)) := by
  by_contra hn
  apply hu
  apply ready_shift _ _ hr
  intro j hj
  rw [update_of_ne (show j ≠ i from fun e => hn (e ▸ hj))]

def chance (u : Face I4) (i : I4) (b : Bool) : ℚ :=
  if ready (update u i (some b)) then 1 else 0

theorem branch (u : Face I4) (v : I4 → W k) (i : I4) (b : Bool) (hu : ¬ready u)
    (F : Option (W k) → ℚ) :
    avg (fun z => F (showWord (update u i (some b)) (update v i z))) =
      F none + chance u i b * (avg (fun y => F (some y)) - F none) := by
  by_cases hr : ready (update u i (some b))
  · have he := avg_equiv (combineEquiv _ v i (new_member u i b hu hr)) (fun y => F (some y))
    simp only [showWord,hr,if_true,chance,one_mul,add_sub_cancel]
    exact he
  · simp [showWord,hr,chance]

theorem gate_step (r : I4 → Option (W (k+1))) (i : I4) (hi : r i = none) :
    avg (fun z => locator.p (heads (update r i (some z)))) ≤ locator.p (heads r) + 2/7 := by
  have h := locator.step (heads r) i (by simp [heads,hi])
  rw [mean_head]
  simp only [update_heads,avg_const]
  linarith

theorem gate_reveal (r : I4 → Option (W (k+1))) (i : I4) (hi : r i = none) :
    ∃ q, Reveal (emit k r) (fun z => emit k (update r i (some z))) q := by
  have hh : heads r i = none := by simp [heads,hi]
  by_cases hu : ready (heads r)
  · refine ⟨0,le_refl _,fun _ => rfl,?_⟩
    intro F
    rw [mean_head]
    simp only [emit,update_heads,update_tails,ready_fixed _ _ _ hh hu,avg_const]
    ring
  · let q := (chance (heads r) i false + chance (heads r) i true)/2
    have hp (b : Bool) : 0 ≤ chance (heads r) i b := by
      unfold chance; split <;> norm_num
    have hz : emit k r = none := by simp [emit,showWord,hu]
    refine ⟨q,div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num),
      fun he => (he hz).elim,?_⟩
    intro F
    rw [hz,mean_head]
    simp only [emit,update_heads,update_tails,branch _ _ _ _ hu]
    unfold q; ring

def flow (k : ℕ) : Flow I4 (W (k+1)) (W k) (gate k) (2/7) where
  emit := emit k
  p r := locator.p (heads r)
  zp := locator.rate_nonneg
  empty := by
    have he : heads (fun _ => (none : Option (W (k+1)))) = blank := rfl
    simp only [emit,he,showWord,if_neg no_empty]
  full x := by
    have hu : ready (heads (fun i => some (x i))) := fun _ _ => by simp [heads]
    rw [emit,showWord,if_pos hu]
    rfl
  initial := locator.start
  dom r := by
    unfold emit showWord
    split
    · rename_i hu; exact ready_pay _ hu
    · exact locator.nonneg _
  step := gate_step
  reveal := gate_reveal

end Hypercube.Word
