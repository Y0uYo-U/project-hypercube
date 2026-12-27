import Hypercube.Enough
import Hypercube.JoinTree

namespace Hypercube.Disjoin
open Finset Function Tree
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def disj (x : Cube I) := decide (∃ i, x i = true)
def zeroProb (n : ℕ) := (1/2:ℚ)^n
def failure (g : Cube I → Bool) := avg (fun x => if g x then (0:ℚ) else 1)

theorem failure_disj (I : Type) [Fintype I] [DecidableEq I] :
    failure (disj : Cube I → Bool) = zeroProb (Fintype.card I) := by
  have he (x : Cube I) : (if disj x then (0:ℚ) else 1) =
      if (fun _ : I => false) = x then 1 else 0 := by
    by_cases h : ∃ i, x i = true
    · have hx : (fun _ : I => false) ≠ x := by
        obtain ⟨i,hi⟩ := h
        intro e
        have := congrFun e i
        simp [hi] at this
      simp [disj,h,hx]
    · have hx : (fun _ : I => false) = x := by
        funext i
        cases hv : x i
        · rfl
        · exact (h ⟨i,hv⟩).elim
      rw [if_pos hx]
      simp [disj,h]
  simp [failure,he,avg,Cube,zeroProb]

theorem failure_comp (I : Type) [Fintype I] [DecidableEq I] {g : Cube J → Bool}
    (h : avg (fun x => sign (g x)) = 0) :
    failure (comp (disj : Cube I → Bool) g) = zeroProb (Fintype.card I) := by
  have hf : failure g = 1/2 := by
    unfold failure
    rw [avg_if_fair _ h]; norm_num
  let e : (I → Cube J) ≃ Cube (I × J) := ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  let z := fun y => if g y then (0:ℚ) else 1
  have he (x : I → Cube J) : (if comp disj g (e x) then (0:ℚ) else 1) =
      ∏ i, z (x i) := by
    change (if disj (fun i => g (x i)) then (0:ℚ) else 1) = _
    by_cases hl : ∃ i, g (x i) = true
    · obtain ⟨i,hi⟩ := hl
      rw [prod_eq_zero (mem_univ i) (by simp [z,hi])]
      simp [disj,show ∃ j, g (x j) = true from ⟨i,hi⟩]
    · push Not at hl
      simp [disj,z,hl]
  unfold failure
  rw [← avg_equiv e]
  simp only [he,avg]
  have hs := Fintype.prod_sum (κ := fun _ : I => Cube J) (fun _ y => z y)
  have hx : (∑ y, z y)/(Fintype.card (Cube J) : ℚ) = 1/2 := hf
  rw [← hs,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,← div_pow,hx]
  rfl

def seenOne (r : Face I) : ℚ := if ∃ i, r i = some true then 2 else 0

theorem seen_step : Step 1 (seenOne (I := I)) := by
  intro r i hi
  have ht : ∃ j, update r i (some true) j = some true := ⟨i,update_self ..⟩
  unfold seenOne
  rw [if_pos ht]
  by_cases hs : ∃ j, r j = some true
  · rw [if_pos hs]; split <;> norm_num
  · have hn : ¬∃ j, update r i (some false) j = some true := by
      rintro ⟨j,hj⟩
      by_cases he : j = i
      · subst j; simp at hj
      · rw [update_of_ne he] at hj; exact hs ⟨j,hj⟩
    rw [if_neg hs,if_neg hn]; norm_num

theorem disj_lower (t : Tree I Bool) (ht : t.eval = disj) :
    2*(1-zeroProb (Fintype.card I)) ≤ cost t := by
  let pay : Cube I → Bool → ℚ := fun _ b => if b then 2 else 0
  let ok : Cube I → Bool → Prop := fun x b => b = disj x
  have leaf (r : Face I) (b : Bool) (h : ∀ x, ok (fill r x) b) :
      condAvg r (fun x => pay x b) ≤ seenOne r := by
    simp only [pay,condAvg,avg_const]
    cases b
    · change (0:ℚ) ≤ seenOne r; unfold seenOne; split <;> norm_num
    · have hh : disj (fill r (fun _ => false)) = true := (h _).symm
      obtain ⟨i,hi⟩ := of_decide_eq_true hh
      have hv : r i = some true := by
        rcases e : r i with _|(_|_) <;> simp [fill,e] at hi
        rfl
      rw [seenOne,if_pos (show ∃ i, r i = some true from ⟨i,hv⟩)]
      norm_num
  have hg := global_gain 1 (by norm_num) pay ok seenOne seen_step leaf t blank
    (fun x => congrFun ht x)
  have hs (x : Cube I) : pay x (t.eval x) = 2*(1-(if disj x then (0:ℚ) else 1)) := by
    rw [ht]
    cases disj x <;> norm_num [pay]
  have hz : seenOne (blank : Face I) = 0 := by simp [seenOne,blank]
  rw [condAvg_blank,hz] at hg
  unfold gain at hg
  simp only [hs,one_mul,avg_sub,avg_scale,avg_const] at hg
  rw [← failure_disj I]
  exact sub_nonpos.mp hg

def search : List I → Tree I Bool
  | [] => .leaf false
  | i::l => .ask i (search l) (.leaf true)

omit [Fintype I] [DecidableEq I] in
theorem search_eval (l : List I) (x : Cube I) :
    (search l).eval x = true ↔ ∃ i ∈ l, x i = true := by
  induction l with
  | nil => simp [search,Tree.eval]
  | cons j l ih =>
    cases he : x j <;> simp [search,Tree.eval,he,ih]

omit [Fintype I] [DecidableEq I] in
theorem search_clean (l : List I) (h : l.Nodup) :
    (search l).once ∧ ∀ i ∉ l, (search l).avoids i := by
  induction l with
  | nil => simp [search,Tree.once,Tree.avoids]
  | cons x l ih =>
    obtain ⟨hh,hn⟩ := List.nodup_cons.mp h
    obtain ⟨ho,ha⟩ := ih hn
    simp [search,Tree.once,Tree.avoids,ha x hh,ho]
    intro i h hi
    exact ⟨h,ha i hi⟩

omit [Fintype I] [DecidableEq I] in
theorem search_len (l : List I) : (search l).expLen = 2*(1-zeroProb l.length) := by
  induction l with
  | nil => norm_num [search,expLen,zeroProb]
  | cons x l ih => rw [search,expLen,expLen,ih,List.length_cons]; unfold zeroProb; rw [pow_succ]; ring

noncomputable def solve (I : Type) [Fintype I] : Tree I Bool := search univ.toList

theorem solves (I : Type) [Fintype I] [DecidableEq I] : (solve I).eval = disj := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [solve,search_eval,disj]

theorem clean (I : Type) [Fintype I] : (solve I).once :=
  (search_clean _ (nodup_toList _)).1

theorem length (I : Type) [Fintype I] :
    (solve I).expLen = 2*(1-zeroProb (Fintype.card I)) := by simp [solve,search_len]

theorem exact_cost (I : Type) [Fintype I] [DecidableEq I] :
    IsA (disj : Cube I → Bool) (2*(1-zeroProb (Fintype.card I))) :=
  ⟨⟨solve I,solves I,(cost_once _ (clean I)).trans (length I)⟩,disj_lower⟩

end Hypercube.Disjoin
