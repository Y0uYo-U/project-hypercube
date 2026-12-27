import Hypercube.Prune
import Hypercube.Equal

namespace Hypercube
open Finset Function Tree Optimum

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {f : Cube I → Bool} {g : Cube J → Bool} {a b : ℚ}

omit [Fintype J] in
theorem all_step (A : ExactData f a) (B : Certificate g b) :
    Step b (fun r => extVal (vec B.m r) A.p + excess B.m B.p r) := by
  rintro r ⟨i,j⟩ h
  have hv : ∀ k, |vec B.m r k| ≤ 1 := fun k => B.bound (block r k)
  have he := ext_step A.step hv i (vec_other B r i j false) (vec_other B r i j true)
    (vec_fair B r i j h)
  have hp := B.step (block r i) j h
  dsimp only
  rw [excess_eq,excess_eq]
  simp only [vec,block_self] at he ⊢
  linarith

omit [DecidableEq I] in
theorem supported (B : Certificate g b) (r : Face (I × J)) (s : Face I)
    (hx : mass (vec B.m r) s ≠ 0) (x : Cube I) :
    ∃ z : Cube (I × J), (fun i => g (block (fill r z) i)) = fill s x := by
  obtain ⟨z,hz⟩ := lift_outer r g (fill s x)
  refine ⟨z,hz.trans ?_⟩
  funext i
  change (factored r g i).getD (fill s x i) = fill s x i
  unfold factored
  split
  · rename_i hc
    let y := g (fill (block r i) (fun _ => false))
    have he : vec B.m r i = sign y := by
      rw [vec,← B.mean,condAvg]
      simp only [hc,avg_const,y]
    have hw : wt (vec B.m r i) (s i) ≠ 0 :=
      fun e => hx (prod_eq_zero (mem_univ i) e)
    rw [he] at hw
    simp only [fill,wt_exact y (s i) hw,Option.getD_some]
    rfl
  · rfl

theorem exact_lower (A : ExactData f a) (B : Certificate g b)
    (t : Tree (I × J) Bool) (ht : t.eval = comp f g) : a ≤ b * cost t := by
  let pay : Cube (I × J) → Bool → ℚ := fun _ _ => a
  let ok : Cube (I × J) → Bool → Prop := fun x z => z = comp f g x
  let p (r : Face (I × J)) := extVal (vec B.m r) A.p + excess B.m B.p r
  have hs : p blank = 0 := by
    have h : vec B.m (blank : Face (I × J)) = fun i => center (blank i) := by
      funext i; exact B.m_blank
    have e : excess B.m B.p (blank : Face (I × J)) = 0 := by
      change (∑ _ : I, (B.p blank - |B.m blank|)) = 0
      simp [B.p_blank,B.m_blank]
    unfold p
    rw [h,extVal_point,A.zero,e,add_zero]
  have leaf (r : Face (I × J)) (o : Bool) (h : ∀ x, ok (fill r x) o) :
      condAvg r (fun x => pay x o) ≤ p r := by
    simp only [condAvg,pay,avg_const,p]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => sub_nonneg.mpr (B.dom _))
    conv_lhs => rw [← extVal_const (vec B.m r) a]
    unfold extVal
    apply sum_le_sum
    intro s _
    by_cases hz : mass (vec B.m r) s = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left (A.done s ?_) (mass_nonneg (fun i => B.bound (block r i)) _)
    intro x y
    obtain ⟨u,hu⟩ := supported B r s hz x
    obtain ⟨v,hv⟩ := supported B r s hz y
    rw [← hu,← hv]
    exact (h u).symm.trans (h v)
  have h := global_gain b B.rate_nonneg pay ok p (all_step A B) leaf t blank
    (fun x => congrFun ht x)
  rw [condAvg_blank,hs] at h
  unfold gain pay at h
  rw [avg_sub,avg_const,avg_scale] at h
  exact sub_nonpos.mp h

/-- A sharp inner tree has exact multiplicativity with every Boolean outer
function, even when that outer function is unbalanced or constant. -/
theorem Sharp.any_outer (B : Sharp g b) (hf : IsA f a) :
    IsA (comp f g) (a*b) := by
  obtain ⟨A⟩ := exact_data hf
  refine ⟨⟨A.t.plug B.tree,?_,?_⟩,?_⟩
  · funext x
    rw [eval_plug,A.exact,B.computes]; rfl
  · have hm : avg (fun y => sign (B.tree.eval y)) = 0 := by
      rw [B.computes]; exact B.low.zero_mean
    rw [cost_plug A.t B.tree hm A.clean,A.length,B.value]
  · intro t ht
    have h := exact_lower A B.low t ht
    rw [one_div,← div_eq_inv_mul] at h
    exact (le_div_iff₀ B.positive).mp h

theorem Equal.any_outer (k : ℕ) (hk : 3 ≤ k) (f : Cube I → Bool) :
    IsA (comp f (Equal.H k)) (value f blank * (k+5/2)) :=
  (Equal.sharp k hk).any_outer (attained f)

theorem Six.any_outer (f : Cube I → Bool) :
    IsA (comp f Six.gate) (value f blank * (13/4)) :=
  Six.tight.sharp.any_outer (attained f)

end Hypercube
