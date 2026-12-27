import Hypercube.LocalMask
import Hypercube.PullPrice
import Hypercube.Powers

namespace Hypercube.LocalGap
open Function Finset
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {f : Cube I → Bool} {v : ℚ}

noncomputable def index (I : Type) [Fintype I] (h : ℕ) :
    Fin (Fintype.card I^h) × I ≃ Fin (Fintype.card I^(h+1)) :=
  (Equiv.prodComm ..).trans (powEquiv I h)

/-- Add levels at the bottom. The induction never needs a balanced
pair witness for the outer function, just its width lower bound. -/
noncomputable def stages (f : Cube I → Bool) :
    (h : ℕ) → Cube (Fin (Fintype.card I^h)) → Bool
  | 0 => project
  | h+1 => rename (index I h) (comp (stages f h) f)

theorem powered (B : Opposite f v Ω) (Q : Local f)
    (hb : avg (fun x => sign (f x)) = 0) (h : ℕ) :
    avg (fun x => sign (stages f h x)) = 0 ∧ SCLower (stages f h) (v^h) ∧
    ∃ L : Local (stages f h), L.size = Q.size^h := by
  induction h with
  | zero =>
    rw [pow_zero v,pow_zero Q.size]
    refine ⟨projection.low.zero_mean,?_,Local.all project,?_⟩
    · simpa only [Nat.cast_one] using (sc_exact projectionCut projectionWidth).2
    · change (Local.all project).size = 1
      rw [Local.all_size,Fintype.card_fin,Nat.cast_one]
  | succ h ih =>
    obtain ⟨hb',hs,L,hl⟩ := ih
    rw [stages,pow_succ' v,pow_succ Q.size]
    refine ⟨?_,(B.compose hs).renameBy (index I h),(L.compose Q).renameBy (index I h),?_⟩
    · exact (avg_equiv (pullback (index I h)) (fun x => sign (comp (stages f h) f x))).trans
        ((avg_push f hb (fun x => sign (stages f h x))).trans hb')
    · rw [Local.size_rename,Local.size_mul _ _ hb,hl]

theorem family_of_card {T M : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype M] [DecidableEq M] [Nonempty M]
    (hm : Fintype.card M = 7*Fintype.card T) (ht : Fintype.card T = replicas) (h : ℕ) :
    ∃ f : Cube (Fin (765952^h)) → Bool,
      Balanced f ∧ SCLower f ((3411968/5:ℚ)^h) ∧
      ∃ L : Local f, L.size = (678912:ℚ)^h := by
  have hn : Fintype.card (V T M) = 765952 := by
    simp [V,U,Fintype.card_sum,Fintype.card_prod,hm,ht,replicas]
  have hp : price T = 3411968/5 := by norm_num [price,ht,replicas]
  have hl : cheap T = 678912 := by norm_num [cheap,ht,replicas]
  obtain ⟨hb,hs,L,he⟩ := powered (witness hm ht) (gate_local T M) (masked_fair _) h
  rw [← hn]
  rw [hp] at hs
  rw [cheap_gate hm,hl] at he
  exact ⟨_,balanced_of_zero hb,hs,L,he⟩

theorem family (h : ℕ) :
    ∃ f : Cube (Fin (765952^h)) → Bool,
      Balanced f ∧ SCLower f ((3411968/5:ℚ)^h) ∧
      ∃ L : Local f, L.size = (678912:ℚ)^h :=
  family_of_card (T := Fin 69632) (M := Fin 487424) (by rw [Fintype.card_fin,Fintype.card_fin])
    (by rw [Fintype.card_fin]; rfl) h

/-- Every monochromatic partition is more expensive than K times
a single local certificate scheme, even for balanced functions. -/
theorem unbounded (K : ℚ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool) (L : Local f), Balanced f ∧ 0 < L.size ∧
      ∀ P : Cover f, K*L.size < scCost P := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt K (show (1:ℚ) < 196/195 by norm_num)
  obtain ⟨f,hb,hs,L,hl⟩ := family h
  refine ⟨_,f,L,hb,by rw [hl]; positivity,fun P => lt_of_lt_of_le ?_ (hs P)⟩
  rw [hl]
  have he := mul_lt_mul_of_pos_right hh (by positivity : (0:ℚ) < 678912^h)
  rw [← mul_pow] at he
  norm_num at he
  exact he

end Hypercube.LocalGap
