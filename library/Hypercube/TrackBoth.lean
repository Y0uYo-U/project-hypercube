import Hypercube.TrackGlue

namespace Hypercube.Renew
open Function Finset
variable {I J X H T Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    [Fintype H] [Nonempty H] [DecidableEq H] [AddCommGroup T] [Fintype T] [DecidableEq T]
    [AddCommGroup Z] {f : (I → H) → Y} (P : VariableCut f) (C : Code I T Z)
    {g : (J → X) → H × T} (B : VariableCut g) {L U : ℚ} {b d : ℕ}

abbrev ordinary := P.compose (B.map Prod.fst)
abbrev added := (partition P C).compose B

theorem extra_small (h : UniformWord B) (hv : tiny (ordinary P B) L)
    (hw : tiny B U) (hL : 1 ≤ L) (hU : 1 ≤ U) (b : ℕ) :
    tiny (added P C B) (extend L U b) := by
  intro t ht hh
  have hl := mul_nonneg ht (zero_le_one.trans hL)
  have hu := mul_nonneg ht (zero_le_one.trans hU)
  have he : t*L+t*U+t*U ≤ t*extend L U b := by
    unfold extend
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) b) hu]
  have hs := he.trans hh
  have ha := hv t ht (by linarith)
  have hc := hw t ht (by linarith)
  have hex : pgf (added P C B) (1+t) = pgf (ordinary P B) (1+t) * pgf B (1+t)^2 := by
    rw [pgf_compose _ h,pg,pgf_compose _ h.fst]
    rfl
  have nn {K W : Type} [Fintype K] [DecidableEq K] {a : (K → X) → W} (Q : VariableCut a) :
      0 ≤ pgf Q (1+t) := by
    rw [← avg_const (X := K → X) (0:ℚ),pgf]
    exact avg_mono fun x => by positivity
  rw [hex,sq,← mul_assoc]
  apply le_trans _ (R_mono (by linarith) he)
  apply le_trans _ (R_merge (add_nonneg hl hu) hu hs)
  have hr := le_trans (mul_le_mul ha hc (nn B) ((nn _).trans ha)) (R_merge hl hu (by linarith))
  exact mul_le_mul hr hc (nn B) ((mul_nonneg (nn _) (nn _)).trans hr)

omit [Fintype I] [Fintype J] [Nonempty X] [Fintype X] [Fintype H] [Nonempty H]
  [DecidableEq H] [Fintype T] [DecidableEq T] in
theorem extra_cap (A : Blank (I × J) X) (D : Blank J X) (hU : 1 ≤ U)
    (ha : ∀ x, ((A.keep x).card:ℚ) ≤ 16*cap L d)
    (hd : ∀ x, ((D.keep x).card:ℚ) ≤ 16*cap U (d+b))
    (x : Input I J X) : (((glue A D).keep x).card:ℚ) ≤ 16*cap (extend L U b) d := by
  simp only [glue,bundle_size,Nat.cast_add]
  linarith only [cap_add L U hU b d,ha (x ∘ reg),hd (x ∘ aux false),hd (x ∘ aux true)]

omit [Fintype I] [Fintype J] [Nonempty X] [Fintype X] [Fintype H] [Nonempty H]
  [DecidableEq H] [Fintype T] [DecidableEq T] in
theorem extra_ok (A : Blank (I × J) X) (D : Blank J X) (hU : 1 ≤ U)
    (x : Input I J X) (ha : smallCell (ordinary P B) A L d (x ∘ reg))
    (hf : smallCell B D U (d+b) (x ∘ aux false))
    (ht : smallCell B D U (d+b) (x ∘ aux true)) :
    smallCell (added P C B) (glue A D) (extend L U b) d x := by
  rw [smallCell,added,decomposes]
  constructor
  · change bundle ((ordinary P B).keep (x ∘ reg)) _ _ = _
    rw [ha.1,hf.1,ht.1]; rfl
  rw [bundle_size,Nat.cast_add,Nat.cast_add]
  linarith only [ha.2,hf.2,ht.2,cap_add L U hU b d]

omit [Fintype I] [Fintype J] [Nonempty X] [Fintype X] [Fintype H] [Nonempty H]
  [DecidableEq H] [Fintype T] [DecidableEq T] in
theorem extra_miss (A : Blank (I × J) X) (D : Blank J X) (hU : 1 ≤ U) (x : Input I J X) :
    miss (added P C B) (glue A D) (extend L U b) d x ≤
      miss (ordinary P B) A L d (x ∘ reg) + miss B D U (d+b) (x ∘ aux false) +
        miss B D U (d+b) (x ∘ aux true) := by
  have ha := extra_ok P C B A D (L := L) (d := d) (b := b) hU x
  unfold miss
  split_ifs <;> norm_num
  all_goals grind

theorem merge (h : UniformWord B) (hL : 1 ≤ L) (hU : 1 ≤ U) (hb : 1 ≤ b)
    (hr : Ready (ordinary P B) L d (3/4*tax d))
    (hx : Ready B U (d+b) (tax (d+b))) :
    Ready (added P C B) (extend L U b) d (tax d) := by
  obtain ⟨hs,A,ha,hj⟩ := hr
  obtain ⟨hp,D,hd,hk⟩ := hx
  refine ⟨extra_small P C B h hs hp hL hU b,glue A D,extra_cap A D hU ha hd,?_⟩
  apply le_trans (avg_mono (extra_miss P C B A D hU))
  rw [three (miss (ordinary P B) A L d) (miss B D U (d+b))]
  linarith only [hj,hk,tax_add b d hb]

end Hypercube.Renew
