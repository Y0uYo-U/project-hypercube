import Hypercube.DilutePrice

namespace Hypercube.Dilute
open Function Finset
variable {v d : ℚ} {kind : Bool}

/-- true represents query vs partition; false represents partition vs local. -/
def Gap (kind : Bool) (v d : ℚ) := ∃ (n : ℕ) (f : Cube (Fin n) → Bool), Balanced f ∧
  match kind with
  | true => ALower f v ∧ ∃ P : VariableCut f, P.size ≤ d
  | false => SCLower f v ∧ ∃ L : Local f, L.size ≤ d

theorem advance (h : Gap kind v d) : Gap kind (v/2) ((3+d)/2) := by
  obtain ⟨n,f,hb,hw⟩ := h
  let e := Fintype.equivFin (Bool ⊕ Fin n)
  refine ⟨_,_,(balanced hb).renameBy e,?_⟩
  cases kind with
  | true =>
    obtain ⟨hl,P,hp⟩ := hw
    refine ⟨(query_low hl).renameBy e,(liftCut P).renameBy e,?_⟩
    rw [VariableCut.size_rename,cut_price]
    linarith only [hp]
  | false =>
    obtain ⟨hl,L,hp⟩ := hw
    refine ⟨(partition_low hl).renameBy e,(liftLocal L).renameBy e,?_⟩
    rw [Local.size_rename,local_price]
    linarith only [hp]

theorem relax (h : Gap kind v d) {d' : ℚ} (hd : d ≤ d') : Gap kind v d' := by
  obtain ⟨n,f,hb,hw⟩ := h
  refine ⟨n,f,hb,?_⟩
  cases kind <;> obtain ⟨hl,P,hp⟩ := hw <;> exact ⟨hl,P,hp.trans hd⟩

theorem iterate (h : Gap kind v d) (m : ℕ) : Gap kind (v/2^m) (3+d/2^m) := by
  induction m with
  | zero =>
    simp only [pow_zero,div_one]
    exact relax h (by linarith)
  | succ m ih =>
    rw [pow_succ,← div_div,← div_div]
    convert advance ih using 1
    ring

theorem dyadic (hd : 1 ≤ d) : ∃ m : ℕ, d ≤ 2^m ∧ 2^m < 2*d := by
  have ht : ∃ m : ℕ, d ≤ 2^m := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt d (show (1:ℚ) < 2 by norm_num)
    exact ⟨i,hi.le⟩
  let m := Nat.find ht
  refine ⟨m,Nat.find_spec ht,?_⟩
  cases he : m with
  | zero => rw [pow_zero]; linarith
  | succ i =>
    have hi : i < Nat.find ht := by change i < m; rw [he]; exact Nat.lt_succ_self _
    have hi' : (2:ℚ)^i < d := lt_of_not_ge (Nat.find_min ht hi)
    rw [pow_succ]
    linarith only [hi']

theorem keep_four (h : Gap kind v d) (hd : 1 ≤ d)
    {K : ℚ} (hk : 0 ≤ K) (hv : 2*K*d < v) :
    ∃ w : ℚ, K < w ∧ Gap kind w 4 := by
  obtain ⟨m,hm,hl⟩ := dyadic hd
  have hp : (0:ℚ) < 2^m := by positivity
  refine ⟨_,(lt_div_iff₀ hp).mpr ?_,relax (iterate h m) ?_⟩
  · linarith only [hv,mul_le_mul_of_nonneg_left hl.le hk]
  · linarith only [(div_le_one hp).mpr hm]

theorem from_six (h : ℕ) : Gap true ((13/4)^h) (3^h) := by
  let B := Six.tight.powered Six.solve_once h
  let P : VariableCut (power Six.gate h) := ⟨B.faces.keep,B.faces.stable⟩
  refine ⟨_,_,B.low.balanced,B.exact_cost.2,P,?_⟩
  simp [VariableCut.size,P,B.faces.size]

theorem from_local (h : ℕ) : Gap false ((3411968/5)^h) (678912^h) := by
  obtain ⟨f,hb,hl,L,hp⟩ := LocalGap.family h
  exact ⟨_,f,hb,hl,L,hp.le⟩

theorem query_gaps (K : ℚ) (hk : 0 ≤ K) : ∃ w : ℚ, K < w ∧ Gap true w 4 := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (2*K) (show (1:ℚ) < 13/12 by norm_num)
  apply keep_four (from_six h) (one_le_pow₀ (by norm_num)) hk
  have hz := mul_lt_mul_of_pos_right hh (show (0:ℚ) < 3^h by positivity)
  rw [← mul_pow] at hz
  norm_num at hz
  exact hz

theorem partition_gaps (K : ℚ) (hk : 0 ≤ K) : ∃ w : ℚ, K < w ∧ Gap false w 4 := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (2*K) (show (1:ℚ) < 196/195 by norm_num)
  apply keep_four (from_local h) (one_le_pow₀ (by norm_num)) hk
  have hz := mul_lt_mul_of_pos_right hh (show (0:ℚ) < 678912^h by positivity)
  rw [← mul_pow] at hz
  norm_num at hz
  exact hz

theorem no_query_bound (K : ℝ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool) (a : ℚ),
      Balanced f ∧ sc f ≤ 4 ∧ IsA f a ∧ K < (a:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt K
  obtain ⟨w,hw,n,f,hb,hl,P,hp⟩ := query_gaps N (Nat.cast_nonneg _)
  obtain ⟨a,ha⟩ : ∃ a, IsA f a := ⟨_,Optimum.attained f⟩
  refine ⟨n,f,a,hb,(sc_upper P.cover).trans ?_,ha,hN.trans ?_⟩
  · rw [VariableCut.size_cover]
    exact_mod_cast hp
  · obtain ⟨t,ht,hc⟩ := ha.1
    have hz : (N:ℚ) < a := by rw [← hc]; exact hw.trans_le (hl t ht)
    exact_mod_cast hz

theorem no_partition_bound (K : ℝ) :
    ∃ (n : ℕ) (f : Cube (Fin n) → Bool), Balanced f ∧ ell f ≤ 4 ∧ K < sc f := by
  obtain ⟨N,hN⟩ := exists_nat_gt K
  obtain ⟨w,hw,n,f,hb,hl,L,hp⟩ := partition_gaps N (Nat.cast_nonneg _)
  exact ⟨n,f,hb,L.upper.trans (by exact_mod_cast hp),
    hN.trans (lt_of_lt_of_le (by exact_mod_cast hw) hl.lower)⟩

end Hypercube.Dilute
