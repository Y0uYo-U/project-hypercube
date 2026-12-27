import Hypercube.Abstain
namespace Hypercube.Abstain
open Finset Optimum
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Cube J → Bool} {c : ℚ}

theorem sign_margin {X : Type} [Fintype X] (z : X → ℚ)
    (h : ∀ x, z x ≤ 1) (y : X) (hy : z y = -1) :
    ∑ x, z x ≤ (Fintype.card X : ℚ) - 2 := by
  classical
  have he := sum_le_sum (s := univ.erase y) (fun x _ => h x)
  have hz := sum_erase_add (univ : Finset X) (fun _ => (1:ℚ)) (mem_univ y)
  conv_rhs at hz => rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [← sum_erase_add _ z (mem_univ y),hy]
  linarith

theorem margin (r : Face J) (h : ¬mono g r) :
    |mean g r| * (Fintype.card (Cube J) : ℚ) ≤ Fintype.card (Cube J) - (2:ℚ) := by
  let z := fun x => sign (g (fill r x))
  have lo : ∃ y, z y = -1 := by
    by_contra! hn
    apply h
    have hz (x : Cube J) : g (fill r x) = true := by
      cases e : g (fill r x)
      · exact (hn x (by simp [z,sign,e])).elim
      · rfl
    exact fun x y => (hz x).trans (hz y).symm
  have hi : ∃ y, z y = 1 := by
    by_contra! hn
    apply h
    have hz (x : Cube J) : g (fill r x) = false := by
      cases e : g (fill r x)
      · rfl
      · exact (hn x (by simp [z,sign,e])).elim
    exact fun x y => (hz x).trans (hz y).symm
  obtain ⟨x,hx⟩ := lo
  obtain ⟨y,hy⟩ := hi
  have hbound (x : Cube J) : |z x| ≤ 1 := (abs_sign _).le
  have hu := sign_margin z (fun x => (le_abs_self _).trans (hbound x)) x hx
  have hd := sign_margin (fun i => -z i) (fun x => (neg_le_abs _).trans (hbound x)) y (by simp [hy])
  rw [sum_neg_distrib] at hd
  have hp : (0:ℚ) < Fintype.card (Cube J) := by exact_mod_cast Fintype.card_pos
  change |((∑ x, z x)/ (Fintype.card (Cube J) : ℚ))| * _ ≤ _
  rw [abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',abs_le]
  exact ⟨by linarith,hu⟩

noncomputable def profile (ha : IsA g c) (hc : 0 < c) (h : fairPrice g c) : Profile g c :=
  let t := (exact_data ha).some
  ⟨fun r => c-price ha r,hc,sub_eq_zero.mpr (start ha h).symm,
    fun r => sub_nonneg.mpr (price_le ha r),step ha,t.t,t.clean,t.exact,t.length⟩

theorem enough (ha : IsA g c) (hc : 0 < c) (h : fairPrice g c) (k : ℕ)
    (hk : (Fintype.card (Cube J) : ℚ)*c ≤ 2*(c+k)) :
    (profile ha hc h).Enough k := by
  intro r
  change |mean g r| * (c+k) ≤ c-price ha r+k
  by_cases hm : mono g r
  · rw [mean_known r hm,one_mul]
    linarith [success ha r hm]
  have hv := mul_le_mul_of_nonneg_right (margin r hm) (show (0:ℚ) ≤ c+k by positivity)
  have hp : (0:ℚ) < Fintype.card (Cube J) := by exact_mod_cast Fintype.card_pos
  have hu : |mean g r| * (c+k) ≤ k := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  exact hu.trans (le_add_of_nonneg_left (sub_nonneg.mpr (price_le _ _)))

theorem sufficient (ha : IsA g c) (hc : 0 < c) (h : fairPrice g c) (k : ℕ)
    (hk : (Fintype.card (Cube J) : ℚ)*c ≤ 2*(c+k)) :
    Nonempty (Sharp (masked g : Cube (J ⊕ Fin k) → Bool) (c+k)) := by
  have he := enough ha hc h k hk
  have hn := (profile ha hc h).sharp (J := Fin k) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hn
  exact ⟨hn⟩

theorem all_outer (ha : IsA g c) (hc : 0 < c) (h : fairPrice g c) (k : ℕ)
    (hk : (Fintype.card (Cube J) : ℚ)*c ≤ 2*(c+k)) (f : Cube I → Bool) :
    IsA (comp f (masked g : Cube (J ⊕ Fin k) → Bool)) (value f blank * (c+k)) := by
  obtain ⟨B⟩ := sufficient ha hc h k hk
  exact B.any_outer (attained f)

end Hypercube.Abstain
