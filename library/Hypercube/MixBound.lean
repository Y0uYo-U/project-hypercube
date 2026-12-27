import Hypercube.Approx
import Hypercube.Envelope
import Mathlib.Data.Real.Archimedean

namespace Hypercube.Spread
open Function Finset Optimum

variable {I : Type} [Fintype I] [DecidableEq I] {f g : Cube I → Bool}

theorem smaller (n : ℕ) : scale n ≤ price (n+1) := by
  unfold scale
  split
  · rename_i h
    subst n
    norm_num [price]
  exact price_mono (by omega) (by omega)

theorem high (P : Cover f) (n : ℕ) :
    ∃ t, cost t ≤ scale n * (scCost P - 2*((n:ℚ)+1)*err f t) ∧
      2*((n:ℚ)+1)*err f t ≤ scCost P ∧
      cost t ≤ price (n+1) * (scCost P - 2*((n:ℚ)+1)*err f t) := by
  obtain ⟨t,ht,he⟩ := rate P n
  exact ⟨t,ht,he,ht.trans (mul_le_mul_of_nonneg_right (smaller _) (sub_nonneg.mpr he))⟩

theorem interp {s p h x y a b : ℝ} (hx : h < x) (hy : y ≤ h)
    (ha : a ≤ s-p*x) (hb : b ≤ s-p*y) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q*x+(1-q)*y = h ∧ q*a+(1-q)*b ≤ s-p*h := by
  have h0 := sub_pos.mpr (hy.trans_lt hx)
  let q := (h-y)/(x-y)
  have hn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hy) h0.le
  have hq : q ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hd : q*(x-y) = h-y := div_mul_cancel₀ _ h0.ne'
  have he : q*x+(1-q)*y = h := by linarith only [hd]
  refine ⟨q,hn,hq,he,?_⟩
  rw [← he]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hn)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq))).trans_eq (by ring)

theorem early (S η : ℝ) (hη : 0 < η) : S/2 ≤ S^2/(16*η)+2*η := by
  apply sub_le_iff_le_add.mp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (S-4*η),sq_nonneg η]

theorem approx (P : Cover f) (η : ℝ) (hη : 0 < η) :
    ∃ (q : ℝ) (t u : Tree I Bool), 0 ≤ q ∧ q ≤ 1 ∧
      q*(err f t : ℝ)+(1-q)*(err f u : ℝ) ≤ η ∧
      q*(cost t : ℝ)+(1-q)*(cost u : ℝ) ≤ (scCost P : ℝ)^2/(16*η)+2*η := by
  classical
  choose t ht he hp using high P
  have good : ∃ n : ℕ, (err f (t n) : ℝ) ≤ η := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((scCost P : ℝ)/(2*η))
    rw [div_lt_iff₀ (by positivity)] at hn
    have hx : 2*((n:ℝ)+1)*(err f (t n) : ℝ) ≤ scCost P := by exact_mod_cast he n
    refine ⟨n,?_⟩
    by_contra! h
    linarith only [hn,hx,hη,mul_lt_mul_of_pos_left h
      (by positivity : 0 < 2*((n:ℝ)+1))]
  have hh := Nat.find_spec good
  have hl {k : ℕ} (hk : k < Nat.find good) : η < (err f (t k) : ℝ) :=
    lt_of_not_ge (Nat.find_min good hk)
  cases hn : Nat.find good with
  | zero =>
    rw [hn] at hh
    refine ⟨1,t 0,t 0,by norm_num,le_rfl,by simpa using hh,?_⟩
    have hv : cost (t 0) ≤ scCost P/2 := by
      have hu := ht 0
      norm_num [scale] at hu
      linarith [nonneg_err f (t 0)]
    simp only [one_mul,sub_self,zero_mul,add_zero]
    exact le_trans (by exact_mod_cast hv) (early _ _ hη)
  | succ k =>
    rw [hn] at hh
    have hk := hl (k := k) (by omega)
    have lo : cost (t (k+1)) ≤ price (k+1) *
        (scCost P - 2*((k:ℚ)+1)*err f (t (k+1))) := by
      have hu := ht (k+1)
      rw [scale,if_neg (Nat.succ_ne_zero _)] at hu
      apply hu.trans
      apply mul_le_mul_of_nonneg_left _ (price_pos (Nat.succ_pos k)).le
      push_cast
      linarith [nonneg_err f (t (k+1))]
    let p : ℝ := (price (k+1) : ℝ)
    have h1 : (cost (t k) : ℝ) ≤ p*(scCost P - 2*((k:ℝ)+1)*(err f (t k) : ℝ)) := by
      unfold p
      exact_mod_cast hp k
    have h2 : (cost (t (k+1)) : ℝ) ≤
        p*((scCost P : ℝ) - 2*((k:ℝ)+1)*(err f (t (k+1)) : ℝ)) := by
      unfold p
      exact_mod_cast lo
    obtain ⟨q,hq,hq',hb,hc⟩ := interp (s := p*scCost P) (p := p*(2*((k:ℝ)+1)))
      (a := (cost (t k) : ℝ)) (b := (cost (t (k+1)) : ℝ)) hk hh
      (by linarith only [h1]) (by linarith only [h2])
    refine ⟨q,t k,t (k+1),hq,hq',hb.le,hc.trans ?_⟩
    have hu := envelope (k+1) (Nat.succ_pos k) (scCost P) η hη
    rw [Nat.cast_add,Nat.cast_one] at hu
    unfold p
    linarith only [hu]


def disagreement (f g : Cube I → Bool) :=
  avg fun x => if f x = g x then (0:ℚ) else 1

theorem union (f g : Cube I → Bool) (t : Tree I Bool) :
    err f t ≤ disagreement f g + err g t := by
  unfold err disagreement
  rw [← avg_add]
  apply avg_mono
  intro x
  cases f x <;> cases g x <;> cases t.eval x <;> norm_num

theorem noisy (f : Cube I → Bool) (P : Cover g) (η : ℝ) (hη : 0 < η) :
    ∃ (q : ℝ) (t u : Tree I Bool), 0 ≤ q ∧ q ≤ 1 ∧
      q*(err f t : ℝ)+(1-q)*(err f u : ℝ) ≤ (disagreement f g : ℝ)+η ∧
      q*(cost t : ℝ)+(1-q)*(cost u : ℝ) ≤ (scCost P : ℝ)^2/(16*η)+2*η := by
  obtain ⟨q,t,u,hq,hl,he,hc⟩ := approx P η hη
  refine ⟨q,t,u,hq,hl,?_,hc⟩
  have ht : (err f t : ℝ) ≤ (disagreement f g : ℝ)+err g t := by exact_mod_cast union f g t
  have hu : (err f u : ℝ) ≤ (disagreement f g : ℝ)+err g u := by exact_mod_cast union f g u
  linarith only [he,mul_le_mul_of_nonneg_left ht hq,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl)]

theorem witness_width (P : Cover f) {η A : ℝ} (hη : 0 < η)
    (bound : ∀ (q : ℝ) (t u : Tree I Bool), 0 ≤ q → q ≤ 1 →
      q*(err f t : ℝ)+(1-q)*(err f u : ℝ) ≤ η →
      A ≤ q*(cost t : ℝ)+(1-q)*(cost u : ℝ)) :
    16*η*(A-2*η) ≤ (scCost P : ℝ)^2 := by
  obtain ⟨q,t,u,hq,hl,he,hc⟩ := approx P η hη
  have hw := (bound q t u hq hl he).trans hc
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm] at hw
  exact hw

end Hypercube.Spread
