import Hypercube.Optimum
import Hypercube.VariableCover

/-! How often does a uniform random cell fix a given coordinate? -/
namespace Hypercube.Spread
open Function Finset

variable {I : Type} [Fintype I] [DecidableEq I] {f : Cube I → Bool}

def bit (P : Cover f) (i : I) (x : Cube I) : ℚ :=
  if i ∈ fixed (P.atInput x) then 1 else 0

def against (P : Cover f) (i : I) (b : Bool) (x : Cube I) : ℚ :=
  if P.atInput x i = some (!b) then 1 else 0

omit [Fintype I] in
theorem toggle (P : Cover f) (x : Cube I) (i : I) (b : Bool) :
    P.atInput (update x i false) i = none ↔ P.atInput (update x i b) i = none := by
  have go (z u : Bool) (hz : P.atInput (update x i z) i = none) :
      P.atInput (update x i u) i = none := by
    have he : Mem (P.atInput (update x i z)) (update x i u) := by
      intro j a hj
      by_cases h : j = i
      · subst j; simp [hz] at hj
      · simpa [h] using P.contains (update x i z) j a hj
    rw [← (P.constant _ _ he).1,hz]
  exact ⟨go _ _,go _ _⟩

theorem fair (P : Cover f) (i : I) (b : Bool) :
    avg (bit P i) = 2 * avg (against P i b) := by
  have h (x : Cube I) :
      (∑ z, bit P i (update x i z)) =
        2 * ∑ z, against P i b (update x i z) := by
    have eqn (z : Bool) :
        P.atInput (update x i z) i =
        if P.atInput (update x i false) i = none then none else some z := by
      split
      · exact (toggle P x i z).mp (by assumption)
      · rename_i hn
        cases e : P.atInput (update x i z) i with
        | none => exact (hn ((toggle P x i z).mpr e)).elim
        | some a =>
          have he := P.contains (update x i z) i a e
          simp only [update_self] at he
          rw [he]
    by_cases he : P.atInput (update x i false) i = none
    · have ht (z : Bool) := (toggle P x i z).mp he
      simp [bit,against,ht]
    · have ht (z : Bool) : P.atInput (update x i z) i = some z := by
        rw [eqn,if_neg he]
      cases b <;> norm_num [bit,against,ht]
  have h1 := sum_exchange i (fun x (_ : Bool) => bit P i x)
  have h2 := sum_exchange i (fun x (_ : Bool) => against P i b x)
  have he := sum_congr (s₁ := (univ : Finset (Cube I))) rfl (fun x _ => h x)
  rw [← mul_sum,h1,h2] at he
  simp only [Fintype.sum_bool,sum_add_distrib] at he
  unfold avg
  rw [← mul_div_assoc]
  exact congrArg (fun q : ℚ => q / Fintype.card (Cube I)) (by linarith)

def atom (z : Face I) (x : Cube I) : ℚ := if x ∈ fiber z then 1 else 0

theorem mean_atom (z : Face I) : avg (atom z) = 1/(2:ℚ)^width z := by
  have hw : width z ≤ Fintype.card I := card_le_univ _
  unfold avg atom
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_one,fiber_card,show Fintype.card (Cube I) = 2^Fintype.card I by simp [Cube]]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel hw,one_mul]

theorem conflict (P : Cover f) (y x : Cube I) :
    1 - atom (P.atInput y) x ≤
      ∑ i ∈ fixed (P.atInput y), against P i (y i) x := by
  have hn (i : I) (h : i ∈ fixed (P.atInput y)) : 0 ≤ against P i (y i) x := by
    unfold against; split <;> norm_num
  by_cases hx : x ∈ fiber (P.atInput y)
  · simpa [atom,hx] using sum_nonneg hn
  have ho : ∃ i ∈ fixed (P.atInput y), P.atInput x i = some (!(y i)) := by
    by_contra! h
    have he : Mem (P.atInput y) (fill (P.atInput x) y) := by
      intro i a hi
      have hy := P.contains y i a hi
      have hh := h i (by simp [hi])
      rw [← hy]
      unfold fill
      cases hv : P.atInput x i with
      | none => rfl
      | some b =>
        rw [hv] at hh
        generalize y i = z at hh ⊢
        cases b <;> cases z <;> simp_all only [Bool.not_true,Bool.not_false,ne_eq,
          not_true_eq_false,Option.getD_some]
    have hz := (P.constant y _ he).1.trans (P.constant x _ (mem_fill _ _)).1.symm
    exact hx ((fiber_iff _ _).mpr (by rw [hz]; exact P.contains x))
  obtain ⟨i,hi,he⟩ := ho
  apply le_trans _ (single_le_sum hn hi)
  simp [atom,hx,against,he]

theorem many (P : Cover f) (y : Cube I) :
    2*(1-1/(2:ℚ)^width (P.atInput y)) ≤
        ∑ i ∈ fixed (P.atInput y), avg (bit P i) := by
  have ht := avg_mono (conflict P y)
  rw [avg_sub,avg_const,mean_atom] at ht
  have he (i : I) : avg (bit P i) = 2 * avg (against P i (y i)) := fair P i (y i)
  simp_rw [he]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans ht
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]


def clean (r s : Face I) : Face I := fun i => if r i = none then s i else none

omit [Fintype I] [DecidableEq I] in
def residual (P : Cover f) (r : Face I) : Cover (fun x => f (fill r x)) where
  atInput x := clean r (P.atInput (fill r x))
  contains x i b h := by
    by_cases hi : r i = none
    · simpa [fill,hi] using P.contains (fill r x) i b (by simpa [clean,hi] using h)
    · simp [clean,hi] at h
  constant x y h := by
    have he : Mem (P.atInput (fill r x)) (fill r y) := by
      intro i b e
      cases hi : r i with
      | none =>
        simpa [fill,hi] using h i b (by simp [clean,hi,e])
      | some z => simpa [fill,hi] using P.contains (fill r x) i b e
    obtain ⟨ha,hb⟩ := P.constant _ _ he
    exact ⟨congrArg (clean r) ha,hb⟩

theorem fixed_clean (r s : Face I) :
    fixed (clean r s) = fixed s \ fixed r := by
  ext i
  cases h : r i <;> simp [clean,h]

theorem erase (r s : Face I) (i : I) (b : Bool) :
    fixed (clean (update r i (some b)) s) = (fixed (clean r s)).erase i := by
  ext j
  by_cases h : j = i
  · subst j; simp [clean]
  · simp [clean,h]

omit [DecidableEq I] in
theorem clear (P : Cover f) (x : Cube I) (hw : width (P.atInput x) = 0)
    (y : Cube I) : f x = f y := by
  change (fixed (P.atInput x)).card = 0 at hw
  have he := card_eq_zero.mp hw
  apply (P.constant _ _ ?_).2
  intro i b hi
  have hz : i ∈ fixed (P.atInput x) := by simp [hi]
  simp [he] at hz

end Hypercube.Spread
