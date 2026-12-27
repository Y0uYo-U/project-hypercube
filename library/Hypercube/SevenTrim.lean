import Hypercube.StopAt
import Hypercube.SevenLaw

namespace Hypercube.Seven
open Word Finset StopAt

def order : List I := List.finRange 7

theorem complete : order.toFinset = (univ : Finset I) := by decide +kernel

theorem unique : order.Nodup := by decide +kernel

variable {k : ℕ}
abbrev Tagged (k : ℕ) := I → W (k+1) × ℕ

def heavy (T : ℚ) (x : Tagged k) (i : I) : Bool := decide (T < (x i).2)
def base (x : Tagged k) := (cuts k).keep fun i => (x i).1
def safe (T : ℚ) (x : Tagged k) := ∀ i ∈ base x, heavy T x i = false
instance (T : ℚ) (x : Tagged k) : Decidable (safe T x) := by unfold safe; infer_instance

def stop (T : ℚ) (x : Tagged k) := takeTo (heavy T x) order 4
def select (T : ℚ) (x : Tagged k) := if safe T x then base x else stop T x
def output (T : ℚ) (x : Tagged k) :=
  if safe T x then gate k (fun i => (x i).1) else fun _ => false

theorem forced (T : ℚ) (x y : Tagged k) (hn : ¬safe T x)
    (h : ∀ i ∈ stop T x, x i = y i) : ¬safe T y := by
  obtain ha | hb := (StopAt.count (heavy T x) order unique 4).2
  · intro hs
    let S := red (heavy T x) (stop T x)
    have hdis : Disjoint S (base y) := by
      apply disjoint_left.mpr
      intro i hi hy
      obtain ⟨hs',hc⟩ := mem_filter.mp hi
      have hc' : heavy T x i = heavy T y i := by simp [heavy,h i hs']
      rw [hc',hs i hy] at hc
      contradiction
    have hsum := card_le_univ (S ∪ base y)
    rw [card_union_of_disjoint hdis,Fintype.card_fin] at hsum
    have hm : 4 ≤ (base y).card := width_min _
    have : S.card = 4 := ha
    omega
  · rw [complete] at hb
    have he : x = y := funext fun i => h i (by rw [stop,hb]; exact mem_univ i)
    rwa [← he]

def trim (k : ℕ) (T : ℚ) : VariableCut (output (k := k) T) where
  keep := select T
  stable x y h := by
    by_cases hx : safe T x
    · rw [select,if_pos hx] at h
      obtain ⟨ha,hb⟩ := (cuts k).stable (fun i => (x i).1) (fun i => (y i).1)
        (fun i hi => congrArg Prod.fst (h i hi))
      change base x = base y at ha
      have hy : safe T y := by
        intro i hi
        rw [← ha] at hi
        have he : heavy T x i = heavy T y i := by simp [heavy,h i hi]
        rw [← he]; exact hx i hi
      simp only [select,output,hx,hy,if_true,ha,hb,and_self]
    · rw [select,if_neg hx] at h
      have hy := forced T x y hx h
      have he : stop T x = stop T y :=
        StopAt.stable _ _ _ _ (fun i hi => by simp [heavy,h i hi])
      simp only [select,output,if_neg hx,if_neg hy,he,and_self]

theorem heavy_le (T : ℚ) (x : Tagged k) :
    (red (heavy T x) (select T x)).card ≤ 4 := by
  by_cases h : safe T x
  · have he : red (heavy T x) (base x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      rw [h i ha] at hb
      contradiction
    rw [select,if_pos h,he]; decide
  · rw [select,if_neg h]
    exact (StopAt.count _ _ unique _).1

theorem clip_total {T : ℚ} (ht : 0 ≤ T) (x : Tagged k)
    (h : ∀ i, ((x i).2:ℚ) ≤ 16*T) :
    ∑ i ∈ select T x, ((x i).2:ℚ) ≤ 67*T := by
  have he (i : I) : ((x i).2:ℚ) ≤ T+(if heavy T x i then 15*T else 0) := by
    unfold heavy
    simp only [decide_eq_true_eq]
    split
    · linarith [h i]
    · linarith
  have hs : ((select T x).card:ℚ) ≤ 7 := by
    exact_mod_cast (card_le_univ (select T x) : (select T x).card ≤ 7)
  have hh : ((red (heavy T x) (select T x)).card:ℚ) ≤ 4 := by exact_mod_cast heavy_le T x
  apply le_trans (sum_le_sum (fun i _ => he i))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold red at hh
  linarith only [mul_le_mul_of_nonneg_right hs ht,mul_le_mul_of_nonneg_right hh ht]

end Hypercube.Seven
