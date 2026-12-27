import Hypercube.Pulse

namespace Hypercube.Probe
open Function Finset Disjoin

structure Params (L u : ℚ) : Prop where
  low : 2 ≤ L
  lo : 1/2 ≤ u
  hi : u < 1
  unit : L*(1-u)=1

structure State (u x : ℚ) : Prop where
  low : 0 ≤ x
  high : x ≤ 1
  live : 0 < x → 1/2 ≤ x
  unsolved : x < 1 → x ≤ u

variable {L u a b z : ℚ}

theorem state_pool {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (r : Face (I × J)) :
    State (1-zeroProb (Fintype.card I)) (prob r) := by
  obtain ⟨lo,hi,lt⟩ := prob_bounds r
  refine ⟨lo,hi,?_,lt⟩
  classical
  intro h
  have he : ∃ i, miss (block r i) ≠ 1 := by
    by_contra! hn
    simp [prob,hn] at h
  obtain ⟨i,hi⟩ := he
  have hx : miss (block r i) ≤ 1/2 := by
    rcases lt_or_ge (fixed (block r i)).card (Fintype.card J) with hh|hh
    · rw [miss_partial _ hh]
    · rw [(miss_full _ hh).resolve_right hi]; norm_num
  have hb : ∏ j ∈ univ.erase i, miss (block r j) ≤ 1 :=
    prod_le_one (fun j _ => (miss_bounds _).1) (fun j _ => (miss_bounds _).2.1)
  rw [prob,← prod_erase_mul _ _ (mem_univ i)]
  linarith [mul_le_of_le_one_left (miss_bounds (block r i)).1 hb]

def either (x y : ℚ) := x + (1-x)*y
def pair (x y : ℚ) : ℚ :=
  if x = 1 then (if y = 1 then 0 else 2*y)
  else if y = 1 then 2*x else 2*(min x y + x*y)

theorem pair_comm (x y : ℚ) : pair x y = pair y x := by
  by_cases h : x = 1 <;> by_cases k : y = 1 <;>
    simp [pair,h,k,min_comm,mul_comm]

theorem either_comm (x y : ℚ) : either x y = either y x := by unfold either; ring

theorem either_ge (ha : 0 ≤ a) (hz : z ≤ 1) : z ≤ either a z := by
  unfold either
  linarith [mul_nonneg ha (sub_nonneg.mpr hz)]

theorem either_le (ha : a ≤ 1) (hz : z ≤ 1) : either a z ≤ 1 := by
  unfold either
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz)]

theorem either_lt (ha : a < 1) (hz : z < 1) : either a z < 1 := by
  unfold either
  linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz)]

theorem either_next (a z : ℚ) : either (2*a-1) z = 2*either a z-1 := by unfold either; ring

def slack (L : ℚ) (W : ℚ → ℚ) (x : ℚ) := 2*L + W 1 + W (2*x-1) - 2*W x

theorem pair_diff (ha : a < 1) (hb : b < 1) :
    slack L (fun t => L*pair t b) a = 2*L*(1 + min (2*a-1) b-2*min a b) := by
  simp only [slack,pair,if_true,if_neg hb.ne,if_neg ha.ne,
    if_neg (show 2*a-1 ≠ 1 by linarith)]
  ring

theorem pair_nonneg (h : Params L u) (ha : a < 1) (hb : b ≤ 1) :
    0 ≤ slack L (fun t => L*pair t b) a := by
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simp only [slack,pair,if_true,if_neg ha.ne,if_neg (show 2*a-1 ≠ 1 by linarith)]
    exact le_of_eq (by ring)
  · rw [pair_diff ha hb]
    apply mul_nonneg (by linarith [h.low])
    rw [le_sub_iff_add_le,zero_add,← sub_le_iff_le_add']
    exact le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])

theorem pair_extra (ha : a < 1) (hb : b < 1) (he : b ≤ 2*a-1) :
    slack L (fun t => L*pair t b) a = 2*L*(1-b) := by
  rw [pair_diff ha hb,min_eq_right he,min_eq_right (show b ≤ a by linarith)]
  ring

theorem mix_nonneg (h : Params L u) (ha : a < 1) (hb : b ≤ 1) (hz : z ≤ 1) :
    0 ≤ slack L (fun t => L*pair (either t z) b) a := by
  rcases hz.eq_or_lt with hz|hz
  · subst z
    simp only [slack,show ∀ x, either x 1 = 1 from fun x => by unfold either; ring]
    linarith [h.low]
  · have he := pair_nonneg h (either_lt ha hz) hb
    unfold slack at he ⊢
    simp only [either_next,show either 1 z = 1 by simp [either]]
    exact he

theorem mix_extra (ha : a < 1) (hb : b < 1) (hz : z < 1)
    (he : b ≤ either (2*a-1) z) :
    slack L (fun t => L*pair (either t z) b) a = 2*L*(1-b) := by
  rw [either_next] at he
  have hx := pair_extra (L := L) (either_lt ha hz) hb he
  unfold slack at hx ⊢
  simp only [either_next,show either 1 z = 1 by simp [either]]
  exact hx

end Hypercube.Probe
