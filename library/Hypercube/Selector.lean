import Hypercube.PairPrice

namespace Hypercube.Probe

def special (u a b z : ℚ) : Prop := z = u ∧ a < 1 ∧ b < 1 ∧ (0 < a ∨ 0 < b)
instance (u a b z : ℚ) : Decidable (special u a b z) := by unfold special; infer_instance

def bonus (u a b z : ℚ) := if special u a b z then (1:ℚ) else 0
def known (L a b z : ℚ) := L*pair a (either b z)
def price (L u : ℚ) (x : Option Bool) (a b z : ℚ) : ℚ :=
  match x with
  | some false => known L a b z
  | some true => known L b a z
  | none => (known L a b z+known L b a z)/2 + bonus u a b z

variable {L u a b z : ℚ}

theorem bonus_pos (u a b z : ℚ) : 0 ≤ bonus u a b z := by
  unfold bonus; split <;> norm_num

theorem price_swap (L u a b z : ℚ) (x : Option Bool) :
    price L u x a b z = price L u (x.map Bool.not) b a z := by
  have h : special u a b z ↔ special u b a z := by
    unfold special
    exact ⟨fun ⟨h,x,y,z⟩ => ⟨h,y,x,z.symm⟩,fun ⟨h,x,y,z⟩ => ⟨h,y,x,z.symm⟩⟩
  rcases x with _|(_|_) <;> simp only [price,Option.map_none,bonus,h,add_comm] <;> rfl

theorem selector_cost (L u a b z : ℚ) : 2 * price L u none a b z ≤
    2+price L u (some false) a b z+price L u (some true) a b z := by
  simp only [price,bonus]
  split <;> linarith

theorem known_left (h : Params L u) (hb : State u b) (hz : State u z) (ha : a < 1) :
    0 ≤ slack L (fun t => known L t b z) a :=
  pair_nonneg h ha (either_le hb.high hz.high)

theorem known_right (h : Params L u) (hb : State u b) (hz : State u z) (ha : a < 1) :
    0 ≤ slack L (fun t => known L b t z) a := by
  simp only [slack,known,pair_comm b]
  exact mix_nonneg h ha hb.high hz.high

theorem right_extra (ha : a < 1) (hb : b < 1) (hz : z < 1) (he : b ≤ either (2*a-1) z) :
    slack L (fun t => known L b t z) a = 2*L*(1-b) := by
  simp only [slack,known,pair_comm b]
  exact mix_extra ha hb hz he

theorem price_left (h : Params L u) (hb : State u b) (hz : State u z) (x : Option Bool) :
    pulse L u (fun t => price L u x t b z) := by
  intro a ha hau
  have hal := hau.trans_lt h.hi
  have h0 := known_left h hb hz hal
  have h1 := known_right h hb hz hal
  rcases x with _|(_|_)
  · have H : 2 * bonus u a b z ≤ bonus u (2*a-1) b z +
        slack L (fun t => known L b t z) a / 2 := by
      by_cases he : special u a b z
      · rw [bonus,if_pos he]
        obtain ⟨rfl,_,hl,_⟩ := he
        rw [right_extra hal hl h.hi ((hb.unsolved hl).trans (either_ge (by linarith) h.hi.le))]
        by_cases hp : 0 < b
        · have he : special z (2*a-1) b z := ⟨rfl,by linarith,hl,.inr hp⟩
          rw [bonus,if_pos he]
          linarith [h.unit,mul_le_mul_of_nonneg_left (hb.unsolved hl) (show 0 ≤ L by linarith [h.low])]
        · have hv := le_antisymm (le_of_not_gt hp) hb.low
          rw [hv]; linarith [h.low,bonus_pos z (2*a-1) 0 z]
      · rw [bonus,if_neg he]; linarith [bonus_pos u (2*a-1) b z]
    simp only [price,slack] at h0 h1 H ⊢
    linarith [bonus_pos u 1 b z]
  · exact sub_nonneg.mp h0
  · exact sub_nonneg.mp h1

theorem price_right (h : Params L u) (ha : State u a) (hz : State u z) (x : Option Bool) :
    pulse L u (fun t => price L u x a t z) := by
  have he : (fun t => price L u x a t z) =
      (fun t => price L u (x.map Bool.not) t a z) :=
    funext fun t => price_swap .. 
  rw [he]
  exact price_left h ha hz _

theorem known_third (h : Params L u) (ha : State u a) (hb : State u b) (hz : z < 1) :
    0 ≤ slack L (fun t => known L a b t) z := by
  have he : (fun t => known L a b t) = (fun t => known L a t b) := by
    funext t; rw [known,known,either_comm]
  rw [he]
  exact known_right h ha hb hz

theorem third_extra (h : Params L u) (ha : State u a) (hb : State u b)
    (hl : a < 1) (hk : b < 1) (hp : 0 < b) :
    2 ≤ slack L (fun t => known L a b t) u := by
  have he : (fun t => known L a b t) = (fun t => known L a t b) := by
    funext t; rw [known,known,either_comm]
  have hx : u ≤ either (2*u-1) b := by
    unfold either
    linarith [mul_nonneg (sub_nonneg.mpr (hb.live hp)) (sub_nonneg.mpr h.hi.le)]
  rw [he,right_extra h.hi hl hk ((ha.unsolved hl).trans hx)]
  linarith [h.unit,mul_le_mul_of_nonneg_left (ha.unsolved hl) (show 0 ≤ L by linarith [h.low])]

theorem third_dead (h : Params L u) (hb : State u b) (hz : 1/2 ≤ z) :
    4 ≤ slack L (fun t => known L 0 b t) z := by
  have he (p : ℚ) (hp : 0 ≤ p) : pair 0 p = 0 := by
    simp [pair,min_eq_left hp]
  have hv (t : ℚ) (ht : 0 ≤ t) : known L 0 b t = 0 := by
    unfold known
    rw [either_comm,he _ (hb.low.trans (either_ge ht hb.high)),mul_zero]
  simp only [slack,hv 1 (by norm_num),hv z (by linarith),hv (2*z-1) (by linarith)]
  linarith [h.low]


theorem price_third (h : Params L u) (ha : State u a) (hb : State u b) (x : Option Bool) :
    pulse L u (fun t => price L u x a b t) := by
  intro z hz hzu
  have hlt := hzu.trans_lt h.hi
  have h0 := known_third h ha hb hlt
  have h1 := known_third h hb ha hlt
  rcases x with _|(_|_)
  · have H : 4 * bonus u a b z ≤ slack L (fun t => known L a b t) z +
        slack L (fun t => known L b a t) z := by
      by_cases he : special u a b z
      · rw [bonus,if_pos he]
        obtain ⟨rfl,hl,hk,_⟩ := he
        rcases ha.low.eq_or_lt with he|hpa
        · rw [← he] at h0 h1 ⊢
          linarith [third_dead h hb hz]
        rcases hb.low.eq_or_lt with he|hpb
        · rw [← he] at h0 h1 ⊢
          linarith [third_dead h ha hz]
        linarith [third_extra h ha hb hl hk hpb,third_extra h hb ha hk hl hpa]
      · rw [bonus,if_neg he]; linarith
    simp only [price,slack] at H ⊢
    linarith [bonus_pos u a b 1,bonus_pos u a b (2*z-1)]
  · exact sub_nonneg.mp h0
  · exact sub_nonneg.mp h1

def one (L u : ℚ) := 2*L*u
def base (L u : ℚ) := one L u + u * (one L u+(1-u)*one L u)

theorem base_price (h : Params L u) : price L u none u u u = 1 + base L u := by
  have hu : 0 < u := by linarith [h.lo]
  have he : special u u u u := ⟨rfl,h.hi,h.hi,.inl hu⟩
  have hh := either_lt h.hi h.hi
  simp only [price,known,bonus,if_pos he,pair,if_neg h.hi.ne,if_neg hh.ne,
    min_eq_left (either_ge hu.le h.hi.le)]
  unfold either base one
  ring

end Hypercube.Probe
