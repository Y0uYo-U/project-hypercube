import Hypercube.Count

namespace Hypercube.Sparse
open Finset

/-- The s repeated positions are paid for by the ratio between M and L.
There are C^t possible lists, at most 2^(t*b) sets of representatives,
and we reserve a geometric factor 2^t for the final union bound. -/
theorem encoding_bound {C d b M K L t q H : ℕ}
    (hc : C ≤ 2^d) (hk : 2 * (d+b+1) ≤ K*b)
    (hm : 2^K * L ≤ M) (hq : q ≤ L)
    (hs : 2*q ≤ t*b) (hh : t*b ≤ H) :
    (C^t * (2^(t*b) * (M^(H - (t*b-q)) * q^(t*b-q)))) * 2^t ≤ M^H := by
  let s := t*b-q
  have sh : s ≤ H := by unfold s; omega
  have he : d*t + t*b + t ≤ K*s := by
    have e : 2*((d+b+1)*t) ≤ K*(2*s) := by
      calc
        _ = (2*(d+b+1))*t := by ring
        _ ≤ (K*b)*t := Nat.mul_le_mul_right t hk
        _ = K*(t*b) := by ring
        _ ≤ K*(2*s) := Nat.mul_le_mul_left _ (by unfold s; omega)
    rw [add_mul,add_mul,one_mul,Nat.mul_comm b t] at e
    rw [show K*(2*s) = 2*(K*s) by ring] at e
    omega
  have hi : C^t * 2^(t*b) * 2^t ≤ (2^K)^s := by
    calc
      _ ≤ (2^d)^t * 2^(t*b) * 2^t := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc t))
      _ = 2^(d*t+t*b+t) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2^(K*s) := Nat.pow_le_pow_right (by decide) he
      _ = _ := pow_mul _ _ _
  calc
    _ = M^(H-s) * ((C^t * 2^(t*b) * 2^t) * q^s) := by unfold s; ring
    _ ≤ M^(H-s) * ((2^K)^s * L^s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hi (Nat.pow_le_pow_left hq s))
    _ ≤ M^(H-s) * M^s := by
      rw [← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm s)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel sh]

theorem choose_bound (c t : ℕ) : c.choose t ≤ c ^ t := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow ..)

theorem union_small {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (B : ℕ → Finset X)
    (h : ∀ k, (B (k+1)).card * 2^(k+1) ≤ Fintype.card X) (n : ℕ) :
    ((range n).biUnion fun k => B (k+1)).card < Fintype.card X := by
  let v := Fintype.card X
  have hsum (m : ℕ) :
      (∑ k ∈ range m, (B (k+1)).card) * 2^m + v ≤ v * 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,add_mul]
      have hb : (B (m+1)).card * 2^(m+1) ≤ v := h m
      rw [pow_succ] at hb ⊢
      linarith
  have hlt : (∑ k ∈ range n, (B (k+1)).card) * 2^n < v * 2^n :=
    (Nat.lt_add_of_pos_right (show 0 < v from Fintype.card_pos)).trans_le (hsum n)
  exact lt_of_le_of_lt card_biUnion_le (Nat.lt_of_mul_lt_mul_right hlt)

end Hypercube.Sparse
