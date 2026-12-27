import Hypercube.ReserveCode

/-! A pair of different shifted binary words encodes two coordinates
surjectively. The pivot is the last differing tag bit. -/
namespace Hypercube.Renew
open Finset Function
variable {G : Type} [AddCommGroup G] {q u k : ℕ}
abbrev V (G : Type) (n : ℕ) := Fin n → G

def slide (h : k+q ≤ u+1) (z : Cube (Fin q)) : V G u →+ V G k where
  toFun v a := ∑ t : Fin q, if z t then v ⟨a.val+t.val,by omega⟩ else 0
  map_zero' := by ext; simp
  map_add' v w := by
    funext a
    rw [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun t _ => by split <;> simp

def pulse (n : ℕ) (v : G) : V G u := fun i => if i.val = n then v else 0

theorem pivot (z w : Cube (Fin q)) (hne : z ≠ w) :
    ∃ j : Fin q, z j ≠ w j ∧ ∀ t, j < t → z t = w t := by
  let S := univ.filter fun t => z t ≠ w t
  have hs : S.Nonempty := by
    by_contra hn
    apply hne
    funext t
    by_contra ht
    exact hn ⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩
  refine ⟨S.max' hs,(mem_filter.mp (S.max'_mem hs)).2,?_⟩
  intro t ht
  by_contra hn
  exact (not_le.mpr ht) (le_max' S t (mem_filter.mpr ⟨mem_univ t,hn⟩))

theorem fire (h : k+q ≤ u+1) (z w : Cube (Fin q)) (j : Fin q)
    (h₁ : z j ≠ w j) (h₂ : ∀ t, j < t → z t = w t)
    (a : Fin k) (g : G) :
    ∃ v : V G u, (slide h z v - slide h w v) a = g ∧
      ∀ b, b < a → (slide h z v - slide h w v) b = 0 := by
  let c := if z j then g else -g
  let v : V G u := pulse (a.val+j.val) c
  refine ⟨v,?_,?_⟩
  · have he (z : Cube (Fin q)) : slide h z v a = if z j then c else 0 := by
      change (∑ t : Fin q, if z t then v ⟨a.val+t.val,by omega⟩ else 0) = _
      rw [sum_eq_single j]
      · simp [v,pulse]
      · intro t _ ht
        have hh : t.val ≠ j.val := fun h => ht (Fin.ext h)
        simp [v,pulse,hh]
      simp
    rw [Pi.sub_apply,he,he]
    unfold c
    cases ha : z j <;> cases hb : w j <;> simp_all
  intro b hb
  rw [Pi.sub_apply,sub_eq_zero]
  change (∑ t : Fin q, if z t then v ⟨b.val+t.val,by omega⟩ else 0) =
    ∑ t : Fin q, if w t then v ⟨b.val+t.val,by omega⟩ else 0
  apply sum_congr rfl
  intro t _
  by_cases e : j < t
  · rw [h₂ t e]
  have hi : b.val+t.val ≠ a.val+j.val := by omega
  simp [v,pulse,hi]

theorem reach (h : k+q ≤ u+1) {z w : Cube (Fin q)} (hne : z ≠ w) (y : V G k) :
    ∃ v : V G u, slide h z v - slide h w v = y := by
  obtain ⟨j,h₁,h₂⟩ := pivot z w hne
  have hu (n : ℕ) : ∃ v : V G u, ∀ a : Fin k, a.val < n →
      (slide h z v - slide h w v) a = y a := by
    induction n with
    | zero => exact ⟨0, fun _ ha => by omega⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      by_cases hn : n < k
      · let a : Fin k := ⟨n,hn⟩
        obtain ⟨d,hd,hr⟩ := fire h z w j h₁ h₂ a (y a - (slide h z v - slide h w v) a)
        refine ⟨v+d,?_⟩
        intro b hb
        rw [map_add,map_add,add_sub_add_comm,Pi.add_apply]
        by_cases e : b = a
        · rw [e,hd,add_sub_cancel]
        have he : b < a := by
          change b.val < n
          apply Nat.lt_of_le_of_ne (by omega)
          exact fun he => e (Fin.ext he)
        rw [hr _ he,add_zero,hv _ he]
      exact ⟨v,fun a _ => hv a (by omega)⟩
  obtain ⟨v,hv⟩ := hu k
  exact ⟨v,funext fun a => hv a a.isLt⟩
end Hypercube.Renew
