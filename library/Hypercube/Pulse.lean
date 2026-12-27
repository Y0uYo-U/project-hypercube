import Hypercube.Pool

namespace Hypercube.Probe
open Function Finset Disjoin
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem sunk_update (r : Face (I × J)) (i : I) (j : J) (b : Bool) :
    sunk (update r (i,j) (some b)) =
      (∑ l ∈ univ.erase i, paid (block r l)) + paid (update (block r i) j (some b)) := by
  rw [sunk,← sum_erase_add _ _ (mem_univ i),block_self]
  congr 1
  exact sum_congr rfl fun k hk => by rw [block_other _ (mem_erase.mp hk).1]

theorem prob_update (r : Face (I × J)) (i : I) (j : J) (b : Bool) :
    prob (update r (i,j) (some b)) =
      1-(∏ l ∈ univ.erase i, miss (block r l)) * miss (update (block r i) j (some b)) := by
  rw [prob,← prod_erase_mul _ _ (mem_univ i),block_self]
  congr 2
  exact prod_congr rfl fun k hk => by rw [block_other _ (mem_erase.mp hk).1]

theorem decisive (r : Face J) (j : J) (h : r j = none)
    (he : (fixed r).card + 1 = Fintype.card J) :
    let a := miss (update r j (some false))
    let b := miss (update r j (some true))
    (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
  have hm := cond_split r j h (fun y => if xorAll y then (0:ℚ) else 1)
  change miss (update r j (some false)) + miss (update r j (some true)) = 2*miss r at hm
  rw [miss_partial r (by omega)] at hm
  have hu := miss_full (update r j (some false)) (by rw [fixed_card r j h,he])
  dsimp only
  rcases hu with hx|hx
  · exact Or.inl ⟨hx,by linarith⟩
  · exact Or.inr ⟨hx,by linarith⟩

def pulse (L u : ℚ) (W : ℚ → ℚ) : Prop :=
  ∀ p : ℚ, 1/2 ≤ p → p ≤ u → 2*W p ≤ 2*L + W 1 + W (2*p-1)

theorem paired (q : ℚ) (W : ℚ → ℚ) (a b : ℚ) (h : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) :
    W (1-q*a)+W (1-q*b) = W 1 + W (1-q) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]

theorem pool_step (r : Face (I × J)) (l : I × J) (hl : r l = none)
    (W : ℚ → ℚ) (h : pulse (Fintype.card J) (1-zeroProb (Fintype.card I)) W) :
    2*(W (prob r) - sunk r) ≤ 2 +
      (W (prob (update r l (some false))) - sunk (update r l (some false))) +
      (W (prob (update r l (some true))) - sunk (update r l (some true))) := by
  rcases l with ⟨i,j⟩
  have hj : block r i j = none := hl
  have hle : (fixed (block r i)).card+1 ≤ Fintype.card J := by
    rw [← fixed_card _ _ hj false]; exact card_le_univ _
  let q := ∏ l ∈ univ.erase i, miss (block r l)
  let v := ∑ l ∈ univ.erase i, paid (block r l)
  have hp : prob r = 1-q*(1/2) := by
    rw [prob,← prod_erase_mul _ _ (mem_univ i),miss_partial (block r i) (by omega)]
  have hs : sunk r = v + ((fixed (block r i)).card : ℚ) := by
    rw [sunk,← sum_erase_add _ _ (mem_univ i)]
    exact congrArg (v+·) (if_neg (by omega))
  rw [sunk_update,sunk_update,prob_update,prob_update,hs]
  change 2*(W (prob r) - (v+_)) ≤ 2 +
      (W (1-q*miss (update (block r i) j (some false))) -
        (v+paid (update (block r i) j (some false)))) +
      (W (1-q*miss (update (block r i) j (some true))) -
        (v+paid (update (block r i) j (some true))))
  rcases hle.eq_or_lt with eh|eh
  · have hp0 (b : Bool) : paid (update (block r i) j (some b)) = 0 := by
      simp only [paid,fixed_card _ _ hj,eh,if_true]
    rw [hp0,hp0]
    have hd := paired q W _ _ (decisive _ _ hj eh)
    have hs0 : 2*W (prob r) ≤ 2*Fintype.card J + W 1 + W (1-q) := by
      rcases (prob_bounds r).2.1.eq_or_lt with he|he
      · have hq : q = 0 := by linarith
        rw [he,hq,sub_zero]
        linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card J)]
      · have hu : q ≤ 1 := prod_le_one (fun l _ => (miss_bounds _).1)
          (fun l _ => (miss_bounds _).2.1)
        rw [show 1-q = 2*prob r-1 from by linarith]
        exact h _ (by linarith) ((prob_bounds _).2.2 he)
    have ee : ((fixed (block r i)).card : ℚ)+1 = Fintype.card J := by exact_mod_cast eh
    linarith
  · have hpt (b : Bool) : paid (update (block r i) j (some b)) =
        ((fixed (block r i)).card : ℚ) + 1 := by
      simp only [paid,fixed_card _ _ hj,if_neg (ne_of_lt eh),Nat.cast_add,Nat.cast_one]
    have hm (b : Bool) : miss (update (block r i) j (some b)) = 1/2 :=
      miss_partial _ (by rw [fixed_card _ _ hj]; exact eh)
    rw [hpt,hpt,hm,hm,hp]; exact le_of_eq (by ring)

end Hypercube.Probe
