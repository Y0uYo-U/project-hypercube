import Hypercube.LocalSet
import Hypercube.Optimum

namespace Hypercube
open Function Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f : Cube I → Bool} {v : ℚ}

theorem Balanced.zero_mean (hb : Balanced f) : avg (fun x => sign (f x)) = 0 := by
  have hs (x : Cube I) : sign (f x) = 2 * (if f x then 1 else 0) - 1 := by
    cases e : f x <;> norm_num [sign]
  have hc : (2:ℚ) * (univ.filter fun x => f x = true).card = Fintype.card (Cube I) := by
    exact_mod_cast hb
  simp only [avg, hs, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, card_univ, mul_one,hc,sub_self,zero_div]

theorem Balanced.renameBy (h : Balanced f) (e : I ≃ J) : Balanced (rename e f) :=
  balanced_of_zero ((avg_equiv (pullback e) (fun x => sign (f x))).trans h.zero_mean)

def ALower (f : Cube I → Bool) (v : ℚ) :=
  ∀ t : Tree I Bool, t.eval = f → v ≤ cost t

theorem ALower.renameBy (h : ALower f v) (e : I ≃ J) : ALower (rename e f) v := by
  intro t ht
  rw [← Tree.cost_map e.symm]
  apply h
  funext x
  simp [Tree.eval_map,ht,rename,comp_def]

namespace Dilute

/-- The first new bit is a switch, the second is a fresh fair answer. -/
def step (f : Cube I → Bool) (x : Cube (Bool ⊕ I)) :=
  if x (.inl true) then f (x ∘ Sum.inr) else x (.inl false)

def bits (a b : Bool) (s : Bool) := if s then a else b

def add (a b : Bool) (x : Cube I) := Sum.elim (bits a b) x

theorem split (F : Cube (Bool ⊕ I) → ℚ) :
    avg F = ((avg fun x => F (add true true x)) +
      (avg fun x => F (add true false x)) +
      (avg fun x => F (add false true x)) +
      (avg fun x => F (add false false x))) / 4 := by
  let e : Bool × Bool ≃ Cube Bool := ⟨fun u => bits u.1 u.2, fun u => (u true,u false),
    by intro u; rfl,by intro u; funext b; cases b <;> rfl⟩
  rw [Abstain.avg_union,← avg_equiv e,avg_pair]
  have he (g : Bool → ℚ) : avg g = (g true + g false)/2 := by
    simp [avg,add_comm]
  simp only [he,e,Equiv.coe_fn_mk,add]
  ring

theorem balanced (hb : Balanced f) : Balanced (step f) := by
  apply balanced_of_zero
  rw [split]
  change (avg (fun x => sign (f x)) + avg (fun x => sign (f x)) +
    avg (fun _ : Cube I => sign true) + avg (fun _ : Cube I => sign false))/4 = 0
  norm_num [hb.zero_mean,avg_const,show sign true = 1 from rfl,show sign false = -1 from rfl]

omit [Fintype I] [DecidableEq I] in
def cell (P : Cover (step f)) (b : Bool) : Cover f where
  atInput x := P.atInput (add true b x) ∘ Sum.inr
  contains x i t h := P.contains (add true b x) (.inr i) t h
  constant x y h := by
    have he : Mem (P.atInput (add true b x)) (add true b y) := by
      rintro (i|j) t ht
      · exact P.contains (add true b x) (.inl i) t ht
      · exact h j t ht
    obtain ⟨hs,hf⟩ := P.constant _ _ he
    exact ⟨by rw [hs],hf⟩

theorem half (F : Cube (Bool ⊕ I) → ℚ) (hp : ∀ x, 0 ≤ F x)
    (h : ∀ b, v ≤ avg (fun x => F (add true b x))) : v/2 ≤ avg F := by
  have hn (b : Bool) : 0 ≤ avg (fun x => F (add false b x)) := by
    rw [← avg_const (X := Cube I) 0]
    exact avg_mono fun _ => hp _
  rw [split]
  linarith only [h true,h false,hn true,hn false]

theorem partition_low (h : SCLower f v) : SCLower (step f) (v/2) := by
  intro P
  apply half _ (fun x => Nat.cast_nonneg _)
  intro b
  apply (h (cell P b)).trans
  apply avg_mono
  intro x
  rw [width_union (P.atInput _)]
  exact_mod_cast Nat.le_add_left _ _

def restrict (b : Bool) : Tree (Bool ⊕ I) Bool → Tree I Bool
  | .leaf v => .leaf v
  | .ask (.inl i) l r => if bits true b i then restrict b r else restrict b l
  | .ask (.inr i) l r => .ask i (restrict b l) (restrict b r)

omit [Fintype I] [DecidableEq I] in
theorem restrict_ok (b : Bool) (t : Tree (Bool ⊕ I) Bool) (x : Cube I) :
    (restrict b t).eval x = t.eval (add true b x) ∧
    (restrict b t).queries x ≤ t.queries (add true b x) := by
  induction t with
  | leaf => exact ⟨rfl,le_refl _⟩
  | ask i l r hl hr =>
    rcases i with i|i
    · cases h : bits true b i <;>
        simp only [restrict,Tree.eval,Tree.queries,add,Sum.elim_inl,h,Bool.false_eq_true,
          if_false,if_true] <;> exact ⟨by first | exact hl.1 | exact hr.1,
          le_trans (by first | exact hl.2 | exact hr.2) (Nat.le_add_left _ _)⟩
    · cases h : x i <;>
        simp only [restrict,Tree.eval,Tree.queries,add,Sum.elim_inr,h,Bool.false_eq_true,
          if_false,if_true] <;> first | exact ⟨hl.1,Nat.add_le_add_left hl.2 _⟩ |
            exact ⟨hr.1,Nat.add_le_add_left hr.2 _⟩

theorem query_low (h : ALower f v) : ALower (step f) (v/2) := by
  intro t ht
  apply half _ (fun x => Nat.cast_nonneg _)
  intro b
  apply (h (restrict b t) ?_).trans
  · apply avg_mono; intro x; exact_mod_cast (restrict_ok b t x).2
  · funext x
    rw [(restrict_ok b t x).1,ht]
    rfl

end Dilute
end Hypercube
