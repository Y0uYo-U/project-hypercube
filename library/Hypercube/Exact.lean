import Hypercube.Implement
import Hypercube.Main

namespace Hypercube
open Finset Function Tree

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {f : Cube I → Bool} {g : Cube J → Bool} {a : ℚ}

theorem cost_once (t : Tree I Bool) (ht : t.once) : cost t = t.expLen := by
  let e : I ≃ I × Unit :=
    ⟨fun i => (i,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  let u : Tree Unit Bool := useBit ()
  have hp (v : Tree I Bool) : v.plug u = v.mapCoord e := by
    induction v with
    | leaf _ => rfl
    | ask i l r hl hr =>
      change Tree.ask (e i) (l.plug u) (r.plug u) = _
      rw [hl,hr]; rfl
  have hc : cost u = 1 := by simp [u,useBit,cost,queries]
  have hf : avg (fun z => sign (u.eval z)) = 0 := by
    let b : Bool ≃ Cube Unit := ⟨fun x _ => x,fun z => z (),fun _ => rfl,fun _ => rfl⟩
    rw [← avg_equiv b]
    norm_num [avg,Fintype.sum_bool,b,u,useBit,Tree.eval,sign]
  have h := cost_plug t u hf ht
  rwa [hp,cost_map,hc,mul_one] at h

theorem err_zero {t : Tree I Bool} (h : t.eval = f) : err f t = 0 := by
  simp [err,h]

theorem Certificate.zero_mean (B : Certificate f a) : avg (fun x => sign (f x)) = 0 := by
  simpa only [condAvg_blank,B.m_blank] using B.mean blank

/-- All the data needed to iterate an exact equality. -/
structure Tight (f : Cube I → Bool) (v : ℚ) (d : ℕ) where
  low : Certificate f (1/v)
  positive : 0 < v
  faces : Cuts f d
  narrow : MinWidth f d
  tree : Tree I Bool
  computes : tree.eval = f
  value : cost tree = v

variable {v w : ℚ} {d e : ℕ}

theorem Tight.exact_cost (B : Tight f v d) : IsA f v := by
  refine ⟨⟨B.tree,B.computes,B.value⟩,?_⟩
  intro t ht
  have h := B.low.deterministic t
  rw [err_zero ht,mul_zero,sub_zero,one_div,← div_eq_inv_mul] at h
  simpa only [one_mul] using (le_div_iff₀ B.positive).mp h

theorem Tight.exact_width (B : Tight f v d) : IsSC f d := sc_exact B.faces B.narrow

namespace Six
def solve : Tree Six.I Bool :=
  .ask 0
    (.ask 2 (.ask 1 (.leaf false) (useBit 4)) (useBit 5))
    (.ask 1 (useBit 3) (.ask 2 (useBit 4) (.leaf true)))

theorem solve_once : solve.once := by
  simp [solve,useBit,Tree.once,Tree.avoids]

theorem solve_ok : solve.eval = gate := by
  have ht : ∀ a b c d e f : Bool,
      solve.eval (six a b c d e f) = gate (six a b c d e f) := by decide +kernel
  funext x
  have h := ht (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rwa [eta6] at h

theorem count_width (r : Face Six.I) : count r = width r := by
  have hu : (univ : Finset Six.I) = {0,1,2,3,4,5} := by decide +kernel
  have hs (i : Six.I) : used (r i) = if (r i).isSome then 1 else 0 := by
    cases r i <;> rfl
  simp only [count,hs,width]
  have he : (univ.filter (fun j : Six.I => (r j).isSome)).card =
      ∑ j : Six.I, if (r j).isSome then 1 else 0 := by simp
  rw [he,hu]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [add_assoc]

set_option maxHeartbeats 2000000 in
theorem narrow_finite : ∀ a b c d e f : Option Bool,
    let r := six a b c d e f
    pos r = 0 ∨ pos r = 8 → 3 ≤ count r := by
  decide +kernel

theorem narrow : MinWidth gate 3 := by
  intro r hr
  have hv := certificate.mean r
  have hconst (x : Cube Six.I) : sign (gate (fill r x)) =
      sign (gate (fill r (fun _ => false))) := congrArg sign (hr x _)
  simp only [condAvg,hconst,avg_const,certificate,bias] at hv
  have hc : pos r = 0 ∨ pos r = 8 := by
    cases he : gate (fill r (fun _ => false)) <;> rw [he] at hv <;> norm_num [sign] at hv
    · left; exact_mod_cast (show (pos r : ℚ) = 0 by linarith)
    · right; exact_mod_cast (show (pos r : ℚ) = 8 by linarith)
  have h := narrow_finite (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
  rw [eta6] at h
  rw [← count_width]
  exact h hc

def tight : Tight gate (13/4) 3 where
  low := by rw [show (1:ℚ)/(13/4) = 4/13 by norm_num]; exact certificate
  positive := by norm_num
  faces := cuts
  narrow := narrow
  tree := solve
  computes := solve_ok
  value := by rw [cost_once _ solve_once]; norm_num [solve,useBit,Tree.expLen]

end Six
end Hypercube
