import Hypercube.LocalGate

namespace Hypercube.LocalGap
open Function Finset
variable {T M : Type} [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M]

theorem core_move (i : T) (G : (T → A) → ℚ) :
    avg (fun x : T → A => ∑ y, W (x i) y * G (update x i y)) =
    avg (fun x : T → A => ∑ y, W (x i) y * G x) := by
  have h := sum_exchange i (fun x y => W (x i) y * G x)
  simp only [update_self] at h
  rw [avg,avg,← h]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [symmetric (x i) y]

theorem core_stationary (i : T) (G : Cube (V T M) → ℚ) :
    avg (fun u => ∑ y, W (first u i) y * G (go u (.inl (i,y)))) =
    avg (fun u => ∑ y, W (first u i) y * G u) := by
  rw [avg_pack,avg_pack]
  simp only [go,first_pack,second_pack]
  rw [avg_exchange (fun x z => ∑ y, W (x i) y * G (pack (update x i y) z)),
      avg_exchange (fun x z => ∑ y, W (x i) y * G (pack x z))]
  exact congrArg avg (funext fun z => core_move i (fun x => G (pack x z)))

theorem mask_stationary (j : M) (G : Cube (V T M) → ℚ) :
    avg (fun u => weight u (.inr j) * G (go u (.inr j))) =
    avg (fun u => weight u (.inr j) * G u) := by
  rw [avg_pack,avg_pack]
  simp only [go,weight,first_pack,second_pack,avg_scale]
  congr 1
  funext x
  exact congrArg (_ * ·) (avg_equiv (toggleEquiv j) (fun z => G (pack x z)))

theorem invariant [Nonempty M] (G : Cube (V T M) → ℚ) :
    avg (fun u => ∑ a, weight u a * G (go u a)) = mass T * avg G := by
  have he : mass T * avg G = avg (fun u => ∑ a, weight u a * G u) := by
    simp only [← sum_mul,wt_total,avg_scale]
  rw [he]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,avg_add]
  apply congrArg₂ (· + ·)
  · rw [VariableCut.sum_avg (fun i u => ∑ y, weight u (.inl (i,y)) * G (go u (.inl (i,y)))),
      VariableCut.sum_avg (fun i u => ∑ y, weight u (.inl (i,y)) * G u)]
    exact sum_congr rfl fun i _ => core_stationary i G
  · rw [VariableCut.sum_avg (fun j u => weight u (.inr j) * G (go u (.inr j))),
      VariableCut.sum_avg (fun j u => weight u (.inr j) * G u)]
    exact sum_congr rfl fun i _ => mask_stationary i G

def route (T M : Type) [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M]
    [Nonempty T] [Nonempty M] : Route (gate T M) (mass T) (Moves T M) where
  go := go
  wt := weight
  pos := by unfold mass; positivity
  nn := wt_nn
  total := wt_total
  flips := flips
  invariant := invariant

end Hypercube.LocalGap
