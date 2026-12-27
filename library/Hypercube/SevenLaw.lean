import Hypercube.SevenWords
import Hypercube.Moment

namespace Hypercube.Seven
open Word Finset

theorem width_nat (x : Cube I) : (keep x).card = if dir x = 7 then 7 else 4 := by
  have h := count (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  dsimp only at h
  rwa [eta] at h

theorem width_min (x : Cube I) : 4 ≤ (keep x).card := by
  rw [width_nat]; split <;> decide

def branchPG (q : ℚ) : ℚ := (7*q^4+q^7)/8

theorem keep_law (q : ℚ) : avg (fun x => q^(keep x).card) = branchPG q := by
  have he (x : Cube I) : q^(keep x).card =
      (7*q^4-4*q^7)/3 + (q^7-q^4)/3*((keep x).card : ℚ) := by
    rw [width_nat]
    split <;> norm_num <;> ring
  simp only [he]
  rw [avg_add,avg_const,avg_scale,mean]
  unfold branchPG
  ring

def separate (k : ℕ) : (Cube I × (I → W k)) ≃ (I → W (k+1)) where
  toFun x := fun i => unpack k (x.1 i,x.2 i)
  invFun x := (fun i => x i 0,fun i j => x i j.succ)
  left_inv x := by simp [unpack]
  right_inv x := funext fun i => (unpack k).apply_symm_apply (x i)

theorem combine_law (k : ℕ) (x : Cube I) (F : W k → ℚ) :
    avg (fun v => F (combine (keep x) v)) = avg F := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (keep x).card by have := width_min x; omega)
  rw [resample_avg i]
  have he (v : I → W k) : avg (fun z => F (combine (keep x) (Function.update v i z))) =
      avg F := avg_equiv (combineEquiv (keep x) v i hi) F
  simp only [he,avg_const]

theorem gate_law (k : ℕ) (q : ℚ) (F : W k → ℚ) :
    avg (fun x => q^((cuts k).keep x).card * F (gate k x)) = branchPG q * avg F := by
  rw [← avg_equiv (separate k),avg_pair]
  simp only [gate,cuts,separate,unpack,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
  simp only [avg_scale,combine_law,Probe.scale_right,keep_law]

theorem gate_pgf (k : ℕ) (q : ℚ) : pgf (cuts k) q = branchPG q := by
  simpa only [pgf,mul_one,avg_const] using gate_law k q (fun _ => 1)

theorem gate_uniform (k : ℕ) : UniformWord (cuts k) := by
  intro q F
  rw [gate_pgf,gate_law]

end Hypercube.Seven
