import Hypercube.Seven
import Hypercube.VariableCut

namespace Hypercube.Seven
open Function Finset Word

abbrev Bin := Bool × Bool × Bool × Bool × Bool × Bool × Bool
def assemble : Bin ≃ Cube I where
  toFun := fun ⟨a,b,c,d,e,f,g⟩ => tuple a b c d e f g
  invFun := fun x => (x 0,x 1,x 2,x 3,x 4,x 5,x 6)
  left_inv := by rintro ⟨a,b,c,d,e,f,g⟩; rfl
  right_inv := eta

def num (x : Cube I) := if dir x = 7 then 7 else 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem total : ∑ x, num x = 560 := by
  rw [← assemble.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  decide +kernel

theorem mean : avg (fun x => ((keep x).card : ℚ)) = 35/8 := by
  have he (x : Cube I) : ((keep x).card : ℚ) = (num x : ℚ) := by
    rw [width]; simp [num,widthCost]
  simp only [he,avg,← Nat.cast_sum,total]
  norm_num [Cube,I,Fintype.card_fun]

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Nonempty K]
    {k : ℕ} {g : (J → Cube K) → W (k+1)} {a : ℚ}

theorem head_law (B : Flow J (Cube K) (W (k+1)) g a) (F : Cube I → ℚ) :
    avg (fun x : I → J → Cube K => F (fun i => g (x i) 0)) = avg F := by
  let π := fun v : W (k+1) => v 0
  have hf : avg (fun y => sign (π y)) = 0 := by
    rw [mean_head]
    simp [π,unpack,sign]
  let f := ReadWord.function g π
  have hz : avg (fun y => sign (f y)) = 0 := by
    have C := ReadWord.certificate B π hf
    have he := C.mean blank
    rw [condAvg_blank,C.m_blank] at he
    exact he
  let e : (I → J → Cube K) ≃ Cube (I × J × K) :=
    ⟨fun x i => x i.1 i.2.1 i.2.2,fun y i j l => y (i,j,l),fun _ => rfl,fun _ => rfl⟩
  rw [← avg_push f hz F,← avg_equiv e]
  rfl

end Hypercube.Seven
