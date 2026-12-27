import Hypercube.ReadWord
import Hypercube.Parity

namespace Hypercube
open Finset Function

variable {I J K X Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {D E : ℕ} {f : (I → Y) → Z} {g : (J → X) → Y}

structure WordCut (f : (I → Y) → Z) (D : ℕ) where
  keep : (I → Y) → Finset I
  size : ∀ x, (keep x).card = D
  stable : ∀ x y, (∀ i ∈ keep x, x i = y i) → keep x = keep y ∧ f x = f y

namespace WordCut

def compose (A : WordCut f D) (B : WordCut g E) : WordCut (compW f g) (D*E) where
  keep x := joined (A.keep fun i => g (block x i)) (fun i => B.keep (block x i))
  size x := by rw [joined_size _ _ (fun i => B.size _),A.size]
  stable := by
    intro x y h
    let u : I → Y := fun i => g (block x i)
    let v : I → Y := fun i => g (block y i)
    have hb (i : I) (hi : i ∈ A.keep u) :
        B.keep (block x i) = B.keep (block y i) ∧ u i = v i := by
      apply B.stable
      intro j hj
      exact h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
    obtain ⟨ha,hf⟩ := A.stable u v (fun i hi => (hb i hi).2)
    refine ⟨?_,hf⟩
    ext ⟨i,j⟩
    change (i,j) ∈ joined (A.keep u) _ ↔ (i,j) ∈ joined (A.keep v) _
    rw [joined_mem,joined_mem,← ha]
    by_cases hi : i ∈ A.keep u
    · simp only [(hb i hi).1]
    · simp [hi]

def expand {φ : (I → Cube J) → Z} (A : WordCut φ D) (π : Z → Bool) :
    Cuts (ReadWord.function φ π) (D*Fintype.card J) where
  keep x := joined (A.keep fun i => block x i) (fun _ => univ)
  size x := by rw [joined_size _ _ (fun _ => card_univ),A.size]
  stable x y h := by
    obtain ⟨hs,he⟩ := A.stable (fun i => block x i) (fun i => block y i)
      (fun i hi => funext fun j => h (i,j) ((joined_mem ..).mpr ⟨hi,mem_univ j⟩))
    exact ⟨by rw [hs],congrArg π he⟩

end WordCut

namespace Word

theorem sign_inj : Injective sign := by
  rintro (_|_) (_|_) h <;> norm_num [sign] at *

theorem sign_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

def combine (S : Finset I) (v : I → Cube J) : Cube J :=
  fun j => parity S (fun i => v i j)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem combine_congr (S : Finset I) (v w : I → Cube J) (h : ∀ i ∈ S, v i = w i) :
    combine S v = combine S w := by
  funext j
  exact parity_same _ _ _ fun i hi => congrFun (h i hi) j

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem combine_sign (S : Finset I) (v : I → Cube J) (i : I) (hi : i ∈ S)
    (z : Cube J) (j : J) :
    sign (combine S (update v i z) j) = sign (z j) * sign (combine (S.erase i) v j) := by
  rw [combine,sign_parity,← mul_prod_erase _ _ hi,update_self,combine,sign_parity]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [update_of_ne (mem_erase.mp hk).1]

def combineEquiv (S : Finset I) (v : I → Cube J) (i : I) (hi : i ∈ S) : Cube J ≃ Cube J :=
  Involutive.toPerm (fun z => combine S (update v i z)) (by
    intro z
    funext j
    apply sign_inj
    dsimp only
    rw [combine_sign _ _ _ hi,combine_sign _ _ _ hi,mul_assoc,sign_square,mul_one])

abbrev W (k : ℕ) := Cube (Fin k)
def unpack (k : ℕ) : Bool × W k ≃ W (k+1) where
  toFun z := Fin.cons z.1 z.2
  invFun z := (z 0,fun i => z i.succ)
  left_inv z := by simp
  right_inv z := by funext j; cases j using Fin.cases <;> simp

theorem mean_head (k : ℕ) (F : W (k+1) → ℚ) :
    avg F = (avg (fun y => F (unpack k (false,y))) +
      avg (fun y => F (unpack k (true,y)))) / 2 := by
  rw [← avg_equiv (unpack k)]
  simp only [avg,Fintype.card_prod,Fintype.sum_prod_type,Fintype.card_bool,
    Fintype.sum_bool,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Word
end Hypercube
