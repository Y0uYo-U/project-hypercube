import Hypercube.Law
import Hypercube.VariableCover

namespace Hypercube
open Function Finset

namespace Law
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
def point (y : Y) : Law Y where
  p z := if y = z then 1 else 0
  nn z := by split <;> norm_num
  one := by simp

@[simp] theorem E_point (y : Y) (F : Y → ℚ) : (point y).E F = F y := by
  simp [E,point]

def push (P : Law X) (φ : X → Y) : Law Y where
  p y := ∑ x with φ x = y, P.p x
  nn _ := sum_nonneg fun x _ => P.nn x
  one := (sum_fiberwise univ φ P.p).trans P.one

theorem E_push (P : Law X) (φ : X → Y) (F : Y → ℚ) :
    (P.push φ).E F = P.E (fun x => F (φ x)) := by
  simp only [E,push,sum_mul]
  rw [← sum_fiberwise univ φ (fun x => P.p x * F (φ x))]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

def bindPair (P : Law X) (Q : X → Law Y) : Law (X × Y) where
  p a := P.p a.1 * (Q a.1).p a.2
  nn _ := mul_nonneg (P.nn _) ((Q _).nn _)
  one := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,Law.one,mul_one]

omit [DecidableEq Y] in
theorem E_bindPair (P : Law X) (Q : X → Law Y) (F : X × Y → ℚ) :
    (P.bindPair Q).E F = P.E (fun x => (Q x).E (fun y => F (x,y))) := by
  simp only [E,bindPair,Fintype.sum_prod_type,mul_sum,mul_assoc]

end Law

/-- A local witness is described by its conditional distribution given the input.
The probability of each fixed coordinate set depends only on those coordinates.
Rational probabilities suffice for constructing upper bounds. -/
structure Local {I : Type} [Fintype I] [DecidableEq I] (f : Cube I → Bool) where
  dist : Cube I → Law (Finset I)
  locality : ∀ x y S, (∀ i ∈ S, x i = y i) → (dist x).p S = (dist y).p S
  witness : ∀ x y S, (∀ i ∈ S, x i = y i) → (dist x).p S ≠ 0 → f x = f y

namespace Local
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] {f : Cube I → Bool}

def load (P : Local f) (x : Cube I) := (P.dist x).E fun S => (S.card:ℚ)
def size (P : Local f) := avg P.load

def realize (P : Cube I → Law A) (S : A → Finset I)
    (h : ∀ x y a, (∀ i ∈ S a, x i = y i) → (P x).p a = (P y).p a ∧
      ((P x).p a ≠ 0 → f x = f y)) : Local f where
  dist x := (P x).push S
  locality x y T he := sum_congr rfl fun a ha =>
    (h x y a (by rw [(mem_filter.mp ha).2]; exact he)).1
  witness x y T he hn := by
    by_contra hc
    apply hn
    exact sum_eq_zero fun a ha => by_contra fun h₁ =>
      hc ((h x y a (by rw [(mem_filter.mp ha).2]; exact he)).2 h₁)

theorem realize_load (P : Cube I → Law A) (S : A → Finset I) (h) (x : Cube I) :
    (realize (f := f) P S h).load x = (P x).E (fun a => ((S a).card:ℚ)) :=
  Law.E_push ..

def all (f : Cube I → Bool) : Local f where
  dist _ := Law.point univ
  locality _ _ _ _ := rfl
  witness x y S h hn := by
    have he : univ = S := by
      by_contra hc
      apply hn; exact if_neg hc
    subst S
    rw [show x = y from funext fun i => h i (mem_univ i)]

@[simp] theorem all_size (f : Cube I → Bool) : (all f).size = Fintype.card I := by
  unfold size load; simp [all]

def renameBy (P : Local f) (e : I ≃ J) : Local (rename e f) :=
  realize (fun x => P.dist (x ∘ e)) (fun S => S.image e) (by
    intro x y S h
    have he : ∀ i ∈ S, (x ∘ e) i = (y ∘ e) i :=
      fun _ hi => h _ (mem_image_of_mem _ hi)
    exact ⟨P.locality _ _ _ he,P.witness _ _ _ he⟩)

theorem size_rename (P : Local f) (e : I ≃ J) : (P.renameBy e).size = P.size := by
  let t : Cube J ≃ Cube I := ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
    fun x => by funext i; simp,fun y => by funext i; simp⟩
  rw [size,size,← avg_equiv t P.load]
  congr 1
  funext x
  rw [renameBy,realize_load]
  simp only [card_image_of_injective _ e.injective]
  rfl

end Local
end Hypercube
