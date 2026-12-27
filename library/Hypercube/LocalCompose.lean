import Hypercube.Local

namespace Hypercube.Local
open Finset Function
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f : Cube I → Bool} {g : Cube J → Bool}
    (P : Local f) (Q : Local g)

def innerLaw (x : Cube (I × J)) (S : Finset I) :=
  Law.pi (fun i => if i ∈ S then Q.dist (block x i) else Law.point ∅)

def joint (x : Cube (I × J)) :=
  (P.dist (fun i => g (block x i))).bindPair (Q.innerLaw x)

theorem inner_match (x y : Cube (I × J)) (S : Finset I) (L : I → Finset J)
    (h : ∀ p ∈ joined S L, x p = y p) :
    (Q.innerLaw x S).p L = (Q.innerLaw y S).p L ∧
    ((Q.innerLaw x S).p L ≠ 0 → ∀ i ∈ S, g (block x i) = g (block y i)) := by
  have he (i : I) (hi : i ∈ S) : ∀ j ∈ L i, block x i j = block y i j :=
    fun j hj => h (i,j) ((joined_mem ..).mpr ⟨hi,hj⟩)
  simp only [innerLaw,Law.pi]
  constructor
  · apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi,if_pos hi]
      exact Q.locality _ _ _ (he i hi)
    · simp only [if_neg hi]
  · intro hn i hi
    apply Q.witness _ _ _ (he i hi)
    have hv := prod_ne_zero_iff.mp hn i (mem_univ _)
    rwa [if_pos hi] at hv

def compose : Local (comp f g) :=
  realize (P.joint Q) (fun a => joined a.1 a.2) (by
    rintro x y ⟨S,L⟩ h
    obtain ⟨ha,hb⟩ := Q.inner_match x y S L h
    by_cases hn : (Q.innerLaw x S).p L = 0
    · simp only [joint,Law.bindPair,← ha,hn,mul_zero,ne_eq,not_true_eq_false,
        false_implies,and_self]
    · have he := hb hn
      have hp := P.locality (fun i => g (block x i)) (fun i => g (block y i)) S he
      simp only [joint,Law.bindPair,← ha]
      exact ⟨by rw [hp],fun h => P.witness _ _ _ he (left_ne_zero_of_mul h)⟩)

theorem inner_budget (x : Cube (I × J)) (S : Finset I) :
    (Q.innerLaw x S).E (fun L => ((joined S L).card : ℚ)) =
      ∑ i, if i ∈ S then Q.load (block x i) else 0 := by
  have he (L : I → Finset J) : ((joined S L).card : ℚ) =
      ∑ i, if i ∈ S then ((L i).card:ℚ) else 0 := by
    rw [VariableCut.joined_total,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [he]
  rw [Law.E_sum _ (fun i (L : I → Finset J) => if i ∈ S then ((L i).card : ℚ) else 0)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [if_pos hi,innerLaw]
    rw [Law.marginal _ i (fun L : Finset J => (L.card:ℚ)),if_pos hi]
    rfl
  · simp [hi]

def demand (x : Cube I) (i : I) := (P.dist x).E fun S => if i ∈ S then 1 else 0

theorem demand_local (x y : Cube I) (i : I) (h : ∀ j, j ≠ i → x j = y j) :
    P.demand x i = P.demand y i := by
  have he (x : Cube I) : P.demand x i = 1 - ∑ S with i ∉ S, (P.dist x).p S := by
    simp only [demand,Law.E,mul_ite,mul_zero,mul_one,← sum_filter]
    have h' := sum_filter_add_sum_filter_not univ (fun S : Finset I => i ∈ S) (P.dist x).p
    rw [(P.dist x).one] at h'
    linarith
  rw [he x,he y]
  congr 1
  apply sum_congr rfl
  intro S hS
  exact P.locality _ _ _ fun j hj => h j (fun hh => (mem_filter.mp hS).2 (hh ▸ hj))

theorem demand_sum (x : Cube I) : ∑ i, P.demand x i = P.load x := by
  have he (S : Finset I) : (S.card:ℚ) = ∑ i, if i ∈ S then 1 else 0 := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  unfold load
  simp only [he]
  exact (Law.E_sum _ (fun i S => if i ∈ S then 1 else 0)).symm


theorem load_compose (x : Cube (I × J)) :
    (P.compose Q).load x =
    ∑ i, P.demand (fun j => g (block x j)) i * Q.load (block x i) := by
  rw [compose,realize_load,joint,Law.E_bindPair]
  simp only [inner_budget]
  rw [Law.E_sum _ (fun i (S : Finset I) => if i ∈ S then Q.load (block x i) else 0)]
  apply sum_congr rfl
  intro i _
  simp only [demand,Law.E,sum_mul]
  apply sum_congr rfl
  intro S _
  split <;> ring

theorem individual (i : I) :
    avg (fun x : I → Cube J => P.demand (g ∘ x) i * Q.load (x i)) =
      avg (fun x : I → Cube J => P.demand (g ∘ x) i * Q.size) := by
  rw [resample_avg i]
  congr 1
  funext x
  have he (z : Cube J) : P.demand (g ∘ update x i z) i = P.demand (g ∘ x) i :=
    P.demand_local _ _ i (by intro j hj; simp [hj])
  simp only [he,update_self,avg_scale]
  rfl

theorem size_compose :
    (P.compose Q).size =
      avg (fun x : Cube (I × J) => P.load (fun i => g (block x i))) * Q.size := by
  let e : (I → Cube J) ≃ Cube (I × J) :=
    ⟨uncurry,curry,fun _ => rfl,fun _ => rfl⟩
  rw [size,← avg_equiv e,← avg_equiv e (fun x => P.load (fun i => g (block x i)))]
  simp only [load_compose]
  change avg (fun x : I → Cube J => ∑ i, P.demand (g ∘ x) i * Q.load (x i)) =
    avg (fun x : I → Cube J => P.load (g ∘ x)) * Q.size
  rw [← Probe.scale_right]
  simp only [← demand_sum,sum_mul]
  rw [VariableCut.sum_avg (fun i x => P.demand (g ∘ x) i * ∑ j, Q.demand (x i) j),
    VariableCut.sum_avg (fun i x => P.demand (g ∘ x) i * Q.size)]
  exact sum_congr rfl fun i _ => by simp only [demand_sum]; exact individual P Q i

theorem size_mul (h : avg (fun x => sign (g x)) = 0) :
    (P.compose Q).size = P.size * Q.size := by
  rw [size_compose,avg_push g h]
  rfl

theorem size_all (f : Cube I → Bool) : ((all f).compose Q).size = Fintype.card I * Q.size := by
  rw [size_compose]
  simp only [load,all,Law.E_point,card_univ,avg_const]

end Hypercube.Local
