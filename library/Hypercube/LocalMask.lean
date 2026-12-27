import Hypercube.LocalFour
import Hypercube.LocalCost
import Hypercube.Pad

namespace Hypercube
open Finset Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {f : Cube I → Bool}

noncomputable def Local.attach (P : Local f) :
    Local (masked f : Cube (I ⊕ J) → Bool) :=
  Local.realize (fun x => P.dist (x ∘ Sum.inl)) (fun S => S.disjSum univ) (by
    intro x y S h
    have he (i : I) (hi : i ∈ S) : (x ∘ Sum.inl) i = (y ∘ Sum.inl) i :=
      h _ (inl_mem_disjSum.mpr hi)
    have hz : x ∘ Sum.inr = y ∘ Sum.inr := funext fun j => h _ (inr_mem_disjSum.mpr (mem_univ j))
    refine ⟨P.locality _ _ _ he,fun hn => ?_⟩
    rw [masked,masked,hz,P.witness _ _ _ he hn])

theorem Local.size_attach (P : Local f) :
    (P.attach (J := J)).size = P.size + Fintype.card J := by
  have he (x : Cube (I ⊕ J)) :
      P.attach.load x = P.load (x ∘ Sum.inl) + Fintype.card J := by
    rw [Local.attach,Local.realize_load,Local.load]
    simp only [card_disjSum,card_univ,Nat.cast_add,Law.E,mul_add,
      sum_add_distrib,← sum_mul,Law.one,one_mul]
  rw [Local.size,Abstain.avg_union]
  simp only [he,avg_const,avg_add]
  change (avg fun x : Cube I => avg fun _ : Cube J => P.load x) + _ = _
  simp only [avg_const,Local.size]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
def Cover.unrename (e : I ≃ J) (P : Cover (rename e f)) : Cover f where
  atInput x := P.atInput (x ∘ e.symm) ∘ e
  contains x i b h := by
    have he := P.contains (x ∘ e.symm) (e i) b h
    simpa using he
  constant x y h := by
    have he : Mem (P.atInput (x ∘ e.symm)) (y ∘ e.symm) := by
      intro j b hj
      exact h (e.symm j) b (by simp [hj])
    obtain ⟨hs,hf⟩ := P.constant _ _ he
    refine ⟨by rw [hs],?_⟩
    simpa [rename,comp_def] using hf

theorem SCLower.renameBy {c : ℚ} (h : SCLower f c) (e : I ≃ J) :
    SCLower (rename e f) c := by
  intro P
  apply le_trans (h (P.unrename e))
  apply le_of_eq
  rw [scCost,scCost,← avg_equiv (pullback e.symm) _]
  congr 1
  funext x
  let r := P.atInput (x ∘ e.symm)
  change (width (r ∘ e) : ℚ) = ↑(width r)
  have he : (fixed (r ∘ e)).image e = fixed r := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (fixed_iff _ _).mpr ((fixed_iff (r ∘ e) i).mp hi)
    · intro hj
      exact mem_image.mpr ⟨e.symm j,by simpa using hj,e.apply_symm_apply _⟩
  change ((fixed (r ∘ e)).card:ℚ) = ((fixed r).card:ℚ)
  rw [← he,card_image_of_injective _ e.injective]

namespace LocalGap
variable {T M : Type} [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M]

noncomputable def gate_local (T M : Type) [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M] :
    Local (gate T M) :=
  ((Local.all xorAll).compose four_local).attach

theorem cheap_gate (hm : Fintype.card M = 7*Fintype.card T) :
    (gate_local T M).size = cheap T := by
  rw [gate_local,Local.size_attach,Local.size_all,four_price,hm]
  unfold cheap; push_cast; ring

end LocalGap
end Hypercube
