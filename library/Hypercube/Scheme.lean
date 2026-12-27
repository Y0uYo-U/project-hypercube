import Hypercube.Sparse

namespace Hypercube
open Finset Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {M L K b d : ℕ} {a : ℚ} {f : Cube I → Bool} {P : Cuts f d}

/-- Transport the multi-output certificate along an arbitrary reindexing. -/
def Locator.renameBy (L : Locator P a) (e : I ≃ J) : Locator (P.renameBy e) a where
  p r := L.p (r ∘ e)
  rate_nonneg := L.rate_nonneg
  start := L.start
  nonneg r := L.nonneg _
  step r i hi := by
    dsimp only
    rw [pull_update,pull_update]
    exact L.step (r ∘ e) (e.symm i) (by simp [hi])
  done r h := by
    apply L.done
    intro x y
    apply P.agree_cell
    intro i hi
    have h0 := h (x ∘ e.symm) (y ∘ e.symm)
    have hk : e i ∈ (P.renameBy e).keep (fill r (x ∘ e.symm)) := by
      have he : fill r (x ∘ e.symm) ∘ e = fill (r ∘ e) x := by
        funext j; simp [fill]
      change e i ∈ (P.keep _).image e
      rw [he]
      exact mem_image_of_mem _ hi
    have he := (P.renameBy e).cell_agree _ _ h0 (e i) hk
    simpa [fill] using he

/-- This variant also retains the manuscript's stronger (2) as
part of the witness. All arrays are ordinary fixed finite sets. -/
theorem dense_scheme (P : Cuts f d) (hk : 2 * (d+b+1) ≤ K*b)
    (hm : 2^K * L ≤ M) (hp : 0 < M) (hb : b ≤ M) (hw : 4 ≤ b)
    (ha : 1 ≤ a * L) (hr : 0 ≤ a) :
    ∃ A : Addresses P (Fin M) b a,
      ∀ Q : Finset (Fin M), Q.card ≤ L → b*(A.listOf Q).card ≤ 2*Q.card := by
  let T := P.partition.cells
  have hc : Fintype.card (↥T) ≤ 2^d := by
    rw [Fintype.card_coe]
    exact (cell_count P.partition).le
  obtain ⟨B,hs,hd⟩ := Sparse.exists_dense hc hk hm hp hb
  let z : ↥T := ⟨P.cell (fun _ => false),mem_image_of_mem _ (mem_univ _)⟩
  let bits : Face I → Finset (Fin M) := fun c => if h : c ∈ T then B ⟨c,h⟩ else B z
  have size (c : Face I) : (bits c).card = b := by
    unfold bits
    split <;> apply hs
  have strong (Q : Finset (Fin M)) (hq : Q.card ≤ L) :
      b*(T.filter fun c => bits c ⊆ Q).card ≤ 2*Q.card := by
    have hu : (T.filter fun c => bits c ⊆ Q) ⊆
        ((univ.filter fun c => B c ⊆ Q).image Subtype.val) := by
      intro c h
      obtain ⟨hc,hb⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨⟨c,hc⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa [bits,hc] using hb
    exact (Nat.mul_le_mul_left b ((card_le_card hu).trans card_image_le)).trans (hd Q hq)
  have weak (Q : Finset (Fin M)) (h : a*Q.card < 1) :
      2*(T.filter fun c => bits c ⊆ Q).card ≤ Q.card := by
    have hq : Q.card ≤ L := by
      by_contra! hl
      have e := mul_le_mul_of_nonneg_left (show (L : ℚ) ≤ Q.card by exact_mod_cast hl.le) hr
      linarith
    have h4 := (Nat.mul_le_mul_right _ hw).trans (strong Q hq)
    omega
  exact ⟨⟨bits,size,weak⟩,strong⟩

end Hypercube
