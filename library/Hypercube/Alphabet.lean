import Hypercube.PairCode
import Hypercube.Words
import Mathlib.Data.ZMod.Basic

namespace Hypercube.Renew
open Word

abbrev Bit := ZMod 2
abbrev Vec (u : ℕ) := V Bit u
abbrev low (b : ℕ) := 4*b+4
abbrev high (b : ℕ) := b+5
abbrev len (b : ℕ) := 5*b+4

theorem card_w (n : ℕ) : Fintype.card (W n) = 2^n := by
  simp [W,Cube]

theorem card_v (n : ℕ) : Fintype.card (Vec n) = 2^n := by
  simp [Vec,V,Bit,ZMod.card]

noncomputable def alphabet (b : ℕ) : W (len b) ≃ W (0+b) × Vec (low b) :=
  Fintype.equivOfCardEq (by
    rw [card_w,Fintype.card_prod,card_w,card_v,← pow_add]
    congr 1; unfold len low; omega)

noncomputable def nextAlphabet (b : ℕ) : (Vec (low b) × Vec (high b)) ≃ W (len (b+1)) :=
  Fintype.equivOfCardEq (by
    rw [card_w,Fintype.card_prod,card_v,card_v,← pow_add]
    congr 1; unfold len low high; omega)

theorem tags {I : Type} [Fintype I] {b : ℕ} (hc : Fintype.card I ≤ 7^b) :
    Nonempty (I ↪ Cube (Fin (3*b))) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [card_w (3*b),pow_mul]
  exact hc.trans (Nat.pow_le_pow_left (by decide) _)

noncomputable def linear {I : Type} [Fintype I] {b : ℕ} (hb : 1 ≤ b)
    (hc : Fintype.card I ≤ 7^b) :
    Code I (Vec (low b)) (Vec (low b) × Vec (high b)) :=
  makeCode (by unfold high low; omega) (by unfold high low; omega) (Classical.choice (tags hc))

end Hypercube.Renew
