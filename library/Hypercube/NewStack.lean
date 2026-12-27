import Hypercube.Crown
import Hypercube.TrackBoth
import Hypercube.Alphabet

namespace Hypercube.Renew
open Word Finset Function

abbrev Raw := W 9

structure Stack (Y : Type) [Fintype Y] [DecidableEq Y] (n h : ℕ) (L : ℚ) where
  I : Type
  ft : Fintype I
  de : DecidableEq I
  card : @Fintype.card I ft = n
  fn : (I → Raw) → Y
  cut : VariableCut fn
  cert : @Soft I Raw Y de _ _ _ fn ((2/11)^h)
  uniform : @UniformWord I Raw Y ft de _ _ fn cut
  pos : 1 ≤ L
  ready : ∀ d, @Ready I Raw Y ft de _ fn cut L d (tax d)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {n h : ℕ} {L : ℚ}

def Stack.map (A : Stack X n h L) (e : X ≃ Y) : Stack Y n h L := by
  letI := A.ft
  letI := A.de
  exact ⟨A.I,A.ft,A.de,A.card,_,A.cut.map e,A.cert.map e,A.uniform.map e,
    A.pos,fun d => ready_copy A.cut _ (A.ready d) (fun _ => rfl)⟩

def seed : Stack (W (len 1)) 1 0 1 := by
  refine ⟨Unit,inferInstance,inferInstance,by simp,root,unit _,?_,unit_law _,le_rfl,?_⟩
  · rw [pow_zero]; exact rootFlow.soft
  intro d
  have hh : ∀ x, (((unit Raw).keep x).card:ℚ) = 1 := by simp [unit]
  refine ⟨?_,erase (unit Raw),?_,?_⟩
  · intro t ht _
    simp only [pgf,unit,card_univ,Fintype.card_unit,pow_one,avg_const,R,mul_one]
    linarith [sq_nonneg t]
  · intro x
    change (((unit Raw).keep x).card:ℚ) ≤ _
    rw [hh]; linarith [cap_one (L := 1) le_rfl d]
  · have ht (x : Unit → Raw) : smallCell (unit Raw) (erase (unit Raw)) 1 d x :=
      ⟨rfl,(hh x).le.trans (cap_one le_rfl d)⟩
    apply le_trans _ (tax_pos d)
    rw [← avg_const (X := Unit → Raw) (0:ℚ)]
    exact avg_mono fun x => (show miss (unit Raw) (erase (unit Raw)) 1 d x = 0 from if_pos (ht x)).le

def finish {b k : ℕ} (A : Stack (W (k+b)) n h L) :
    Stack (W k) (7^b*n) (b+h) (s^b*L) := by
  let C := crown b k
  letI := A.ft
  letI := A.de
  letI := C.ft
  letI := C.de
  refine ⟨C.J × A.I,inferInstance,inferInstance,?_,_,C.cut.compose A.cut,?_,
    C.uniform.compose A.uniform,times_one A.pos b,?_⟩
  · rw [Fintype.card_prod,C.card,A.card]
  · rw [pow_add]; exact C.cert.soft.compose A.cert
  intro d
  apply relax _ (C.up A.cut d A.pos A.uniform (A.ready _))
  unfold room; split <;> linarith [tax_pos d]

noncomputable def boost {b : ℕ} (hb : 1 ≤ b) (A : Stack (W (len b)) n h L) :
    Stack (W (len (b+1))) ((7^b+2)*n) (b+h) (extend (s^b*L) L b) := by
  let D := A.map (alphabet b)
  let C := crown b 0
  letI := D.ft
  letI := D.de
  letI := C.ft
  letI := C.de
  let E := linear hb C.card.le
  apply Stack.map _ (nextAlphabet b)
  refine ⟨(C.J ⊕ Bool) × D.I,inferInstance,inferInstance,?_,_,added C.cut E D.cut,?_,
    (uniform C.cut E).compose D.uniform,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,C.card,D.card]
  · rw [pow_add]; exact (cert _ E _ C.marked).compose D.cert
  · unfold extend
    apply le_add_of_le_of_nonneg (times_one D.pos b)
    exact mul_nonneg (by positivity) (zero_le_one.trans D.pos)
  intro d
  have hr := C.up (D.cut.map Prod.fst) d D.pos D.uniform.fst
    (ready_copy D.cut _ (D.ready _) (fun _ => rfl))
  rw [room,if_neg (by omega)] at hr
  exact merge _ _ _ D.uniform (times_one D.pos b) D.pos hb hr (D.ready _)

end Hypercube.Renew
