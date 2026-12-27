import Hypercube.Shift

namespace Hypercube.Renew
open Function
variable {I G : Type} [AddCommGroup G] {q u k : ℕ}

def first (e : k ≤ u) : V G u →+ V G k where
  toFun v a := v ⟨a.val,by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def stretch (v : V G k) : V G u := fun i => if hi : i.val < k then v ⟨i.val,hi⟩ else 0

@[simp] theorem first_stretch (e : k ≤ u) (v : V G k) :
    first e (stretch v) = v := by
  funext i
  change stretch (u := u) v ⟨i.val,by omega⟩ = v i
  simp [stretch]

def row (h : k+q ≤ u+1) (e : k ≤ u) (z : I ↪ Cube (Fin q)) :
    I ⊕ Bool → V G u →+ (V G u × V G k)
  | .inl i => (AddMonoidHom.id _).prod (slide h (z i))
  | .inr false => (AddMonoidHom.id _).prod 0
  | .inr true => (0 : V G u →+ V G u).prod (first e)

def makeCode (h : k+q ≤ u+1) (e : k ≤ u) (z : I ↪ Cube (Fin q)) :
    Code I (V G u) (V G u × V G k) where
  L := row h e z
  masks := by
    rintro ⟨x,y⟩
    refine ⟨x,stretch y,?_⟩
    change (x,(0:V G k)) + ((0:V G u), first e (stretch y)) = _
    simp
  distinct := by
    rintro i j hn ⟨x,y⟩
    obtain ⟨v,hv⟩ := reach h (show z i ≠ z j from fun he => hn (z.injective he))
      (y - slide h (z j) x)
    refine ⟨v,x-v,?_⟩
    change (v,slide h (z i) v) + (x-v,slide h (z j) (x-v)) = _
    rw [map_sub]
    apply Prod.ext
    · exact add_sub_cancel _ _
    change slide h (z i) v + (slide h (z j) x - slide h (z j) v) = y
    calc
      _ = slide h (z i) v - slide h (z j) v + slide h (z j) x := by abel
      _ = y := by rw [hv,sub_add_cancel]

end Hypercube.Renew
