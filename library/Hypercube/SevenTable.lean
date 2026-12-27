import Hypercube.Seven

namespace Hypercube.Seven
open Function Finset

/-! Exact table: each base-32 digit is four times the credit in units
of a query, indexed by the seven ternary digits none, false, true.
The packed constants are untrusted witnesses. The Lean kernel verifies
all single-coordinate transitions and all eligible terminal states. -/
def trit : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def index (z : Face I) :=
  729*trit (z 0) + 243*trit (z 1) + 81*trit (z 2) +
  27*trit (z 3) + 9*trit (z 4) + 3*trit (z 5) + trit (z 6)

def packed : ℕ :=
  0x5ad2b5a52b42d695ad295a12b42d6942cfb5ad6b4a5285ad2b5a52b425285a5084192942d28420cb4a16942527420cb41ef7aed695ad2b5a56b4ad694ad095a12b42167dad6b5ad294ad695ad694a12942d6b420f94a129421075a5094a10832106424f63d72b4256842cfb5a52b42167c2cf859ecb36d6b4a50841f6942528420c941f283dcc5c24f8418c7aed07c20c7bd6f7adef5ada8b5ad6b4a5285ad6b5a52942d6b5a50941f6b5ad694a50b5a56b4a5684a50b4a108325295ad2841d2942d28420c841f683dec5dad2b5a56942d6b5ad6b5ad29425284a0fb5ad6b4a5285ad6b5ad6b5a5294a50841f2942568420cb5ad6b5ad6b420f849ef7b65284ad08419294a528420f841f0831cc5dad695a1093e5284a50849f083e10631cb841f0b3d8f5c20f941ef7b58c5bdeb5ad12942d28420c94a16942106424fb41ef7aed6b5a50941f2b42d6942cf849f683def5c20fb41ef62e1065a0f7bd6c72ecc6b568b4a16942d07ca5094a1093e106420c7bd76b5a528420f94a1294a107c20f841ec62e507c20c7b17283e107bded7316c72d6b4420c949cf7ae107420c63d6c7adef5ada8b5ad0831ef6c20c841cc7adef6bd8b5ad0f7b5ef5ad687b16f62d6b42d686ad08412d6b5ad6b5ad6b4ad6b4a5094a1294a107dad6b5ad6b5ad695ad295a12942528424fb5ad6b5ad6b5a5094a10832507c20f7bdb6b4ad695a50b5a56b5a5284ad094a10832d695ad694a16b4ad6b4a5095a16b5a127cad094a10832d694a52841d0b3e107b1eb94a12942507da50b5ad283e106420f73172942529420fb4a12942106420c841ec72e127c20f7bdb683e107bd8b7bd6c62d6b45ad6b5a52942d6b5ad694a56b5a528420fb5a56b4ad285ad2b5a56b4ad285a50b41f2942568420c94a129421074a0f8418f62ed695ad2b4a16b4ad6b4a5095a129421065ad2b5a56942d695ad2b4a16b4ad285a0f95a12b425274ad094a10832167c20c7bd72942568420c94a16b5a107c24f849ec72ed285ad2b41f6942d285a0fb41f683ecc6c20c859ef7ae1064a0f7b16f7adef5b56894a52942107ca50b5ad083e107c20f631729425284a0f95a12b42167c20c8418f7ae107c24f7bdb0832127b1eb7316c72d6b45ad2b4a1683e5685ad6849f0b3e507bdeb95a129421064ad094a10832167ca0f7bd70b3e1063deb859f083d8f5b2cd7316b6a2107420c7b170832d6b3ded63d6f7b56b4420c841cf62e527420c7bd6f7adec5b56863d6c7ad6b43deb7bdab5a16d42d6842092942528424fb4a12942106420c841cc7ae5294a50841f6b4a56842cf841d08318f5c20f941ef7b6d07c20c7bd6f62dec5ad68b4a16942d07da5094a10832527420c7bd72942d6b420fb4a16b5a507c20cb5acf7b61064a0f7b17683e107bd8b7bd6f7b56b4420c8418f7aed07c24f7bd6f7ad8f5ada8841f083d8c5da0f849ef7adec5bded5ad0c72dcc5ad68b31ac72dab435685ad08412d6b4ad0849f6b5a528420fb5ad0831ef6ca5095a108325684ad0859f08325273deb841f0b3d8f5c24f8418c7adef6bdeb5ad16942d695a0f94a1294a107c20c841cf62e5284ad0841929425284a0f841d0831ec5c20c859ef7ae127c20f7bdac7ad8f5ad68941f0b3def5c20f841ec62def6b1eb5ad1283e167bdeb84190831ef5bd8b7bd6d5a1cc5b2cd5b50c72dcc5ad685ad0b6a1082420f8418c72e507ca0f7316f7b5ec5ad68841f0831cc5c2cf859ecb358f5bdeb5b50c62def5ad687bd6f7ad6d42d686ad08412d07da0fb31b0832107b1cb7bd6f62dab4424f849ec72e106420f7316c7adef6ad687bd6f7adab43deb6316b5a16d42d684208f62def5b5687b16f7b56b42d685ad08411ef6b1eb5ad0f7ad8f5ada85ad0b5a10822d685b508411ab42d68420884110821080

def creditN (r : Face I) : ℕ := (packed >>> (5 * index r)) % 32
def p (r : Face I) : ℚ := (creditN r : ℚ)/22

def valid (r : Face I) (i : I) : Prop :=
  r i = none → creditN (update r i (some false)) + creditN (update r i (some true))
     ≤ 2*(creditN r+4)
instance (r : Face I) (i : I) : Decidable (valid r i) := by unfold valid; infer_instance

def ready (r : Face I) : Prop :=
  ∀ i ∈ keep (fill r (fun _ => false)), r i ≠ none
instance (r : Face I) : Decidable (ready r) := by unfold ready; infer_instance

def checked (r : Face I) : Prop :=
  (∀ i : Fin 7, valid r i) ∧
   (creditN r = 22 ∨ ∃ i : Fin 7, r i = none ∧ uses (dir (fill r (fun _ => false))) i)
instance (r : Face I) : Decidable (checked r) := by unfold checked; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem all_faces : ∀ a b c d e f g : Option Bool, checked (tuple a b c d e f g) := by
  decide +kernel

theorem table (r : Face I) : checked r := by
  have he := all_faces (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)
  rwa [eta] at he

theorem start : p blank = 0 := by decide +kernel
theorem nonneg (r : Face I) : 0 ≤ p r := div_nonneg (Nat.cast_nonneg _) (by norm_num)
theorem step : Step (2/11) p := by
  intro r i hi
  have hv : creditN (update r i (some false)) + creditN (update r i (some true))
      ≤ 2*(creditN r+4) := (table r).1 i hi
  have he : ((creditN (update r i (some false)) : ℚ)+creditN (update r i (some true))) ≤
      2*((creditN r:ℚ)+4) := by exact_mod_cast hv
  unfold p
  linarith

theorem done (r : Face I) (h : ready r) : 1 ≤ p r := by
  rcases (table r).2 with he|⟨i,hi,hu⟩
  · norm_num [p,he]
  · exact (h i ((in_keep ..).mpr hu) hi).elim

end Hypercube.Seven
