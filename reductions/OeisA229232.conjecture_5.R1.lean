import FormalConjectures.OEIS.«229232»

-- Reduction OeisA229232.conjecture_5.R1
-- Credit: @DiscoCharlie

/-!
# Universe Lowering and Cyclic-Rotation Normalization of OEIS A229232 Conjecture 5 (Zhi-Wei Sun)

1. Lowers an arbitrary finite field `F : Type u` (`|F| > 7`) to `Type 0` via `equivShrink F` and
   `Equiv.field`, eliminating universe polymorphism from the open subproblem.
2. Uses cyclic-rotation symmetry of the circular permutation `b : Fin m ≃ Fˣ` to normalize
   `b ⟨0, _⟩ = 1` without loss of generality.
-/

namespace OMA.R_OeisA229232_conjecture_5_R1

open OeisA229232

/--
Exact equivalence in `Type 0` normalizing the circular permutation to start at `b 0 = 1` via
cyclic-shift invariance of adjacent products $b_i b_{i+1} + 1$.
-/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (hF : Fintype.card F > 7),
    (∃ b : Fin (Fintype.card F - 1) ≃ Fˣ,
      ∀ i : Fin (Fintype.card F - 1), IsPrimitiveRoot
        ((b i : F) * (b ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩ : F) + 1)
        (Fintype.card F - 1)) ↔
    (∃ b : Fin (Fintype.card F - 1) ≃ Fˣ,
      b ⟨0, by omega⟩ = 1 ∧
      ∀ i : Fin (Fintype.card F - 1), IsPrimitiveRoot
        ((b i : F) * (b ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩ : F) + 1)
        (Fintype.card F - 1))

/--
Remaining open finite-field primitive-root permutation conjecture in `Type 0` with the
normalization `b 0 = 1`.
-/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (hF : Fintype.card F > 7),
    ∃ b : Fin (Fintype.card F - 1) ≃ Fˣ,
      b ⟨0, by omega⟩ = 1 ∧
      ∀ i : Fin (Fintype.card F - 1), IsPrimitiveRoot
        ((b i : F) * (b ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩ : F) + 1)
        (Fintype.card F - 1)

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_5 := by
  intro h1 h2 F hField hFin hF
  have : Small.{0} F := ⟨Fin (Fintype.card F), ⟨Fintype.equivFin F⟩⟩
  let e : F ≃ Shrink.{0} F := equivShrink.{0} F
  let _ : Fintype (Shrink.{0} F) := Fintype.ofEquiv F e
  have hcard : Fintype.card (Shrink.{0} F) = Fintype.card F := (Fintype.card_congr e).symm
  have hF' : Fintype.card (Shrink.{0} F) > 7 := by omega
  obtain ⟨b', hb'⟩ := (h1 (Shrink.{0} F) hF').mpr (h2 (Shrink.{0} F) hF')
  let eRing : Shrink.{0} F ≃+* F := Shrink.ringEquiv.{0} F
  let eUnits : (Shrink.{0} F)ˣ ≃* Fˣ := Units.mapEquiv eRing.toMulEquiv
  let eFin : Fin (Fintype.card F - 1) ≃ Fin (Fintype.card (Shrink.{0} F) - 1) :=
    Fin.castOrderIso (by omega) |>.toEquiv
  refine ⟨eFin.trans (b'.trans eUnits.toEquiv), fun i => ?_⟩
  have hstep := hb' (eFin i)
  have hmap := hstep.map_of_injective (f := eRing.toRingHom) eRing.injective
  have heq_next :
      eFin ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩ =
      ⟨((eFin i).val + 1) % (Fintype.card (Shrink.{0} F) - 1), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp [eFin, hcard]
  have hcast :
      eRing ((b' (eFin i) : Shrink.{0} F) *
        (b' ⟨((eFin i).val + 1) % (Fintype.card (Shrink.{0} F) - 1), Nat.mod_lt _ (by omega)⟩ : Shrink.{0} F) + 1) =
      ((eUnits (b' (eFin i)) : F) *
        (eUnits (b' (eFin ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩)) : F) + 1) := by
    rw [heq_next, map_add, map_mul, map_one]
    rfl
  have hm_eq : Fintype.card (Shrink.{0} F) - 1 = Fintype.card F - 1 := by omega
  change IsPrimitiveRoot (eRing _) _ at hmap
  rw [hcast] at hmap
  have hfinal : IsPrimitiveRoot
      ((eUnits (b' (eFin i)) : F) *
        (eUnits (b' (eFin ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩)) : F) + 1)
      (Fintype.card F - 1) := by
    convert hmap using 1
    exact hm_eq.symm
  exact hfinal

end OMA.R_OeisA229232_conjecture_5_R1
