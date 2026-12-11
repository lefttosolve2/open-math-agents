import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1
import Mathlib

/-
# Finite abelian groups and integral defining polynomials

Separate the abelian case from the inverse Galois problem for noncommutative
subgroups. For the latter, a field realization suffices: the minimal polynomial
of an integral primitive element has integer coefficients and the given extension
as its splitting field.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1

open Polynomial IntermediateField

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/mo-497448.lean#L589-L622 (via LTS Wiki)
/-- A finite Galois realization over `ℚ` gives a monic integral defining polynomial. -/
lemma exists_monic_int_realization (G : Type) [Group G] [Finite G]
    (h : InverseGalois.IsRealizable ℚ G) :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (G ≃* (f.map (Int.castRingHom ℚ)).Gal) := by
  obtain ⟨⟨⟨L, hL, hAlg, hGal, e⟩⟩⟩ := h
  let : Field L := hL
  let : Algebra ℚ L := hAlg
  let : IsGalois ℚ L := hGal
  let : Finite (L ≃ₐ[ℚ] L) := Finite.of_equiv G e.toEquiv
  let : FiniteDimensional ℚ L := IsGalois.finiteDimensional_of_finite ℚ L
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨d, hd⟩ := (IsGalois.integral ℚ a).exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) a
  let b : L := d • a
  have hb : ℚ⟮b⟯ = ⊤ := by
    apply top_unique
    rw [← ha, adjoin_simple_le_iff]
    have hdQ : ((d : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    have hdL : algebraMap ℚ L ((d : ℤ) : ℚ) ≠ 0 := by
      intro hzero
      exact hdQ ((algebraMap ℚ L).injective (hzero.trans (map_zero _).symm))
    have hinv := (ℚ⟮b⟯).inv_mem ((ℚ⟮b⟯).algebraMap_mem ((d : ℤ) : ℚ))
    have hmul := (ℚ⟮b⟯).mul_mem hinv (mem_adjoin_simple_self ℚ b)
    have hb_eq : b = algebraMap ℚ L ((d : ℤ) : ℚ) * a := by
      simp [b, Submonoid.smul_def, zsmul_eq_mul]
    simpa only [hb_eq, ← mul_assoc, inv_mul_cancel₀ hdL, one_mul] using hmul
  have hsplit : (minpoly ℚ b).IsSplittingField ℚ L := by
    refine ⟨IsGalois.splits ℚ b, ?_⟩
    rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hb,
      adjoin_simple_toSubalgebra_of_isAlgebraic (IsGalois.integral ℚ b).isAlgebraic]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (IsGalois.integral ℚ b), minpoly.aeval _ _⟩
  have heq : (minpoly ℤ b).map (Int.castRingHom ℚ) = minpoly ℚ b :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hd).symm
  refine ⟨minpoly ℤ b, minpoly.monic hd, ?_⟩
  rw [heq]
  exact ⟨minpoly.irreducible (IsGalois.integral ℚ b),
    ⟨e.trans (Polynomial.IsSplittingField.algEquiv L (minpoly ℚ b)).autCongr⟩⟩

/-- Monic integer polynomial realizations for the abelian subgroups. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
    4 ≤ n → 4 ≤ Nat.card H → (∀ x y : H, x * y = y * x) →
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (H ≃* (f.map (Int.castRingHom ℚ)).Gal)

/-- Galois realization over the rationals for the noncommutative subgroups. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
    4 ≤ n → 4 ≤ Nat.card H → (∃ x y : H, x * y ≠ y * x) → InverseGalois.IsRealizable ℚ H

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1.H2 := by
  intro habelian hnonabelian n H hn hcard
  by_cases hcomm : ∀ x y : H, x * y = y * x
  · exact habelian n H hn hcard hcomm
  · push Not at hcomm
    exact exists_monic_int_realization H (hnonabelian n H hn hcard hcomm)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1
