import OMAStatements.S_mo_418300
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
The example is the ideal `(x, y)` in the affine plane over the rationals,
with the first copy of the ring mapped in by multiplication by `x`.
If that ideal is flat, the relation `y • x - x • y = 0` must be trivial.
Differentiating its scalar relations in `y` at the origin forces all the
coefficients in the expression for `x` to vanish at the origin. The same
holds for the factors in the ideal, so the `x` derivative of that expression
at the origin is zero. But the `x` derivative of `x` is one.
-/

open scoped BigOperators

namespace OMA.MO418300

open MvPolynomial

noncomputable section

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev x : R := X 0
private abbrev y : R := X 1
private abbrev I : Ideal R := Ideal.span ({x, y} : Set R)

private theorem x_mem : x ∈ I := Ideal.subset_span (by simp)
private theorem y_mem : y ∈ I := Ideal.subset_span (by simp)

private theorem constantCoeff_eq_zero {p : R} (hp : p ∈ I) : constantCoeff p = 0 := by
  apply (Ideal.span_le.mpr ?_ : I ≤ RingHom.ker (constantCoeff : R →+* ℚ)) hp
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl <;> simp [RingHom.mem_ker]

private def slope (i : Fin 2) : R →+ ℚ :=
  constantCoeff.toAddMonoidHom.comp (pderiv i).toLinearMap.toAddMonoidHom

private theorem slope_mul (i : Fin 2) (p q : R) :
    slope i (p * q) = constantCoeff p * slope i q + constantCoeff q * slope i p := by
  change constantCoeff (pderiv i (p * q)) = _
  rw [pderiv_mul]
  simp [slope, mul_comm, add_comm]

private theorem not_flat : ¬ Module.Flat R I := by
  intro flat
  let f : Fin 2 → R := ![y, -x]
  let z : Fin 2 → I := ![⟨x, x_mem⟩, ⟨y, y_mem⟩]
  have relation : ∑ i, f i • z i = 0 := by
    apply Subtype.ext
    simp [f, z, Fin.sum_univ_two, mul_comm]
  obtain ⟨k, a, w, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero relation
  have ha₀ (j : Fin k) : constantCoeff (a 0 j) = 0 := by
    have h := congrArg (slope 1) (ha j)
    simp [f, Fin.sum_univ_two, slope, pderiv_X] at h
    exact h
  have hx : slope 0 x = slope 0 (∑ j, a 0 j * (w j : R)) := by
    have h := congrArg (fun u : I => (u : R)) (hz 0)
    simp only [z, Matrix.cons_val_zero, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at h
    exact congrArg (slope 0) h
  have hsum : slope 0 (∑ j, a 0 j * (w j : R)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [slope_mul, ha₀ j, constantCoeff_eq_zero (w j).property, zero_mul, zero_mul, add_zero]
  rw [hsum] at hx
  simp [slope] at hx

private def included : R →ₗ[R] I :=
  (LinearMap.toSpanSingleton R R x).codRestrict I (fun r => I.smul_mem r x_mem)

private theorem included_injective : Function.Injective included := by
  intro a b h
  have hmul : a * x = b * x := congrArg Subtype.val h
  exact (mul_left_inj' (X_ne_zero 0)).mp hmul

end

end OMA.MO418300

open OMA.MO418300 in
theorem OMA.solution : type_of% @OMA.S_mo_418300.main := by
  intro h
  have dimension : ringKrullDim R = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  have hfree := h R dimension R I R included I.subtype included_injective Subtype.val_injective
  have : Module.FinitePresentation R I := Module.finitePresentation_of_finite R I
  have : Module.Projective R I := Module.freeLocus_eq_univ_iff.mp hfree
  exact not_flat inferInstance
