import OMAStatements.S_mo_363373
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.GroupTheory.Perm.Fin

-- Problem: A_5 is not the point group of a lattice in ℝ^3 (MathOverflow 363373)
-- Upstream: formal-conjectures statements/mo-363373.lean (declaration OMA.S_mo_363373.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- An integer 3×3 matrix with M^5 = 1 is 1: over ℚ its minimal polynomial divides
-- (X - 1) Φ_5 and the characteristic polynomial (degree 3), and Φ_5 is irreducible of degree 4.
-- The 5-cycle of A_5 would map to such a matrix.

namespace OMA.P363373

open Polynomial

theorem rat_case (A : Matrix (Fin 3) (Fin 3) ℚ) (hA : A ^ 5 = 1) : A = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have h5 : minpoly ℚ A ∣ (X - 1) * cyclotomic 5 ℚ := by
    apply minpoly.dvd
    rw [mul_comm, cyclotomic_prime_mul_X_sub_one]
    simp [hA]
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdeg : (minpoly ℚ A).natDegree ≤ 3 := by
    have := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) (Matrix.charpoly_monic A).ne_zero
    simpa using this
  have hnd : ¬ cyclotomic 5 ℚ ∣ minpoly ℚ A := by
    intro hd
    have := natDegree_le_of_dvd hd (minpoly.ne_zero hint)
    rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_five] at this
    omega
  have hcop : IsCoprime (cyclotomic 5 ℚ) (minpoly ℚ A) := (hirr.coprime_iff_not_dvd).2 hnd
  have h1 : minpoly ℚ A ∣ X - 1 := hcop.symm.dvd_of_dvd_mul_right h5
  have h2 : aeval A (X - 1 : ℚ[X]) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero h1 (minpoly.aeval ℚ A)
  simpa [sub_eq_zero] using h2

theorem int_case (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : M ^ 5 = 1) : M = 1 := by
  have h := rat_case ((Int.castRingHom ℚ).mapMatrix M) (by rw [← map_pow, hM, map_one])
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have h' : M.map (Int.castRingHom ℚ) = (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h
  simpa using h'

end OMA.P363373

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  have hmem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
    decide
  set c : alternatingGroup (Fin 5) := ⟨finRotate 5, hmem⟩ with hc
  have hc5 : c ^ 5 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    show (finRotate 5 : Equiv.Perm (Fin 5)) ^ 5 = 1
    decide
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    rw [Subgroup.coe_one] at this
    have h' : (finRotate 5 : Equiv.Perm (Fin 5)) ≠ 1 := by decide
    exact h' this
  have hN : f c ^ 5 = 1 := by rw [← map_pow, hc5, map_one]
  have hM : ((f c : Matrix (Fin 3) (Fin 3) ℤ)) ^ 5 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hN, Units.val_one]
  have h1 := OMA.P363373.int_case _ hM
  have h2 : f c = f 1 := by
    rw [map_one]
    exact Units.ext h1
  exact hc1 (hf h2)
