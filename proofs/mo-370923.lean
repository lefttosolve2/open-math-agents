import OMAStatements.S_mo_370923
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Algebra.Module.Alternating.Basic

noncomputable section

namespace OMA.P_mo_370923

open OMA.S_mo_370923
open Set Filter Metric MeasureTheory Polynomial Matrix
open scoped Manifold BigOperators ComplexConjugate

/-! ### Section 1. The `S₄` quartic field `ℚ[X]/(X⁴ - X - 1)`, the order `ℤ + 4·O_K`,
and algebraically independent positive reals `r₁, r₂` -/

private def p4 : ℚ[X] := X ^ 4 - X - 1

private def p4Z : ℤ[X] := X ^ 4 - X - 1

private lemma p4_monic : p4.Monic := by
  unfold p4
  have h1 : (X - 1 : ℚ[X]).degree < (X ^ 4 : ℚ[X]).degree := by
    refine lt_of_le_of_lt (degree_sub_le _ _) ?_
    rw [max_lt_iff, degree_X_pow, degree_X, degree_one]; exact ⟨by norm_num, by norm_num⟩
  have heq : (X ^ 4 - X - 1 : ℚ[X]) = X ^ 4 - (X + 1) := by ring
  rw [heq]
  refine Monic.sub_of_left (monic_X_pow 4) ?_
  refine lt_of_le_of_lt (degree_add_le _ _) ?_
  rw [max_lt_iff, degree_X_pow, degree_X, degree_one]; exact ⟨by norm_num, by norm_num⟩

private lemma p4_natDegree : p4.natDegree = 4 := by
  unfold p4
  have heq : (X ^ 4 - X - 1 : ℚ[X]) = X ^ 4 - (X + 1) := by ring
  rw [heq, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 4
  · refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    simp

private lemma p4Z_monic : p4Z.Monic := by
  unfold p4Z
  have heq : (X ^ 4 - X - 1 : ℤ[X]) = X ^ 4 - (X + 1) := by ring
  rw [heq]
  refine Monic.sub_of_left (monic_X_pow 4) ?_
  refine lt_of_le_of_lt (degree_add_le _ _) ?_
  rw [max_lt_iff, degree_X_pow, degree_X, degree_one]; exact ⟨by norm_num, by norm_num⟩

private lemma p4_eq_map : p4 = p4Z.map (Int.castRingHom ℚ) := by
  simp [p4, p4Z]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma p4_irreducible : Irreducible p4 := by
  rw [p4_eq_map]
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast p4Z_monic.isPrimitive).mp
    ?_
  let q : (ZMod 2)[X] := p4Z.map (Int.castRingHom (ZMod 2))
  have hq_def : q = X ^ 4 - X - 1 := by simp [q, p4Z]
  have hq_monic : q.Monic := p4Z_monic.map (Int.castRingHom (ZMod 2))
  have hq_deg : q.natDegree = 4 := by
    rw [hq_def]
    have heq : (X ^ 4 - X - 1 : (ZMod 2)[X]) = X ^ 4 - (X + 1) := by ring
    rw [heq, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 4
    · refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      simp
  have hq_noroot : ∀ a : ZMod 2, q.eval a ≠ 0 := by
    intro a
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      simp [hq_def]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2z : (2 : ZMod 2) = 0 := rfl
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> [simp; exact h2z]
  have hq_nz : ∀ {f g : (ZMod 2)[X]}, f ≠ 0 → g ≠ 0 → f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    fun hf hg => by
      have hf1 := (zmod2_eq_zero_or_one _).resolve_left (leadingCoeff_ne_zero.mpr hf)
      have hg1 := (zmod2_eq_zero_or_one _).resolve_left (leadingCoeff_ne_zero.mpr hg)
      rw [hf1, hg1]; exact one_ne_zero
  have hq_deg0 : ∀ {r : (ZMod 2)[X]}, IsUnit r → r.natDegree = 0 := fun ⟨u, hu⟩ => by
    have hmul : (u : (ZMod 2)[X]) * (↑u⁻¹ : (ZMod 2)[X]) = 1 := Units.mul_inv u
    have hu1 : (u : (ZMod 2)[X]) ≠ 0 := fun h => by simp [h] at hmul
    have hu2 : (↑u⁻¹ : (ZMod 2)[X]) ≠ 0 := fun h => by simp [h] at hmul
    have hd := congrArg natDegree hmul
    rw [natDegree_mul' (hq_nz hu1 hu2), natDegree_one] at hd
    rw [← hu]; omega
  have hq_irr : Irreducible q := by
    refine ⟨fun hu => by have := hq_deg0 hu; omega, ?_⟩
    intro f g hfg
    by_contra hnu
    push Not at hnu
    rcases hnu with ⟨hfu, hgu⟩
    have hf0 : f ≠ 0 := fun h => by subst h; simp at hfg; exact hq_monic.ne_zero hfg
    have hg0 : g ≠ 0 := fun h => by subst h; simp at hfg; exact hq_monic.ne_zero hfg
    have hsum : f.natDegree + g.natDegree = 4 := by
      rw [← natDegree_mul' (hq_nz hf0 hg0), ← hfg, hq_deg]
    have hfd_ne0 : f.natDegree ≠ 0 := fun hd => by
      have hc1 := (zmod2_eq_zero_or_one (f.coeff 0)).resolve_left fun hc =>
        hf0 ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, C_0]))
      exact hfu ((eq_C_of_natDegree_eq_zero hd).symm ▸ hc1 ▸ by simp)
    have hgd_ne0 : g.natDegree ≠ 0 := fun hd => by
      have hc1 := (zmod2_eq_zero_or_one (g.coeff 0)).resolve_left fun hc =>
        hg0 ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, C_0]))
      exact hgu ((eq_C_of_natDegree_eq_zero hd).symm ▸ hc1 ▸ by simp)
    have hfd_ne1 : f.natDegree ≠ 1 := fun hd => by
      have hlc : f.leadingCoeff = f.coeff 1 := by rw [leadingCoeff, hd]
      have h1 := (zmod2_eq_zero_or_one (f.coeff 1)).resolve_left
        (hlc ▸ leadingCoeff_ne_zero.mpr hf0)
      refine hq_noroot (f.coeff 0) ?_
      rw [hfg, eval_mul, eq_X_add_C_of_natDegree_le_one hd.le, h1]; simp [hadd_self]
    have hgd_ne1 : g.natDegree ≠ 1 := fun hd => by
      have hlc : g.leadingCoeff = g.coeff 1 := by rw [leadingCoeff, hd]
      have h1 := (zmod2_eq_zero_or_one (g.coeff 1)).resolve_left
        (hlc ▸ leadingCoeff_ne_zero.mpr hg0)
      refine hq_noroot (g.coeff 0) ?_
      rw [hfg, eval_mul, eq_X_add_C_of_natDegree_le_one hd.le, h1]; simp [hadd_self]
    have hfd2 : f.natDegree = 2 := by omega
    have hgd2 : g.natDegree = 2 := by omega
    have hf2 : f.coeff 2 = 1 := (zmod2_eq_zero_or_one _).resolve_left
      ((show f.leadingCoeff = f.coeff 2 by rw [leadingCoeff, hfd2]) ▸ leadingCoeff_ne_zero.mpr hf0)
    have hg2 : g.coeff 2 = 1 := (zmod2_eq_zero_or_one _).resolve_left
      ((show g.leadingCoeff = g.coeff 2 by rw [leadingCoeff, hgd2]) ▸ leadingCoeff_ne_zero.mpr hg0)
    have hdeg2_eq : ∀ r : (ZMod 2)[X], r.natDegree = 2 →
        r = C (r.coeff 2) * X ^ 2 + C (r.coeff 1) * X + C (r.coeff 0) := by
      intro r hr; ext m
      rcases m with _ | _ | _ | m
      · simp
      · simp [coeff_X_pow]
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have hf0c : f.coeff 0 = 1 := by
      refine (zmod2_eq_zero_or_one _).resolve_left fun h => hq_noroot 0 ?_
      rw [hfg, eval_mul, ← coeff_zero_eq_eval_zero, h, zero_mul]
    have hg0c : g.coeff 0 = 1 := by
      refine (zmod2_eq_zero_or_one _).resolve_left fun h => hq_noroot 0 ?_
      rw [hfg, eval_mul, ← coeff_zero_eq_eval_zero (p := g), h, mul_zero]
    have hf1c : f.coeff 1 = 1 := by
      refine (zmod2_eq_zero_or_one _).resolve_left fun h => hq_noroot 1 ?_
      have hfe : f = X ^ 2 + 1 := by simpa [hf2, h, hf0c] using hdeg2_eq f hfd2
      rw [hfg, eval_mul, hfe]; simp [hadd_self]
    have hg1c : g.coeff 1 = 1 := by
      refine (zmod2_eq_zero_or_one _).resolve_left fun h => hq_noroot 1 ?_
      have hge : g = X ^ 2 + 1 := by simpa [hg2, h, hg0c] using hdeg2_eq g hgd2
      rw [hfg, eval_mul, hge]; simp [hadd_self]
    have hfe : f = X ^ 2 + X + 1 := by simpa [hf2, hf1c, hf0c] using hdeg2_eq f hfd2
    have hge : g = X ^ 2 + X + 1 := by simpa [hg2, hg1c, hg0c] using hdeg2_eq g hgd2
    have hc1 : q.coeff 1 = (f * g).coeff 1 := congrArg (fun r => r.coeff 1) hfg
    rw [hfe, hge, hq_def] at hc1
    have hmul : ((X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)).coeff 1 = 0 := by
      have hex : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) =
          X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + 1 := by
        simp only [map_ofNat]; ring
      rw [hex, h2z]; simp [coeff_add, coeff_X_pow, coeff_one]
    have hql : (X ^ 4 - X - 1 : (ZMod 2)[X]).coeff 1 = -1 := by
      simp [coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    rw [hmul, hql] at hc1; exact one_ne_zero (neg_eq_zero.mp hc1 : (1 : ZMod 2) = 0)
  refine ⟨fun hu =>
    hq_irr.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))), ?_⟩
  intro f g hfg
  have hfm : IsUnit f.leadingCoeff := by
    have := congrArg leadingCoeff hfg
    rw [p4Z_monic.leadingCoeff, leadingCoeff_mul] at this
    exact IsUnit.of_mul_eq_one g.leadingCoeff this.symm
  have hgm : IsUnit g.leadingCoeff := by
    have := congrArg leadingCoeff hfg
    rw [p4Z_monic.leadingCoeff, leadingCoeff_mul] at this
    exact IsUnit.of_mul_eq_one_right f.leadingCoeff this.symm
  have hmap : q = f.map (Int.castRingHom (ZMod 2)) * g.map (Int.castRingHom (ZMod 2)) := by
    simp [q, hfg, Polynomial.map_mul]
  have hdf : (f.map (Int.castRingHom (ZMod 2))).natDegree = f.natDegree := by
    refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
    rcases Int.isUnit_iff.mp hfm with h | h <;> simp [h]
  have hdg : (g.map (Int.castRingHom (ZMod 2))).natDegree = g.natDegree := by
    refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
    rcases Int.isUnit_iff.mp hgm with h | h <;> simp [h]
  rcases hq_irr.isUnit_or_isUnit hmap with hu | hu
  · left
    have hd0 : f.natDegree = 0 := hdf ▸ hq_deg0 hu
    have hlc : f.coeff 0 = f.leadingCoeff := by rw [leadingCoeff, hd0]
    rw [eq_C_of_natDegree_eq_zero hd0, hlc]; exact isUnit_C.mpr hfm
  · right
    have hd0 : g.natDegree = 0 := hdg ▸ hq_deg0 hu
    have hlc : g.coeff 0 = g.leadingCoeff := by rw [leadingCoeff, hd0]
    rw [eq_C_of_natDegree_eq_zero hd0, hlc]; exact isUnit_C.mpr hgm

private def res3 : ℚ[X] := X ^ 3 + 4 * X - 1

private lemma res3_monic : res3.Monic := by
  unfold res3
  have heq : (X ^ 3 + 4 * X - 1 : ℚ[X]) = X ^ 3 + (4 * X - 1) := by ring
  rw [heq]
  refine Monic.add_of_left (monic_X_pow 3) ?_
  refine lt_of_le_of_lt (degree_sub_le _ _) ?_
  rw [max_lt_iff, degree_X_pow, degree_one]
  refine ⟨lt_of_le_of_lt (degree_mul_le _ _)
    (by rw [degree_X]; exact lt_of_le_of_lt (add_le_add_left degree_C_le _) (by norm_num)),
    by norm_num⟩

private lemma res3_natDegree : res3.natDegree = 3 := by
  unfold res3
  have heq : (X ^ 3 + 4 * X - 1 : ℚ[X]) = X ^ 3 + (4 * X - 1) := by ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 3
  · refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [max_lt_iff]; exact ⟨lt_of_le_of_lt natDegree_mul_le (by simp), by simp⟩

private lemma res3_irreducible : Irreducible res3 := by
  have hdeg := res3_natDegree
  have hnoroot : ∀ q : ℚ, res3.eval q ≠ 0 := by
    intro q hq
    let a : ℤ := q.num
    let b : ℤ := q.den
    have hb_pos : (0 : ℤ) < b := Int.natCast_pos.mpr q.pos
    have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    have hqeq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have hpoly : a ^ 3 + 4 * a * b ^ 2 - b ^ 3 = 0 := by
      have h1 : ((a : ℚ) / b) ^ 3 + 4 * ((a : ℚ) / b) - 1 = 0 := by
        simpa [res3, hqeq] using hq
      have h2 : ((a ^ 3 + 4 * a * b ^ 2 - b ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast
        have : (a : ℚ) ^ 3 + 4 * a * b ^ 2 - b ^ 3 =
            b ^ 3 * (((a : ℚ) / b) ^ 3 + 4 * ((a : ℚ) / b) - 1) := by field_simp
        rw [this, h1, mul_zero]
      exact_mod_cast h2
    have hbdvd : b ∣ a ^ 3 := ⟨b ^ 2 - 4 * a * b, by linarith⟩
    have hb1 : b = 1 := by
      have hu : IsUnit b :=
        isUnit_of_dvd_one (hcop.symm.pow_right.dvd_of_dvd_mul_left (by simpa using hbdvd))
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    rw [hb1] at hpoly
    have hadvd : a ∣ (1 : ℤ) := ⟨a ^ 2 + 4, by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hadvd) with ha1 | ha1 <;> (
      rw [ha1] at hpoly
      omega)
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro f g hfg
  by_contra hnu
  push Not at hnu
  rcases hnu with ⟨hfu, hgu⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ res3_monic.ne_zero)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ res3_monic.ne_zero)
  have hsum : f.natDegree + g.natDegree = 3 := by
    rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
  have hfd0 : f.natDegree ≠ 0 := fun hd => by
    rw [eq_C_of_natDegree_eq_zero hd] at hfu hf0
    exact hfu (isUnit_C.mpr (IsUnit.mk0 _ (fun hc => hf0 (by simp [hc]))))
  have hgd0 : g.natDegree ≠ 0 := fun hd => by
    rw [eq_C_of_natDegree_eq_zero hd] at hgu hg0
    exact hgu (isUnit_C.mpr (IsUnit.mk0 _ (fun hc => hg0 (by simp [hc]))))
  have h1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
  rcases h1 with hd | hd
  · have hlc : f.coeff 1 ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hf0
    refine hnoroot (-f.coeff 0 / f.coeff 1) ?_
    rw [hfg, eval_mul, eq_X_add_C_of_natDegree_le_one hd.le]
    simp [div_eq_mul_inv, mul_comm (f.coeff 1), hlc]
  · have hlc : g.coeff 1 ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hg0
    refine hnoroot (-g.coeff 0 / g.coeff 1) ?_
    rw [hfg, eval_mul, eq_X_add_C_of_natDegree_le_one hd.le]
    simp [div_eq_mul_inv, mul_comm (g.coeff 1), hlc]

private lemma exists_rho1 : ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r ^ 4 - r - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Icc 1 2) :=
    (((continuous_pow 4).sub continuous_id).sub continuous_const).continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((1 : ℝ) ^ 4 - 1 - 1) ((2 : ℝ) ^ 4 - 2 - 1) := by norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  refine ⟨r, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_, hfr⟩
  · rintro rfl; norm_num at hfr
  · rintro rfl; norm_num at hfr

private lemma exists_rho2 : ∃ r : ℝ, -1 < r ∧ r < 0 ∧ r ^ 4 - r - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Icc (-1) 0) :=
    (((continuous_pow 4).sub continuous_id).sub continuous_const).continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((0 : ℝ) ^ 4 - 0 - 1) ((-1 : ℝ) ^ 4 - (-1) - 1) := by norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hcont hmem
  refine ⟨r, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_, hfr⟩
  · rintro rfl; norm_num at hfr
  · rintro rfl; norm_num at hfr

private def rho1 : ℝ := Classical.choose exists_rho1
private def rho2 : ℝ := Classical.choose exists_rho2

private lemma rho1_gt_one : 1 < rho1 := (Classical.choose_spec exists_rho1).1
private lemma rho1_eq : rho1 ^ 4 - rho1 - 1 = 0 := (Classical.choose_spec exists_rho1).2.2
private lemma rho1_pos : 0 < rho1 := lt_trans zero_lt_one rho1_gt_one
private lemma rho1_ne_zero : rho1 ≠ 0 := rho1_pos.ne'

private lemma rho2_lt_zero : rho2 < 0 := (Classical.choose_spec exists_rho2).2.1
private lemma rho2_eq : rho2 ^ 4 - rho2 - 1 = 0 := (Classical.choose_spec exists_rho2).2.2
private lemma rho2_ne_zero : rho2 ≠ 0 := rho2_lt_zero.ne

private def quadDiscNeg : ℝ := 3 * rho1 ^ 2 + 2 * rho1 * rho2 + 3 * rho2 ^ 2

private lemma quadDiscNeg_pos : 0 < quadDiscNeg := by
  unfold quadDiscNeg
  have : 0 < rho1 ^ 2 := sq_pos_of_pos rho1_pos
  nlinarith [sq_nonneg (rho1 + rho2), sq_nonneg rho2]

private def zc : ℂ := ⟨-(rho1 + rho2) / 2, Real.sqrt quadDiscNeg / 2⟩

private lemma zc_im_pos : 0 < zc.im := div_pos (Real.sqrt_pos.mpr quadDiscNeg_pos) two_pos

private lemma zc_ne_zero : zc ≠ 0 := fun h => by
  have := zc_im_pos; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this

private lemma zc_eq : zc ^ 4 - zc - 1 = 0 := by
  have h1 := rho1_eq
  have h2 := rho2_eq
  have hdiff : rho1 ^ 3 + rho1 ^ 2 * rho2 + rho1 * rho2 ^ 2 + rho2 ^ 3 = 1 := by
    apply mul_left_cancel₀ (show rho1 - rho2 ≠ 0 by linarith [rho1_pos, rho2_lt_zero])
    linarith
  have hprod : rho1 * rho2 * (rho1 ^ 2 + rho1 * rho2 + rho2 ^ 2) = -1 := by
    linear_combination rho1 * hdiff - h1
  have hq : zc ^ 2 + ((rho1 + rho2 : ℝ) : ℂ) * zc +
      ((rho1 ^ 2 + rho1 * rho2 + rho2 ^ 2 : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · simp only [zc, pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re]
      have hsq : Real.sqrt quadDiscNeg * Real.sqrt quadDiscNeg =
          3 * rho1 ^ 2 + 2 * rho1 * rho2 + 3 * rho2 ^ 2 :=
        Real.mul_self_sqrt quadDiscNeg_pos.le
      linear_combination -(1 / 4 : ℝ) * hsq
    · simp [zc, pow_two]; ring
  have hfac : zc ^ 4 - zc - 1 = (zc - rho1) * (zc - rho2) *
        (zc ^ 2 + ((rho1 + rho2 : ℝ) : ℂ) * zc + ((rho1 ^ 2 + rho1 * rho2 + rho2 ^ 2 : ℝ) : ℂ)) +
      ((rho1 ^ 3 + rho1 ^ 2 * rho2 + rho1 * rho2 ^ 2 + rho2 ^ 3 - 1 : ℝ) : ℂ) * zc -
      ((rho1 * rho2 * (rho1 ^ 2 + rho1 * rho2 + rho2 ^ 2) + 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hfac, hq, hdiff, hprod]; simp

private lemma conj_zc_eq : (conj zc) ^ 4 - conj zc - 1 = 0 := by
  simpa using congrArg (starRingEnd ℂ) zc_eq

private def qRt : Fin 4 → ℂ
  | 0 => (rho1 : ℂ)
  | 1 => (rho2 : ℂ)
  | 2 => zc
  | 3 => conj zc

private lemma qRoot_eq (i : Fin 4) : (qRt i) ^ 4 - qRt i - 1 = 0 := by
  fin_cases i
  · change (rho1 : ℂ) ^ 4 - (rho1 : ℂ) - 1 = 0; exact_mod_cast rho1_eq
  · change (rho2 : ℂ) ^ 4 - (rho2 : ℂ) - 1 = 0; exact_mod_cast rho2_eq
  · exact zc_eq
  · exact conj_zc_eq

private lemma qRoot_pow4 (i : Fin 4) : (qRt i) ^ 4 = qRt i + 1 := by
  linear_combination qRoot_eq i

private lemma qRoot_aeval (i : Fin 4) : Polynomial.aeval (qRt i) p4 = 0 := by
  simpa [p4] using qRoot_eq i

private lemma qRoot_injective : Function.Injective qRt := by
  intro i j hij
  have h1 := rho1_pos
  have h2 := rho2_lt_zero
  have hz := zc_im_pos
  fin_cases i <;> fin_cases j <;> simp only [qRt] at hij
  all_goals first
    | rfl
    | (exfalso; have hr := congrArg Complex.re hij; simp at hr; linarith)
    | (exfalso; have hi := congrArg Complex.im hij; simp at hi; linarith)

private lemma p4_map_C_eq_prod :
    p4.map (algebraMap ℚ ℂ) = ∏ i : Fin 4, (X - C (qRt i)) := by
  let g : ℂ[X] := ∏ i : Fin 4, (X - C (qRt i))
  have hpm : (p4.map (algebraMap ℚ ℂ)).Monic := p4_monic.map _
  have hgm : g.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hpd : (p4.map (algebraMap ℚ ℂ)).natDegree = 4 := by
    rw [p4_monic.natDegree_map, p4_natDegree]
  have hgd : g.natDegree = 4 := by
    have := natDegree_prod_of_monic (Finset.univ : Finset (Fin 4))
      (fun i => X - C (qRt i)) (fun i _ => monic_X_sub_C _)
    dsimp only [g]; rw [this]; simp
  have hdvd : g ∣ p4.map (algebraMap ℚ ℂ) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun i _ => ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C qRoot_injective hij
    · rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact qRoot_aeval i
  rcases hdvd with ⟨r, hr⟩
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hpm.ne_zero)
  have hrd : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [hpd, natDegree_mul hgm.ne_zero hr0, hgd] at this; omega
  have hrlc : r.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hr
    rw [hpm.leadingCoeff, leadingCoeff_mul, hgm.leadingCoeff, one_mul] at this; exact this.symm
  have hr1 : r = 1 := by
    rw [eq_C_of_natDegree_eq_zero hrd]
    have : r.coeff 0 = r.leadingCoeff := by rw [leadingCoeff, hrd]
    rw [this, hrlc, C_1]
  rw [hr, hr1, mul_one]

private lemma qRoot_vieta : qRt 0 + qRt 1 + qRt 2 + qRt 3 = 0 ∧
    qRt 0 * qRt 1 + qRt 0 * qRt 2 + qRt 0 * qRt 3 +
      qRt 1 * qRt 2 + qRt 1 * qRt 3 + qRt 2 * qRt 3 = 0 ∧
    qRt 0 * qRt 1 * qRt 2 + qRt 0 * qRt 1 * qRt 3 +
      qRt 0 * qRt 2 * qRt 3 + qRt 1 * qRt 2 * qRt 3 = 1 ∧
    qRt 0 * qRt 1 * qRt 2 * qRt 3 = -1 := by
  have heq := p4_map_C_eq_prod
  rw [Fin.prod_univ_four] at heq
  have hexp : (X - C (qRt 0)) * (X - C (qRt 1)) * (X - C (qRt 2)) * (X - C (qRt 3)) =
      X ^ 4 - C (qRt 0 + qRt 1 + qRt 2 + qRt 3) * X ^ 3 +
      C (qRt 0 * qRt 1 + qRt 0 * qRt 2 + qRt 0 * qRt 3 +
          qRt 1 * qRt 2 + qRt 1 * qRt 3 + qRt 2 * qRt 3) * X ^ 2 -
      C (qRt 0 * qRt 1 * qRt 2 + qRt 0 * qRt 1 * qRt 3 +
          qRt 0 * qRt 2 * qRt 3 + qRt 1 * qRt 2 * qRt 3) * X +
      C (qRt 0 * qRt 1 * qRt 2 * qRt 3) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at heq
  have hc3 := congrArg (fun r => r.coeff 3) heq
  have hc2 := congrArg (fun r => r.coeff 2) heq
  have hc1 := congrArg (fun r => r.coeff 1) heq
  have hc0 := congrArg (fun r => r.coeff 0) heq
  simp only [p4, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one, coeff_C,
    OfNat.ofNat_ne_zero, ↓reduceIte, mul_one, mul_zero,
    show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 2 by omega,
    show (2 : ℕ) ≠ 4 by omega, show (2 : ℕ) ≠ 3 by omega,
    show (1 : ℕ) ≠ 4 by omega, show (1 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 2 by omega,
    show (1 : ℕ) ≠ 0 by omega,
    show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 2 by omega,
    add_zero, sub_zero, zero_add, zero_sub] at hc3 hc2 hc1 hc0
  exact ⟨neg_eq_zero.mp hc3.symm, hc2.symm, neg_inj.mp hc1.symm, hc0.symm⟩

private lemma rho1_rho2_normSq_zc : rho1 * rho2 * Complex.normSq zc = -1 := by
  have h4 := qRoot_vieta.2.2.2
  simp only [qRt] at h4
  have : ((rho1 * rho2 * Complex.normSq zc : ℝ) : ℂ) = -1 := by
    calc ((rho1 * rho2 * Complex.normSq zc : ℝ) : ℂ)
        = (rho1 : ℂ) * (rho2 : ℂ) * (zc * conj zc) := by
            rw [Complex.mul_conj]; push_cast; ring
      _ = (rho1 : ℂ) * (rho2 : ℂ) * zc * conj zc := by ring
      _ = -1 := h4
  exact_mod_cast this

private def SpL : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range qRt)

private def qRootL (i : Fin 4) : SpL :=
  ⟨qRt i, IntermediateField.subset_adjoin ℚ (Set.range qRt) ⟨i, rfl⟩⟩

private lemma isSplittingField_splitL : Polynomial.IsSplittingField ℚ SpL p4 := by
  refine ⟨?_, ?_⟩
  · have hmap : p4.map (algebraMap ℚ SpL) = ∏ i : Fin 4, (X - C (qRootL i)) := by
      apply Polynomial.map_injective (algebraMap SpL ℂ) (algebraMap SpL ℂ).injective
      rw [Polynomial.map_map]
      have hcomp : (algebraMap SpL ℂ).comp (algebraMap ℚ SpL) = algebraMap ℚ ℂ := rfl
      rw [hcomp, p4_map_C_eq_prod, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [qRootL]
    rw [hmap]; exact Splits.prod fun i _ => Splits.X_sub_C _
  · have hmem : ∀ i : Fin 4, qRootL i ∈ p4.rootSet SpL := fun i => by
      rw [mem_rootSet_of_ne p4_monic.ne_zero]
      exact (algebraMap SpL ℂ).injective (by simpa [p4, qRootL] using qRoot_eq i)
    let K0 : IntermediateField ℚ SpL := IntermediateField.adjoin ℚ (p4.rootSet SpL)
    have hK0_top : K0 = ⊤ := by
      rw [eq_top_iff]; intro y _
      let K1 : IntermediateField ℚ ℂ := K0.map SpL.val
      have hsub : Set.range qRt ⊆ (K1 : Set ℂ) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨qRootL i, IntermediateField.subset_adjoin ℚ _ (hmem i), rfl⟩
      rcases (IntermediateField.adjoin_le_iff.mpr hsub) y.2 with ⟨w, hw, hwy⟩
      exact (show w = y from Subtype.ext hwy) ▸ hw
    have halg : Algebra.adjoin ℚ (p4.rootSet SpL) = K0.toSubalgebra :=
      (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun a ha =>
        isAlgebraic_of_mem_rootSet ha).symm
    rw [halg, hK0_top]; rfl

private lemma splitL_finiteDimensional : FiniteDimensional ℚ SpL :=
  have := isSplittingField_splitL
  Polynomial.IsSplittingField.finiteDimensional SpL p4

private lemma splitL_isGalois : IsGalois ℚ SpL :=
  have := isSplittingField_splitL
  IsGalois.of_separable_splitting_field p4_irreducible.separable

private lemma exists_gal_of_perm (σ : Equiv.Perm (Fin 4)) :
    ∃ τ : SpL ≃ₐ[ℚ] SpL, ∀ i : Fin 4, (τ (qRootL i) : ℂ) = qRt (σ i) := by
  have : FiniteDimensional ℚ SpL := splitL_finiteDimensional
  have : IsGalois ℚ SpL := splitL_isGalois
  have hact : ∀ (τ : SpL ≃ₐ[ℚ] SpL) (i : Fin 4),
      ∃ j : Fin 4, τ (qRootL i) = qRootL j := by
    intro τ i
    have h0 : qRootL i ^ 4 - qRootL i - 1 = 0 := Subtype.ext (by simpa [qRootL] using qRoot_eq i)
    have hae : (τ (qRootL i) : ℂ) ^ 4 - (τ (qRootL i) : ℂ) - 1 = 0 := by
      simpa using congrArg (fun x : SpL => (τ x : ℂ)) h0
    have haeC : Polynomial.aeval (τ (qRootL i) : ℂ) p4 = 0 := by simpa [p4] using hae
    rw [aeval_def, ← eval_map, p4_map_C_eq_prod, eval_prod, Finset.prod_eq_zero_iff] at haeC
    obtain ⟨j, _, hj⟩ := haeC
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj; exact ⟨j, Subtype.ext hj⟩
  let toFun : (SpL ≃ₐ[ℚ] SpL) → (Fin 4 → Fin 4) := fun τ i => Classical.choose (hact τ i)
  have htoFun : ∀ τ i, τ (qRootL i) = qRootL (toFun τ i) :=
    fun τ i => Classical.choose_spec (hact τ i)
  have hqL_inj : Function.Injective qRootL := fun _ _ h =>
    qRoot_injective (congrArg Subtype.val h)
  let toPerm : (SpL ≃ₐ[ℚ] SpL) →* Equiv.Perm (Fin 4) :=
    { toFun := fun τ =>
        { toFun := toFun τ, invFun := toFun τ.symm
          left_inv := fun i => hqL_inj (by rw [← htoFun, ← htoFun, AlgEquiv.symm_apply_apply])
          right_inv := fun i => hqL_inj (by rw [← htoFun, ← htoFun, AlgEquiv.apply_symm_apply]) }
      map_one' := by
        ext i; refine congrArg Fin.val (hqL_inj ?_)
        change qRootL (toFun 1 i) = qRootL i
        rw [← htoFun]; rfl
      map_mul' := fun τ₁ τ₂ => by
        ext i; refine congrArg Fin.val (hqL_inj ?_)
        change qRootL (toFun (τ₁ * τ₂) i) = qRootL (toFun τ₁ (toFun τ₂ i))
        rw [← htoFun, AlgEquiv.mul_apply, htoFun, htoFun] }
  have htoPerm_inj : Function.Injective toPerm := by
    intro τ₁ τ₂ heq
    have hagree : ∀ i : Fin 4, τ₁ (qRootL i) = τ₂ (qRootL i) := fun i => by
      rw [htoFun, htoFun]; exact congrArg qRootL (DFunLike.congr_fun heq i)
    ext x
    let E : IntermediateField ℚ SpL :=
      { carrier := {y : SpL | τ₁ y = τ₂ y}
        mul_mem' := fun {a b} ha hb => by change τ₁ _ = τ₂ _ at ha hb ⊢; simp [ha, hb]
        one_mem' := by change τ₁ 1 = τ₂ 1; simp
        add_mem' := fun {a b} ha hb => by change τ₁ _ = τ₂ _ at ha hb ⊢; simp [ha, hb]
        zero_mem' := by change τ₁ 0 = τ₂ 0; simp
        inv_mem' := fun {a} ha => by change τ₁ _ = τ₂ _ at ha ⊢; simp [ha]
        algebraMap_mem' := fun q => by change τ₁ _ = τ₂ _; simp }
    have hE : E = ⊤ := by
      rw [eq_top_iff]; intro y _
      let E1 : IntermediateField ℚ ℂ := E.map SpL.val
      have hsub : Set.range qRt ⊆ (E1 : Set ℂ) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨qRootL i, hagree i, rfl⟩
      rcases (IntermediateField.adjoin_le_iff.mpr hsub) y.2 with ⟨w, hw, hwy⟩
      exact (show w = y from Subtype.ext hwy) ▸ hw
    have hxE : x ∈ E := by rw [hE]; trivial
    exact congrArg Subtype.val hxE
  have h4_dvd : 4 ∣ Module.finrank ℚ SpL := by
    let F4 : IntermediateField ℚ SpL := IntermediateField.adjoin ℚ ({qRootL 0} : Set SpL)
    have hmin : minpoly ℚ (qRootL 0) = p4 := (minpoly.eq_of_irreducible_of_monic p4_irreducible
        (Subtype.ext (by simpa [p4, qRootL] using qRoot_eq 0)) p4_monic).symm
    have hfr : Module.finrank ℚ F4 = 4 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (qRootL 0)),
        hmin, p4_natDegree]
    exact ⟨Module.finrank F4 SpL, by rw [← hfr, (Module.finrank_mul_finrank ℚ F4 SpL).symm]⟩
  have h3_dvd : 3 ∣ Module.finrank ℚ SpL := by
    let α : SpL := qRootL 0 * qRootL 1 + qRootL 2 * qRootL 3
    have hα_root : Polynomial.aeval α res3 = 0 := by
      apply Subtype.ext
      obtain ⟨hv1, hv2, hv3, hv4⟩ := qRoot_vieta
      have hid : (qRt 0 * qRt 1 + qRt 2 * qRt 3) ^ 3 -
          (qRt 0 * qRt 1 + qRt 0 * qRt 2 + qRt 0 * qRt 3 +
            qRt 1 * qRt 2 + qRt 1 * qRt 3 + qRt 2 * qRt 3) *
            (qRt 0 * qRt 1 + qRt 2 * qRt 3) ^ 2 +
          ((qRt 0 + qRt 1 + qRt 2 + qRt 3) * (qRt 0 * qRt 1 * qRt 2 + qRt 0 * qRt 1 * qRt 3 +
              qRt 0 * qRt 2 * qRt 3 + qRt 1 * qRt 2 * qRt 3) -
            4 * (qRt 0 * qRt 1 * qRt 2 * qRt 3)) *
            (qRt 0 * qRt 1 + qRt 2 * qRt 3) +
          (4 * (qRt 0 * qRt 1 + qRt 0 * qRt 2 + qRt 0 * qRt 3 +
              qRt 1 * qRt 2 + qRt 1 * qRt 3 + qRt 2 * qRt 3) *
            (qRt 0 * qRt 1 * qRt 2 * qRt 3) -
            (qRt 0 * qRt 1 * qRt 2 + qRt 0 * qRt 1 * qRt 3 +
              qRt 0 * qRt 2 * qRt 3 + qRt 1 * qRt 2 * qRt 3) ^ 2 -
            (qRt 0 + qRt 1 + qRt 2 + qRt 3) ^ 2 *
              (qRt 0 * qRt 1 * qRt 2 * qRt 3)) = 0 := by ring
      rw [hv1, hv2, hv3, hv4] at hid
      have hcalc : (qRt 0 * qRt 1 + qRt 2 * qRt 3) ^ 3 +
          4 * (qRt 0 * qRt 1 + qRt 2 * qRt 3) - 1 = 0 := by
        linear_combination hid
      simp only [res3, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, aeval_X]
      exact hcalc
    let F3 : IntermediateField ℚ SpL := IntermediateField.adjoin ℚ ({α} : Set SpL)
    have hmin : minpoly ℚ α = res3 :=
      (minpoly.eq_of_irreducible_of_monic res3_irreducible hα_root res3_monic).symm
    have hfr : Module.finrank ℚ F3 = 3 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin, res3_natDegree]
    exact ⟨Module.finrank F3 SpL, by rw [← hfr, (Module.finrank_mul_finrank ℚ F3 SpL).symm]⟩
  have hconj_mem : ∀ x ∈ SpL, conj x ∈ SpL := by
    let conjAlg : ℂ →ₐ[ℚ] ℂ :=
      { toRingHom := starRingEnd ℂ
        commutes' := fun q => by simp }
    let Kpre : IntermediateField ℚ ℂ := SpL.comap conjAlg
    have hsub : Set.range qRt ⊆ (Kpre : Set ℂ) := by
      rintro _ ⟨i, rfl⟩
      change conj (qRt i) ∈ SpL
      fin_cases i
      · change conj (rho1 : ℂ) ∈ SpL; rw [Complex.conj_ofReal]; exact (qRootL 0).2
      · change conj (rho2 : ℂ) ∈ SpL; rw [Complex.conj_ofReal]; exact (qRootL 1).2
      · exact (qRootL 3).2
      · change conj (conj zc) ∈ SpL; rw [Complex.conj_conj]; exact (qRootL 2).2
    exact fun x hx => (IntermediateField.adjoin_le_iff.mpr hsub) hx
  let τconj : SpL ≃ₐ[ℚ] SpL :=
    { toFun := fun x => ⟨conj x.1, hconj_mem x.1 x.2⟩
      invFun := fun x => ⟨conj x.1, hconj_mem x.1 x.2⟩
      left_inv := fun x => Subtype.ext (Complex.conj_conj x.1)
      right_inv := fun x => Subtype.ext (Complex.conj_conj x.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun _ => Subtype.ext (by simp) }
  have htoPerm_conj : toPerm τconj = Equiv.swap 2 3 := by
    ext i; refine congrArg Fin.val (hqL_inj ?_)
    change qRootL (toFun τconj i) = qRootL (Equiv.swap 2 3 i)
    rw [← htoFun]; apply Subtype.ext
    fin_cases i <;>
      simp [τconj, qRootL, qRt, Complex.conj_ofReal, Equiv.swap_apply_def]
  have hcard_gal : Fintype.card (SpL ≃ₐ[ℚ] SpL) = Module.finrank ℚ SpL := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  have hcard_range : Nat.card toPerm.range = Module.finrank ℚ SpL := by
    rw [← hcard_gal, ← Nat.card_eq_fintype_card]; exact Nat.card_range_of_injective htoPerm_inj
  have hdvd24 : Module.finrank ℚ SpL ∣ 24 := by
    rw [← hcard_range, ← hcard_perm, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card toPerm.range
  have h12_dvd : 12 ∣ Module.finrank ℚ SpL :=
    (show Nat.Coprime 4 3 by norm_num).mul_dvd_of_dvd_of_dvd h4_dvd h3_dvd
  have hcard24 : Module.finrank ℚ SpL = 24 := by
    rcases h12_dvd with ⟨c, hc⟩
    have hc_pos : 0 < c := by have := Module.finrank_pos (R := ℚ) (M := SpL); omega
    have hc_le : c ≤ 2 := by have := Nat.le_of_dvd (by norm_num) hdvd24; omega
    interval_cases c
    · exfalso
      let H : Subgroup (Equiv.Perm (Fin 4)) := toPerm.range
      have hH_idx : H.index = 2 := by
        have hmul := H.card_mul_index
        rw [hcard_range, hc, Nat.card_eq_fintype_card, hcard_perm] at hmul; omega
      have hnorm : H.Normal := ⟨fun h hh g => by
        by_cases hg : g ∈ H
        · exact H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)
        · by_contra hnc
          have hq : Nat.card (Equiv.Perm (Fin 4) ⧸ H) = 2 := hH_idx
          let q1 : Equiv.Perm (Fin 4) ⧸ H := QuotientGroup.mk 1
          let qg : Equiv.Perm (Fin 4) ⧸ H := QuotientGroup.mk g
          let qc : Equiv.Perm (Fin 4) ⧸ H := QuotientGroup.mk (g * h * g⁻¹)
          have hne1 : qg ≠ q1 := fun e => hg (by simpa using QuotientGroup.eq.mp e.symm)
          have hne2 : qc ≠ q1 := fun e => hnc (by simpa using QuotientGroup.eq.mp e.symm)
          have heq_q : qg = qc := by
            by_contra hne3
            have h3 : (3 : ℕ) ≤ Nat.card (Equiv.Perm (Fin 4) ⧸ H) := by
              rw [Nat.card_eq_fintype_card]; exact le_trans (by
                rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
                  Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton])
                (Finset.card_le_univ ({q1, qg, qc} : Finset (Equiv.Perm (Fin 4) ⧸ H)))
            omega
          have hmem : g⁻¹ * (g * h * g⁻¹) ∈ H := QuotientGroup.eq.mp heq_q
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul] at hmem
          have hginv : g⁻¹ ∈ H := by simpa [← mul_assoc] using H.mul_mem (H.inv_mem hh) hmem
          exact hg (by simpa using H.inv_mem hginv)⟩
      have hswap23 : Equiv.swap (2 : Fin 4) 3 ∈ H := ⟨τconj, htoPerm_conj⟩
      have hall_swap : ∀ a b : Fin 4, a ≠ b → Equiv.swap a b ∈ H := by
        intro a b hab
        let π₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 a
        let π₂ : Equiv.Perm (Fin 4) := Equiv.swap (π₁ 3) b
        let π : Equiv.Perm (Fin 4) := π₂ * π₁
        have hπ2 : π 2 = a := by
          simp only [π, π₂, π₁, Equiv.Perm.mul_apply]
          have h1 : Equiv.swap 2 a 2 = a := Equiv.swap_apply_left 2 a
          have h2 : a ≠ Equiv.swap 2 a 3 := by
            rw [← h1]; exact (Equiv.swap 2 a).injective.ne (fun h => by
              have := congrArg Fin.val h
              norm_num at this)
          rw [h1, Equiv.swap_apply_of_ne_of_ne h2 hab]
        have hπ3 : π 3 = b := by
          simp only [π, π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hce : π * Equiv.swap 2 3 * π⁻¹ = Equiv.swap a b := by
          ext x
          have h1 : π⁻¹ x = 2 ↔ x = a := by
            rw [← hπ2]; exact ⟨fun h => by simpa using congrArg π h,
              fun h => by simpa using congrArg π.symm h⟩
          have h2 : π⁻¹ x = 3 ↔ x = b := by
            rw [← hπ3]; exact ⟨fun h => by simpa using congrArg π h,
              fun h => by simpa using congrArg π.symm h⟩
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1, h2]
          by_cases hxa : x = a
          · subst hxa; simp [hπ3]
          · by_cases hxb : x = b
            · subst hxb; simp [hab.symm, hπ2]
            · simp only [hxa, hxb, ↓reduceIte]
              exact congrArg Fin.val (Equiv.apply_symm_apply π x)
        rw [← hce]; exact hnorm.conj_mem _ hswap23 π
      have hH_top : H = ⊤ := by
        rw [eq_top_iff]; intro g _
        refine Equiv.Perm.swap_induction_on g H.one_mem fun f x y hxy hf => ?_
        exact H.mul_mem (hall_swap x y hxy) hf
      rw [hH_top, Subgroup.index_top] at hH_idx; omega
    · exact hc
  have hsurj : Function.Surjective toPerm :=
    ((Fintype.bijective_iff_injective_and_card toPerm).mpr
      ⟨htoPerm_inj, by rw [hcard_gal, hcard24, hcard_perm]⟩).2
  obtain ⟨τ, hτ⟩ := hsurj σ
  refine ⟨τ, fun i => ?_⟩
  have hfi : toFun τ i = σ i := DFunLike.congr_fun hτ i
  exact congrArg Subtype.val (hfi ▸ htoFun τ i)

private def lam1 : ℝ := rho1 ^ 15
private def mu1 : ℝ := rho1 ^ 30
private def lam2 : ℝ := rho2 ^ 15
private def mu2 : ℝ := rho2 ^ 30
private def lamz : ℂ := zc ^ 15
private def muz : ℂ := zc ^ 30
private def az : ℝ := ‖lamz‖

private lemma lam1_pos : 0 < lam1 := pow_pos rho1_pos 15
private lemma mu1_pos : 0 < mu1 := pow_pos rho1_pos 30
private lemma mu1_eq_sq : mu1 = lam1 ^ 2 := by unfold mu1 lam1; ring
private lemma lam2_ne_zero : lam2 ≠ 0 := pow_ne_zero 15 rho2_ne_zero
private lemma mu2_pos : 0 < mu2 := by
  have : mu2 = lam2 ^ 2 := by unfold mu2 lam2; ring
  rw [this]; exact sq_pos_of_ne_zero lam2_ne_zero
private lemma mu2_eq_sq : mu2 = lam2 ^ 2 := by unfold mu2 lam2; ring
private lemma lamz_ne_zero : lamz ≠ 0 := pow_ne_zero 15 zc_ne_zero
private lemma az_pos : 0 < az := norm_pos_iff.mpr lamz_ne_zero
private lemma az_sq : az ^ 2 = Complex.normSq lamz := (Complex.normSq_eq_norm_sq lamz).symm
private lemma muz_eq_sq : muz = lamz ^ 2 := by unfold muz lamz; ring

private lemma weights_prod_one : mu1 * mu2 * (az ^ 2) ^ 2 = 1 := by
  rw [az_sq]
  unfold mu1 mu2 lamz
  rw [map_pow]
  calc rho1 ^ 30 * rho2 ^ 30 * (Complex.normSq zc ^ 15) ^ 2
      = (rho1 * rho2 * Complex.normSq zc) ^ 30 := by ring
    _ = (-1) ^ 30 := by rw [rho1_rho2_normSq_zc]
    _ = 1 := by norm_num

private lemma countable_subfield_closure (S : Set ℂ) (hS : S.Countable) :
    Set.Countable ((Subfield.closure S) : Set ℂ) := by
  let step (A : Set ℂ) : Set ℂ := A ∪ Set.image Neg.neg A ∪ Set.image Inv.inv A ∪
    Set.image (fun p : ℂ × ℂ => p.1 + p.2) (A ×ˢ A) ∪
    Set.image (fun p : ℂ × ℂ => p.1 * p.2) (A ×ˢ A)
  let seq : ℕ → Set ℂ := fun n => Nat.rec (insert 0 (insert 1 S)) (fun _ => step) n
  have hseq_cnt : ∀ n, (seq n).Countable := fun n => by
    induction n with
    | zero => exact (hS.insert 1).insert 0
    | succ n ih =>
      exact ((((ih.union (ih.image _)).union (ih.image _)).union
        ((ih.prod ih).image _)).union ((ih.prod ih).image _))
  have hmono : ∀ n, seq n ⊆ seq (n + 1) := fun _ _ hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {a b}, a ≤ b → seq a ⊆ seq b := fun {a b} hab => by
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let K : Subfield ℂ :=
    { carrier := ⋃ n, seq n
      mul_mem' := fun {x y} hx hy => by
        rcases mem_iUnion.mp hx with ⟨a, ha⟩
        rcases mem_iUnion.mp hy with ⟨b, hb⟩
        exact mem_iUnion.mpr ⟨max a b + 1, Or.inr ⟨(x, y),
          ⟨hmono_le (le_max_left a b) ha, hmono_le (le_max_right a b) hb⟩, rfl⟩⟩
      one_mem' := mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      add_mem' := fun {x y} hx hy => by
        rcases mem_iUnion.mp hx with ⟨a, ha⟩
        rcases mem_iUnion.mp hy with ⟨b, hb⟩
        exact mem_iUnion.mpr ⟨max a b + 1, Or.inl (Or.inr ⟨(x, y),
          ⟨hmono_le (le_max_left a b) ha, hmono_le (le_max_right a b) hb⟩, rfl⟩)⟩
      zero_mem' := mem_iUnion.mpr ⟨0, Or.inl rfl⟩
      neg_mem' := fun {x} hx => by
        rcases mem_iUnion.mp hx with ⟨a, ha⟩
        exact mem_iUnion.mpr ⟨a + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, ha, rfl⟩)))⟩
      inv_mem' := fun {x} hx => by
        rcases mem_iUnion.mp hx with ⟨a, ha⟩
        exact mem_iUnion.mpr ⟨a + 1, Or.inl (Or.inl (Or.inr ⟨x, ha, rfl⟩))⟩ }
  exact (Set.countable_iUnion hseq_cnt).mono (show (Subfield.closure S : Set ℂ) ⊆ (K : Set ℂ) from
      Subfield.closure_le.mpr fun _ hw => mem_iUnion.mpr ⟨0, Or.inr (Or.inr hw)⟩)

private lemma countable_algebraic_over (F : Subfield ℂ) (hF : Set.Countable (F : Set ℂ)) :
    Set.Countable {w : ℂ | IsAlgebraic F w} := by
  have : Countable F := hF.to_subtype
  have hcntP : Set.Countable (Set.univ : Set F[X]) := by
    have huniv : (Set.univ : Set F[X]) =
        ⋃ d : ℕ, Set.range (fun f : Fin d → F => ∑ i : Fin d, C (f i) * X ^ i.1) := by
      ext p; simp only [Set.mem_univ, mem_iUnion, Set.mem_range, true_iff]
      refine ⟨p.natDegree + 1, fun i => p.coeff i.1, ?_⟩
      ext m; simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hm : m < p.natDegree + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun i _ hi => if_neg (fun e => hi (Fin.ext e.symm)))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      · rw [Finset.sum_eq_zero fun i _ => if_neg (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [huniv]; exact Set.countable_iUnion fun _ => Set.countable_range _
  have : Countable F[X] := Set.countable_univ_iff.mp hcntP
  have hsub : {w : ℂ | IsAlgebraic F w} ⊆
      ⋃ p : {p : F[X] // p ≠ 0}, {w : ℂ | Polynomial.aeval w p.1 = 0} :=
    fun _ ⟨p, hp0, hpw⟩ => mem_iUnion.mpr ⟨⟨p, hp0⟩, hpw⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  let q : ℂ[X] := p.1.map (algebraMap F ℂ)
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero p.2
  have hfin : {w : ℂ | q.eval w = 0}.Finite :=
    (Multiset.finite_toSet q.roots).subset fun _ hw => (mem_roots hq0).mpr hw
  exact (hfin.subset fun _ hw => by simpa [q, eval_map, aeval_def] using hw).countable

private lemma exists_pos_transcendental (F : Subfield ℂ) (hF : Set.Countable (F : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧ ¬ IsAlgebraic F (r : ℂ) := by
  by_contra hall
  push Not at hall
  have hcnt : (Set.Ioi (0 : ℝ)).Countable :=
    ((countable_algebraic_over F hF).preimage Complex.ofReal_injective).mono fun r hr => hall r hr
  have hle : Cardinal.mk (Set.Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_Ioi_real] at hle; exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private def FieldF1 : Subfield ℂ :=
  Subfield.closure (insert Complex.I (insert (az : ℂ) (SpL : Set ℂ)))

private lemma splitL_subset_F1 : (SpL : Set ℂ) ⊆ (FieldF1 : Set ℂ) := fun _ hx =>
  Subfield.subset_closure (Or.inr (Or.inr hx))

private lemma I_mem_F1 : Complex.I ∈ FieldF1 := Subfield.subset_closure (Or.inl rfl)

private lemma az_mem_F1 : (az : ℂ) ∈ FieldF1 := Subfield.subset_closure (Or.inr (Or.inl rfl))

private lemma qRoot_mem_F1 (i : Fin 4) : qRt i ∈ FieldF1 := splitL_subset_F1 (qRootL i).2

private lemma fieldF1_countable : Set.Countable (FieldF1 : Set ℂ) := by
  have : FiniteDimensional ℚ SpL := splitL_finiteDimensional
  let b := Module.finBasis ℚ SpL
  have hL : Set.Countable (SpL : Set ℂ) :=
    (Set.countable_range (fun f : Fin (Module.finrank ℚ SpL) → ℚ =>
      ((b.equivFun.symm f : SpL) : ℂ))).mono fun x hx => Set.mem_range.mpr ⟨b.equivFun ⟨x, hx⟩,
          congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨x, hx⟩)⟩
  exact countable_subfield_closure _ ((hL.insert (az : ℂ)).insert Complex.I)

private def r1 : ℝ := Classical.choose (exists_pos_transcendental FieldF1 fieldF1_countable)
private lemma r1_pos : 0 < r1 :=
  (Classical.choose_spec (exists_pos_transcendental FieldF1 fieldF1_countable)).1
private lemma r1_trans : ¬ IsAlgebraic FieldF1 (r1 : ℂ) :=
  (Classical.choose_spec (exists_pos_transcendental FieldF1 fieldF1_countable)).2

private def FieldF2 : Subfield ℂ := Subfield.closure (insert (r1 : ℂ) (FieldF1 : Set ℂ))

private lemma F1_subset_F2 : (FieldF1 : Set ℂ) ⊆ (FieldF2 : Set ℂ) := fun _ hx =>
  Subfield.subset_closure (Or.inr hx)

private lemma r1_mem_F2 : (r1 : ℂ) ∈ FieldF2 := Subfield.subset_closure (Or.inl rfl)

private lemma fieldF2_countable : Set.Countable (FieldF2 : Set ℂ) :=
  countable_subfield_closure _ (fieldF1_countable.insert (r1 : ℂ))

private def r2 : ℝ := Classical.choose (exists_pos_transcendental FieldF2 fieldF2_countable)
private lemma r2_pos : 0 < r2 :=
  (Classical.choose_spec (exists_pos_transcendental FieldF2 fieldF2_countable)).1
private lemma r2_trans : ¬ IsAlgebraic FieldF2 (r2 : ℂ) :=
  (Classical.choose_spec (exists_pos_transcendental FieldF2 fieldF2_countable)).2

private lemma trans_poly2_zero {F : Subfield ℂ} {r : ℂ} (htr : ¬ IsAlgebraic F r)
    {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (h : a * r ^ 2 + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    by_contra hne
    refine htr ⟨C ⟨a, ha⟩ * X ^ 2 + C ⟨b, hb⟩, ?_, ?_⟩
    · intro hp
      have := congrArg (fun q => (q.coeff 2 : ℂ)) hp
      simp at this; exact hne this
    · simp only [map_add, map_mul, aeval_C, aeval_X_pow]; exact h
  subst ha0; simp only [zero_mul, zero_add] at h; exact ⟨rfl, h⟩

private lemma trans_poly4_zero {F : Subfield ℂ} {r : ℂ} (htr : ¬ IsAlgebraic F r)
    {a b c : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (h : a * r ^ 4 + b * r ^ 2 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha0 : a = 0 := by
    by_contra hne
    refine htr ⟨C ⟨a, ha⟩ * X ^ 4 + C ⟨b, hb⟩ * X ^ 2 + C ⟨c, hc⟩, ?_, ?_⟩
    · intro hp
      have := congrArg (fun q => (q.coeff 4 : ℂ)) hp
      simp at this; exact hne this
    · simp only [map_add, map_mul, aeval_C, aeval_X_pow]; exact h
  subst ha0; simp only [zero_mul, zero_add] at h
  exact ⟨rfl, trans_poly2_zero htr hb hc h⟩

private lemma x_pow15_eq {R : Type} [CommRing R] {x : R} (hx : x ^ 4 = x + 1) :
    x ^ 15 = 3 + 6 * x + 4 * x ^ 2 + 2 * x ^ 3 := by
  have h5 : x ^ 5 = x ^ 2 + x := by calc x ^ 5 = x * x ^ 4 := by ring
    _ = x * (x + 1) := by rw [hx]
    _ = x ^ 2 + x := by ring
  have h6 : x ^ 6 = x ^ 3 + x ^ 2 := by calc x ^ 6 = x * x ^ 5 := by ring
    _ = x * (x ^ 2 + x) := by rw [h5]
    _ = x ^ 3 + x ^ 2 := by ring
  have h8 : x ^ 8 = x ^ 2 + 2 * x + 1 := by calc x ^ 8 = (x ^ 4) ^ 2 := by ring
    _ = (x + 1) ^ 2 := by rw [hx]
    _ = x ^ 2 + 2 * x + 1 := by ring
  have h7 : x ^ 7 = x ^ 3 + x + 1 := by calc x ^ 7 = x * x ^ 6 := by ring
    _ = x ^ 4 + x ^ 3 := by rw [h6]; ring
    _ = x ^ 3 + x + 1 := by rw [hx]; ring
  calc x ^ 15 = x ^ 8 * x ^ 7 := by ring
    _ = (x ^ 2 + 2 * x + 1) * (x ^ 3 + x + 1) := by rw [h8, h7]
    _ = x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
    _ = 3 + 6 * x + 4 * x ^ 2 + 2 * x ^ 3 := by rw [h5, hx]; ring

private lemma x_pow30_eq {R : Type} [CommRing R] {x : R} (hx : x ^ 4 = x + 1) :
    x ^ 30 = 49 + 92 * x + 80 * x ^ 2 + 64 * x ^ 3 := by
  have h15 := x_pow15_eq hx
  have h5 : x ^ 5 = x ^ 2 + x := by calc x ^ 5 = x * x ^ 4 := by ring
    _ = x ^ 2 + x := by rw [hx]; ring
  have h6 : x ^ 6 = x ^ 3 + x ^ 2 := by calc x ^ 6 = x * x ^ 5 := by ring
    _ = x ^ 3 + x ^ 2 := by rw [h5]; ring
  calc x ^ 30 = (x ^ 15) ^ 2 := by ring
    _ = (3 + 6 * x + 4 * x ^ 2 + 2 * x ^ 3) ^ 2 := by rw [h15]
    _ = 4 * x ^ 6 + 16 * x ^ 5 + 40 * x ^ 4 + 60 * x ^ 3 + 60 * x ^ 2 + 36 * x + 9 := by ring
    _ = 49 + 92 * x + 80 * x ^ 2 + 64 * x ^ 3 := by rw [h6, h5, hx]; ring

private def oBas (w : ℂ) : Fin 4 → ℂ
  | 0 => 1
  | 1 => 4 * w
  | 2 => 4 * w ^ 2
  | 3 => 4 * w ^ 3

private def oBasR (r : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => 4 * r
  | 2 => 4 * r ^ 2
  | 3 => 4 * r ^ 3

private lemma oBasis_ofReal (r : ℝ) (j : Fin 4) : oBas (r : ℂ) j = (oBasR r j : ℂ) := by
  fin_cases j <;> simp [oBas, oBasR]

private lemma no_sqrt_mu_in_order (c : Fin 4 → ℤ) :
    (∑ j : Fin 4, (c j : ℝ) * oBasR rho1 j) ^ 2 ≠ mu1 := by
  intro hsq
  have h1 : ∑ j : Fin 4, (c j : ℝ) * oBasR rho1 j = lam1 ∨
      ∑ j : Fin 4, (c j : ℝ) * oBasR rho1 j = -lam1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rwa [mu1_eq_sq] at hsq)
  have hlin : ∀ a₀ a₁ a₂ a₃ : ℚ,
      (a₀ : ℝ) + a₁ * rho1 + a₂ * rho1 ^ 2 + a₃ * rho1 ^ 3 = 0 → a₁ = 0 := by
    intro a₀ a₁ a₂ a₃ h0
    let q : ℚ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
    have hq_deg : q.natDegree ≤ 3 := by
      dsimp only [q]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (natDegree_C_mul_le a₁ X) (by simp)
        · exact le_trans (natDegree_C_mul_le a₂ (X ^ 2)) (by simp)
      · exact le_trans (natDegree_C_mul_le a₃ (X ^ 3)) (by simp)
    have hmin : minpoly ℚ rho1 = p4 := by
      refine (minpoly.eq_of_irreducible_of_monic p4_irreducible ?_ p4_monic).symm
      simpa [p4] using rho1_eq
    have hdvd : p4 ∣ q := by
      rw [← hmin]; refine minpoly.dvd ℚ rho1 ?_
      simpa [q, aeval_def] using h0
    have hq0 : q = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [p4_natDegree] at hle; omega
    have := congrArg (fun r => r.coeff 1) hq0
    simpa [q] using this
  have h15 : lam1 = 3 + 6 * rho1 + 4 * rho1 ^ 2 + 2 * rho1 ^ 3 :=
    x_pow15_eq (by linarith [rho1_eq])
  rcases h1 with hp | hm
  · rw [Fin.sum_univ_four, h15] at hp
    simp only [oBasR] at hp
    have hq1 := hlin (c 0 - 3) (4 * c 1 - 6) (4 * c 2 - 4) (4 * c 3 - 2) (by push_cast; linarith)
    have hz1 : 4 * c 1 - 6 = 0 := by exact_mod_cast hq1
    omega
  · rw [Fin.sum_univ_four, h15] at hm
    simp only [oBasR] at hm
    have hq1 := hlin (c 0 + 3) (4 * c 1 + 6) (4 * c 2 + 4) (4 * c 3 + 2) (by push_cast; linarith)
    have hz1 : 4 * c 1 + 6 = 0 := by exact_mod_cast hq1
    omega

private def matMu : Matrix (Fin 4) (Fin 4) ℤ := !![49, 256, 320, 368; 23, 113, 144, 172;
     20,  92, 113, 144;
     16,  80,  92, 113]

private lemma matMu_det : matMu.det = 1 := by
  have hm : ∀ i j : Fin 4, matMu i j =
      if i.1 = 0 then (if j.1 = 0 then 49 else if j.1 = 1 then 256 else if j.1 =
        2 then 320 else 368)
      else if i.1 = 1 then (if j.1 = 0 then 23 else if j.1 = 1 then 113 else if j.1 =
        2 then 144 else 172)
      else if i.1 = 2 then (if j.1 = 0 then 20 else if j.1 = 1 then 92 else if j.1 =
        2 then 113 else 144)
      else (if j.1 = 0 then 16 else if j.1 = 1 then 80 else if j.1 = 2 then 92 else 113) := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, submatrix_apply, hm, Fin.succAbove, Fin.lt_def,
    Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num

private lemma matMu_mul_oBasis (i : Fin 4) (j : Fin 4) :
    ∑ l : Fin 4, (matMu l j : ℂ) * oBas (qRt i) l = (qRt i) ^ 30 * oBas (qRt i) j := by
  have hx : (qRt i) ^ 4 = qRt i + 1 := qRoot_pow4 i
  have h5 : (qRt i) ^ 5 = (qRt i) ^ 2 + qRt i := by
    calc (qRt i) ^ 5 = qRt i * (qRt i) ^ 4 := by ring
      _ = (qRt i) ^ 2 + qRt i := by rw [hx]; ring
  have h6 : (qRt i) ^ 6 = (qRt i) ^ 3 + (qRt i) ^ 2 := by
    calc (qRt i) ^ 6 = qRt i * (qRt i) ^ 5 := by ring
      _ = (qRt i) ^ 3 + (qRt i) ^ 2 := by rw [h5]; ring
  rw [x_pow30_eq hx, Fin.sum_univ_four]
  fin_cases j <;> (simp only [matMu, oBas, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]; push_cast)
  · ring
  · linear_combination -256 * hx
  · linear_combination -256 * h5 - 320 * hx
  · linear_combination -256 * h6 - 320 * h5 - 368 * hx

private def splitLo (j : Fin 8) : Bool := j.1 < 4

private def matA : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if h1 : i.1 < 4 then
    if i.1 + 4 = j.1 then 1 else 0
  else
    if h2 : j.1 < 4 then matMu ⟨i.1 - 4, by omega⟩ ⟨j.1, h2⟩ else 0

private def matC : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if h1 : i.1 < 4 then
    if i.1 + 4 = j.1 then 1 else 0
  else
    if h2 : j.1 < 4 then -matMu ⟨i.1 - 4, by omega⟩ ⟨j.1, h2⟩ else 0

private lemma isUnit_matMu : IsUnit matMu :=
  (Matrix.isUnit_iff_isUnit_det matMu).mpr (by rw [matMu_det]; exact isUnit_one)

private def matMuInv : Matrix (Fin 4) (Fin 4) ℤ := matMu.adjugate

private lemma matMu_mul_inv : matMu * matMuInv = 1 := by
  simp [matMuInv, Matrix.mul_adjugate, matMu_det]

private lemma matMuInv_mul : matMuInv * matMu = 1 := by
  simp [matMuInv, Matrix.adjugate_mul, matMu_det]

private def matAInv : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if h1 : i.1 < 4 then
    if h2 : j.1 < 4 then 0 else matMuInv ⟨i.1, h1⟩ ⟨j.1 - 4, by omega⟩
  else
    if j.1 + 4 = i.1 then 1 else 0

private def matCInv : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if h1 : i.1 < 4 then
    if h2 : j.1 < 4 then 0 else -matMuInv ⟨i.1, h1⟩ ⟨j.1 - 4, by omega⟩
  else
    if j.1 + 4 = i.1 then 1 else 0

private def fin44Equiv : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private lemma matA_eq_blocks :
    matA = Matrix.reindex fin44Equiv fin44Equiv (Matrix.fromBlocks 0 1 matMu 0) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨i', rfl⟩ := fin44Equiv.surjective i
  obtain ⟨j', rfl⟩ := fin44Equiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    (
      simp [matA, fin44Equiv, finSumFinEquiv, Matrix.one_apply, Fin.ext_iff]
      try (split_ifs <;> omega))

private lemma matAInv_eq_blocks :
    matAInv = Matrix.reindex fin44Equiv fin44Equiv (Matrix.fromBlocks 0 matMuInv 1 0) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨i', rfl⟩ := fin44Equiv.surjective i
  obtain ⟨j', rfl⟩ := fin44Equiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    (
      simp [matAInv, fin44Equiv, finSumFinEquiv, Matrix.one_apply, Fin.ext_iff, eq_comm]
      try (intro h; omega))

private lemma matC_eq_blocks :
    matC = Matrix.reindex fin44Equiv fin44Equiv (Matrix.fromBlocks 0 1 (-matMu) 0) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨i', rfl⟩ := fin44Equiv.surjective i
  obtain ⟨j', rfl⟩ := fin44Equiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    (
      simp [matC, fin44Equiv, finSumFinEquiv, Matrix.one_apply, Fin.ext_iff]
      try (split_ifs <;> omega))

private lemma matCInv_eq_blocks :
    matCInv = Matrix.reindex fin44Equiv fin44Equiv (Matrix.fromBlocks 0 (-matMuInv) 1 0) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨i', rfl⟩ := fin44Equiv.surjective i
  obtain ⟨j', rfl⟩ := fin44Equiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    (
      simp [matCInv, fin44Equiv, finSumFinEquiv, Matrix.one_apply, Fin.ext_iff, eq_comm]
      try (intro h; omega))

private lemma reindex_mul_eq_one {A B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ}
    (h : A * B = 1) :
    Matrix.reindex fin44Equiv fin44Equiv A * Matrix.reindex fin44Equiv fin44Equiv B = 1 := by
  calc Matrix.reindex fin44Equiv fin44Equiv A * Matrix.reindex fin44Equiv fin44Equiv B
      = Matrix.submatrix (A * B) fin44Equiv.symm fin44Equiv.symm :=
          (Matrix.submatrix_mul_equiv A B fin44Equiv.symm fin44Equiv.symm fin44Equiv.symm).symm
    _ = 1 := by rw [h]; ext i j; simp [Matrix.one_apply]

private lemma matA_mul_inv : matA * matAInv = 1 := by
  rw [matA_eq_blocks, matAInv_eq_blocks]
  exact reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply, matMu_mul_inv,
    Matrix.fromBlocks_one])

private lemma matAInv_mul : matAInv * matA = 1 := by
  rw [matA_eq_blocks, matAInv_eq_blocks]
  exact reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply, matMuInv_mul,
    Matrix.fromBlocks_one])

private lemma matC_mul_inv : matC * matCInv = 1 := by
  rw [matC_eq_blocks, matCInv_eq_blocks]
  exact reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply, matMu_mul_inv,
    Matrix.fromBlocks_one])

private lemma matCInv_mul : matCInv * matC = 1 := by
  rw [matC_eq_blocks, matCInv_eq_blocks]
  exact reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply, matMuInv_mul,
    Matrix.fromBlocks_one])

/-! ### Section 2. The lattice embedding `B : ℝ⁸ ≃ₗ[ℝ] ℂ⁴` and complete `S₄` + `(r₁, r₂)` Hodge
vanishing (`Hdg^k(M) = 0` for all `k ∈ {1, 2, 3}`) -/

private def evalA (i : Fin 4) (u : Fin 8 → ℂ) : ℂ :=
  ∑ j : Fin 4, u ⟨j.1, by omega⟩ * oBas (qRt i) j

private def evalB (i : Fin 4) (u : Fin 8 → ℂ) : ℂ :=
  ∑ j : Fin 4, u ⟨j.1 + 4, by omega⟩ * oBas (qRt i) j

private def evalAR (r : ℝ) (u : Fin 8 → ℝ) : ℝ := ∑ j : Fin 4, u ⟨j.1, by omega⟩ * oBasR r j

private def evalBR (r : ℝ) (u : Fin 8 → ℝ) : ℝ := ∑ j : Fin 4, u ⟨j.1 + 4, by omega⟩ * oBasR r j

/-- The `ℝ`-linear isomorphism `pLin : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℂ)` identifying `ℤ⁸ = O ⊕ O`
with our lattice `Λ ⊂ ℂ⁴`. -/
private def pLin : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℂ) where
  toFun u := fun m => match m with
    | 0 => ⟨r1 * (lam1 * evalAR rho1 u + evalBR rho1 u),
            r1⁻¹ * (lam1 * evalAR rho1 u - evalBR rho1 u)⟩
    | 1 => ⟨r2 * (lam2 * evalAR rho2 u + evalBR rho2 u),
            r2⁻¹ * (lam2 * evalAR rho2 u - evalBR rho2 u)⟩
    | 2 => (az : ℂ) * evalA 2 (fun j => (u j : ℂ))
    | 3 => evalB 2 (fun j => (u j : ℂ))
  map_add' u v := by
    ext m
    fin_cases m
    · apply Complex.ext <;>
        simp [evalAR, evalBR, Finset.sum_add_distrib, add_mul] <;> ring
    · apply Complex.ext <;>
        simp [evalAR, evalBR, Finset.sum_add_distrib, add_mul] <;> ring
    · simp [evalA, Finset.sum_add_distrib, add_mul, mul_add]
    · simp [evalB, Finset.sum_add_distrib, add_mul]
  map_smul' c u := by
    have hA : ∀ r, evalAR r (c • u) = c * evalAR r u := fun r => by
      simp only [evalAR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hB : ∀ r, evalBR r (c • u) = c * evalBR r u := fun r => by
      simp only [evalBR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    ext m; fin_cases m
    · apply Complex.ext <;> simp [hA, hB] <;> ring
    · apply Complex.ext <;> simp [hA, hB] <;> ring
    · simp only [Fin.isValue, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, evalA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [Fin.isValue, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, evalB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

private def oBasM : Matrix (Fin 4) (Fin 4) ℂ := fun i j => oBas (qRt i) j

private lemma oBasisMat_isUnit : IsUnit oBasM := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have heq : oBasM = Matrix.vandermonde qRt * Matrix.diagonal ![1, 4, 4, 4] := by
    ext i j
    fin_cases j <;> simp [oBasM, oBas, Matrix.vandermonde, mul_comm]
  rw [heq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  refine IsUnit.mk0 _ (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    exact qRoot_injective.ne (Finset.mem_Ioi.mp hj).ne'
  · simp [Fin.prod_univ_four]

private lemma eval_zero_of_all_qRoot {c : Fin 4 → ℂ}
    (h : ∀ i : Fin 4, ∑ j : Fin 4, c j * oBas (qRt i) j = 0) : c = 0 := by
  obtain ⟨u, hu⟩ := oBasisMat_isUnit
  have hmv : oBasM.mulVec c = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, oBasM, Pi.zero_apply]
    simpa [mul_comm] using h i
  have : (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℂ).mulVec (oBasM.mulVec c) = 0 := by
    rw [hmv, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec] at this

private lemma phiLin_bijective : Function.Bijective pLin := by
  have hinj : Function.Injective pLin := by
    intro u v huv
    have hw : pLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    set d := u - v
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have h2 := congrFun hw 2
    have h3 := congrFun hw 3
    have h0re : r1 * (lam1 * evalAR rho1 d + evalBR rho1 d) = 0 := by
      simpa [pLin] using congrArg Complex.re h0
    have h0im : r1⁻¹ * (lam1 * evalAR rho1 d - evalBR rho1 d) = 0 := by
      simpa [pLin] using congrArg Complex.im h0
    have h0p := (mul_eq_zero.mp h0re).resolve_left r1_pos.ne'
    have h0m := (mul_eq_zero.mp h0im).resolve_left (inv_ne_zero r1_pos.ne')
    have ha0 : evalAR rho1 d = 0 :=
      (mul_eq_zero.mp (show lam1 * evalAR rho1 d = 0 by linarith)).resolve_left lam1_pos.ne'
    have hb0 : evalBR rho1 d = 0 := by linarith
    have h1re : r2 * (lam2 * evalAR rho2 d + evalBR rho2 d) = 0 := by
      simpa [pLin] using congrArg Complex.re h1
    have h1im : r2⁻¹ * (lam2 * evalAR rho2 d - evalBR rho2 d) = 0 := by
      simpa [pLin] using congrArg Complex.im h1
    have h1p := (mul_eq_zero.mp h1re).resolve_left r2_pos.ne'
    have h1m := (mul_eq_zero.mp h1im).resolve_left (inv_ne_zero r2_pos.ne')
    have ha1 : evalAR rho2 d = 0 :=
      (mul_eq_zero.mp (show lam2 * evalAR rho2 d = 0 by linarith)).resolve_left lam2_ne_zero
    have hb1 : evalBR rho2 d = 0 := by linarith
    have ha2 : evalA 2 (fun j => (d j : ℂ)) = 0 :=
      (mul_eq_zero.mp (by simpa [pLin] using h2)).resolve_left
        (Complex.ofReal_ne_zero.mpr az_pos.ne')
    have hb2 : evalB 2 (fun j => (d j : ℂ)) = 0 := by simpa [pLin] using h3
    have hob3 : ∀ j : Fin 4, conj (oBas (qRt 2) j) = oBas (qRt 3) j := fun j => by
      fin_cases j <;> simp [oBas, qRt, map_ofNat]
    have ha3 : evalA 3 (fun j => (d j : ℂ)) = 0 := by
      simpa [evalA, hob3] using congrArg (starRingEnd ℂ) ha2
    have hb3 : evalB 3 (fun j => (d j : ℂ)) = 0 := by
      simpa [evalB, hob3] using congrArg (starRingEnd ℂ) hb2
    have hca : (fun j : Fin 4 => (d ⟨j.1, by omega⟩ : ℂ)) = 0 := by
      refine eval_zero_of_all_qRoot fun i => ?_
      fin_cases i
      · simpa [evalAR, oBasis_ofReal, qRt] using congrArg (Complex.ofReal) ha0
      · simpa [evalAR, oBasis_ofReal, qRt] using congrArg (Complex.ofReal) ha1
      · exact ha2
      · exact ha3
    have hcb : (fun j : Fin 4 => (d ⟨j.1 + 4, by omega⟩ : ℂ)) = 0 := by
      refine eval_zero_of_all_qRoot fun i => ?_
      fin_cases i
      · simpa [evalBR, oBasis_ofReal, qRt] using congrArg (Complex.ofReal) hb0
      · simpa [evalBR, oBasis_ofReal, qRt] using congrArg (Complex.ofReal) hb1
      · exact hb2
      · exact hb3
    ext k
    have hdk : d k = 0 := by
      by_cases hk : k.1 < 4
      · exact Complex.ofReal_eq_zero.mp (congrFun hca ⟨k.1, hk⟩)
      · have := congrFun hcb ⟨k.1 - 4, by omega⟩
        simp only [show k.1 - 4 + 4 = k.1 by omega, Pi.zero_apply] at this
        exact Complex.ofReal_eq_zero.mp this
    exact sub_eq_zero.mp hdk
  refine ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ |>.mp hinj⟩
  have h8 : Module.finrank ℝ (Fin 8 → ℝ) = 8 := by simp
  have h4 : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin]
    have : Module.finrank ℝ ℂ = 2 := by
      simpa using (Module.finrank_eq_card_basis Complex.basisOneI)
    simp [this]
  rw [h8, h4]

private def phiEq : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℂ) := LinearEquiv.ofBijective pLin phiLin_bijective

private def linZ (M : Matrix (Fin 8) (Fin 8) ℤ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun u := fun i => ∑ j : Fin 8, (M i j : ℝ) * u j
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; ext j; ring

private lemma evalA_matA (i : Fin 4) (u : Fin 8 → ℝ) :
    evalA i (fun k => (linZ matA u k : ℂ)) = evalB i (fun k => (u k : ℂ)) := by
  simp only [evalA, evalB, linZ, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [matA, dif_pos j.2, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [Finset.sum_eq_single ⟨j.1 + 4, by omega⟩
    (fun k _ hk => by
      have : j.1 + 4 ≠ k.1 := fun h => hk (Fin.ext h.symm); simp [this])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma evalB_matA (i : Fin 4) (u : Fin 8 → ℝ) : evalB i (fun k => (linZ matA u k : ℂ)) =
      (qRt i) ^ 30 * evalA i (fun k => (u k : ℂ)) := by
  simp only [evalA, evalB, linZ, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  have h1 : ∀ j : Fin 4, (∑ k : Fin 8, (matA ⟨j.1 + 4, by omega⟩ k : ℂ) * (u k : ℂ)) =
      ∑ l : Fin 4, (matMu j l : ℂ) * (u ⟨l.1, by omega⟩ : ℂ) := by
    intro j
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]
    simp [matA, show ¬(j.1 + 4 < 4) by omega]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc ∑ x : Fin 4, (matMu x l : ℂ) * (u ⟨l.1, by omega⟩ : ℂ) * oBas (qRt i) x
      = (u ⟨l.1, by omega⟩ : ℂ) * ∑ x : Fin 4, (matMu x l : ℂ) * oBas (qRt i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = (u ⟨l.1, by omega⟩ : ℂ) * ((qRt i) ^ 30 * oBas (qRt i) l) := by
          rw [matMu_mul_oBasis]
    _ = (qRt i) ^ 30 * ((u ⟨l.1, by omega⟩ : ℂ) * oBas (qRt i) l) := by ring

private lemma linZ_matC_lo (u : Fin 8 → ℝ) (j : Fin 4) :
    linZ matC u ⟨j.1, by omega⟩ = linZ matA u ⟨j.1, by omega⟩ := by
  simp only [linZ, LinearMap.coe_mk, AddHom.coe_mk, matC, matA, dif_pos j.2]

private lemma linZ_matC_hi (u : Fin 8 → ℝ) (j : Fin 4) :
    linZ matC u ⟨j.1 + 4, by omega⟩ = -linZ matA u ⟨j.1 + 4, by omega⟩ := by
  simp only [linZ, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnh : ¬(j.1 + 4 < 4) := by omega
  simp only [matC, matA, dif_neg hnh]
  by_cases hk : k.1 < 4 <;> simp [hk]

private lemma evalA_matC (i : Fin 4) (u : Fin 8 → ℝ) :
    evalA i (fun k => (linZ matC u k : ℂ)) = evalB i (fun k => (u k : ℂ)) := by
  rw [← evalA_matA]; simp only [evalA, linZ_matC_lo]

private lemma evalB_matC (i : Fin 4) (u : Fin 8 → ℝ) : evalB i (fun k => (linZ matC u k : ℂ)) =
      -((qRt i) ^ 30 * evalA i (fun k => (u k : ℂ))) := by
  rw [← evalB_matA]; simp only [evalB, linZ_matC_hi, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib]

private lemma evalAR_matA_rho1 (u : Fin 8 → ℝ) : evalAR rho1 (linZ matA u) = evalBR rho1 u := by
  have := evalA_matA 0 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalBR_matA_rho1 (u : Fin 8 → ℝ) :
    evalBR rho1 (linZ matA u) = mu1 * evalAR rho1 u := by
  have := evalB_matA 0 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalAR_matA_rho2 (u : Fin 8 → ℝ) : evalAR rho2 (linZ matA u) = evalBR rho2 u := by
  have := evalA_matA 1 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalBR_matA_rho2 (u : Fin 8 → ℝ) :
    evalBR rho2 (linZ matA u) = mu2 * evalAR rho2 u := by
  have := evalB_matA 1 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalAR_matC_rho1 (u : Fin 8 → ℝ) : evalAR rho1 (linZ matC u) = evalBR rho1 u := by
  have := evalA_matC 0 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalBR_matC_rho1 (u : Fin 8 → ℝ) :
    evalBR rho1 (linZ matC u) = -(mu1 * evalAR rho1 u) := by
  have := evalB_matC 0 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalAR_matC_rho2 (u : Fin 8 → ℝ) : evalAR rho2 (linZ matC u) = evalBR rho2 u := by
  have := evalA_matC 1 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma evalBR_matC_rho2 (u : Fin 8 → ℝ) :
    evalBR rho2 (linZ matC u) = -(mu2 * evalAR rho2 u) := by
  have := evalB_matC 1 u
  simp only [evalA, evalB, qRt, oBasis_ofReal] at this
  exact_mod_cast this

private lemma phiLin_matA (u : Fin 8 → ℝ) : pLin (linZ matA u) 0 = (lam1 : ℂ) * conj (pLin u 0) ∧
    pLin (linZ matA u) 1 = (lam2 : ℂ) * conj (pLin u 1) ∧
    pLin (linZ matA u) 2 = (az : ℂ) * pLin u 3 ∧
    pLin (linZ matA u) 3 = (muz / (az : ℂ)) * pLin u 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;>
      simp [pLin, evalAR_matA_rho1, evalBR_matA_rho1, mu1_eq_sq] <;> ring
  · apply Complex.ext <;>
      simp [pLin, evalAR_matA_rho2, evalBR_matA_rho2, mu2_eq_sq] <;> ring
  · simp [pLin, evalA_matA]
  · have haz : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr az_pos.ne'
    simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, evalB_matA, qRt]
    change zc ^ 30 * _ = (muz / (az : ℂ)) * ((az : ℂ) * _)
    unfold muz; rw [← mul_assoc, div_mul_cancel₀ _ haz]

private def om0 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private lemma om0_mul_I (z w : ℂ) : om0 z (Complex.I * w) = z.re * w.re + z.im * w.im := by
  simp [om0]

private def wgtM : Fin 4 → ℝ
  | 0 => mu1
  | 1 => mu2
  | 2 => az ^ 2
  | 3 => az ^ 2

private lemma wgtM_pos (m : Fin 4) : 0 < wgtM m := by
  fin_cases m
  · exact mu1_pos
  · exact mu2_pos
  · exact sq_pos_of_pos az_pos
  · exact sq_pos_of_pos az_pos

private def omCpx (wgt : Fin 4 → ℝ) (z w : Fin 4 → ℂ) : ℝ := ∑ m : Fin 4, wgt m * om0 (z m) (w m)

private def gCpx (wgt : Fin 4 → ℝ) (z w : Fin 4 → ℂ) : ℝ := omCpx wgt z (Complex.I • w)

private lemma matC_pulls_back_om (u v : Fin 8 → ℝ) :
    omCpx (fun _ => 1) (pLin (linZ matC u)) (pLin (linZ matC v)) =
      omCpx wgtM (pLin u) (pLin v) := by
  simp only [omCpx, Fin.sum_univ_four, one_mul, wgtM]
  have h0 : om0 (pLin (linZ matC u) 0) (pLin (linZ matC v) 0) =
      mu1 * om0 (pLin u 0) (pLin v 0) := by
    simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, om0, evalAR_matC_rho1, evalBR_matC_rho1,
      mu1_eq_sq]
    ring
  have h1 : om0 (pLin (linZ matC u) 1) (pLin (linZ matC v) 1) =
      mu2 * om0 (pLin u 1) (pLin v 1) := by
    simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, om0, evalAR_matC_rho2, evalBR_matC_rho2,
      mu2_eq_sq]
    ring
  have hom_scale : ∀ (c z w : ℂ), om0 (c * z) (c * w) = Complex.normSq c * om0 z w := by
    intro c z w; simp [om0, Complex.normSq_apply]; ring
  have h2 : om0 (pLin (linZ matC u) 2) (pLin (linZ matC v) 2) =
      az ^ 2 * om0 (pLin u 3) (pLin v 3) := by
    simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, evalA_matC]
    rw [hom_scale, Complex.normSq_ofReal]; ring
  have h3 : om0 (pLin (linZ matC u) 3) (pLin (linZ matC v) 3) =
      az ^ 2 * om0 (pLin u 2) (pLin v 2) := by
    simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, evalB_matC, qRt]
    have hneg : ∀ z w : ℂ, om0 (-z) (-w) = om0 z w := fun z w => by simp [om0]
    rw [hneg, hom_scale, hom_scale, Complex.normSq_ofReal]
    have hns : Complex.normSq (zc ^ 30) = (az ^ 2) ^ 2 := by
      rw [az_sq]; unfold lamz; rw [map_pow, map_pow]; ring
    rw [hns]; ring
  rw [h0, h1, h2, h3]; ring

private lemma matA_pulls_back_g (u v : Fin 8 → ℝ) :
    gCpx (fun _ => 1) (pLin (linZ matA u)) (pLin (linZ matA v)) =
      gCpx wgtM (pLin u) (pLin v) := by
  simp only [gCpx, omCpx, Fin.sum_univ_four, one_mul, wgtM, Pi.smul_apply, smul_eq_mul, om0_mul_I]
  obtain ⟨hu0, hu1, hu2, hu3⟩ := phiLin_matA u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := phiLin_matA v
  rw [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]
  have hinner : ∀ (c z w : ℂ), (c * z).re * (c * w).re + (c * z).im * (c * w).im =
        Complex.normSq c * (z.re * w.re + z.im * w.im) := by
    intro c z w; simp [Complex.normSq_apply]; ring
  have hconj : ∀ z w : ℂ,
      (conj z).re * (conj w).re + (conj z).im * (conj w).im = z.re * w.re + z.im * w.im := by
    intro z w; simp
  rw [hinner, hinner, hinner, hinner, hconj, hconj]; simp only [Complex.normSq_ofReal, map_div₀]
  have hns : Complex.normSq muz / (az * az) = az ^ 2 := by
    have haz : az * az ≠ 0 := mul_ne_zero az_pos.ne' az_pos.ne'
    rw [div_eq_iff haz, muz_eq_sq, map_pow, ← az_sq]; ring
  rw [hns, mu1_eq_sq, mu2_eq_sq]; ring

private def cpxToR8Equiv : (Fin 4 → ℂ) ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun w k := if k.1 % 2 = 0 then (w ⟨k.1 / 2, by omega⟩).re else (w ⟨k.1 / 2, by omega⟩).im
  invFun v m := ⟨v ⟨2 * m.1, by omega⟩, v ⟨2 * m.1 + 1, by omega⟩⟩
  left_inv w := by ext m; fin_cases m <;> apply Complex.ext <;> rfl
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> simp

private lemma matA_cpx_det_one : LinearMap.det
      (phiEq.toLinearMap.comp ((linZ matA).comp phiEq.symm.toLinearMap)) = 1 := by
  let f := phiEq.toLinearMap.comp ((linZ matA).comp phiEq.symm.toLinearMap)
  let g : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    cpxToR8Equiv.toLinearMap.comp (f.comp cpxToR8Equiv.symm.toLinearMap)
  rw [show LinearMap.det f = LinearMap.det g from (LinearMap.det_conj f cpxToR8Equiv).symm]
  set c : ℂ := muz / (az : ℂ)
  have hg : ∀ v : Fin 8 → ℝ, g v = ![lam1 * v 0, -lam1 * v 1, lam2 * v 2, -lam2 * v 3,
              az * v 6, az * v 7, c.re * v 4 - c.im * v 5, c.im * v 4 + c.re * v 5] := by
    intro v
    obtain ⟨h0, h1, h2, h3⟩ := phiLin_matA (phiEq.symm (cpxToR8Equiv.symm v))
    have hfv : ∀ w, f w = pLin (linZ matA (phiEq.symm w)) := fun _ => rfl
    have hge : ∀ k, g v k = cpxToR8Equiv (f (cpxToR8Equiv.symm v)) k := fun _ => rfl
    have hca : ∀ w, pLin (phiEq.symm w) = w := phiEq.apply_symm_apply
    ext k; rw [hge k, hfv]
    fin_cases k
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.re h0
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.im h0
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.re h1
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.im h1
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.re h2
    · simpa [cpxToR8Equiv, hca] using congrArg Complex.im h2
    · simpa [cpxToR8Equiv, hca, c] using congrArg Complex.re h3
    · have := congrArg Complex.im h3
      rw [show muz / (az : ℂ) = c from rfl] at this
      simpa [cpxToR8Equiv, hca, add_comm] using this
  let σ : Equiv.Perm (Fin 8) := Equiv.swap (5 : Fin 8) 7 * Equiv.swap 4 6
  let gSwap : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin 8 => ℝ) σ).toLinearMap
  have hswap_det : LinearMap.det gSwap = 1 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 8))]
    have hpm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8)) gSwap =
        (1 : Matrix (Fin 8) (Fin 8) ℝ).submatrix ⇑(σ⁻¹) id := by
      ext i j; simp [gSwap, Matrix.one_apply, Pi.single_apply, Equiv.Perm.inv_def, eq_comm]
    rw [hpm, Matrix.det_permute σ⁻¹ (1 : Matrix (Fin 8) (Fin 8) ℝ),
      Equiv.Perm.sign_inv, Matrix.det_one, mul_one]
    have hsign : Equiv.Perm.sign σ = 1 := by
      simp only [σ, map_mul,
        Equiv.Perm.sign_swap (show (5 : Fin 8) ≠ 7 by norm_num [Fin.ext_iff]),
        Equiv.Perm.sign_swap (show (4 : Fin 8) ≠ 6 by norm_num [Fin.ext_iff])]
      rfl
    rw [hsign]; simp
  let gBlk : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := g.comp gSwap
  rw [show LinearMap.det g = LinearMap.det gBlk by simp [gBlk, LinearMap.det_comp, hswap_det],
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 8))]
  let e44 : Fin 4 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 8 :=
    ((Equiv.refl (Fin 4)).sumCongr finSumFinEquiv).trans finSumFinEquiv
  let B0 : Matrix (Fin 4 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 4 ⊕ (Fin 2 ⊕ Fin 2)) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ![lam1, -lam1, lam2, -lam2]) 0 0
      (Matrix.fromBlocks (Matrix.diagonal ![az, az]) 0 0 !![c.re, -c.im; c.im, c.re])
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8)) gBlk =
      Matrix.reindex e44 e44 B0 := by
    ext i j
    have hgs : gSwap (Pi.single j 1) = Pi.single (σ j) 1 := by
      ext k; simp only [gSwap, LinearEquiv.coe_coe, LinearEquiv.piCongrLeft'_apply,
        Pi.single_apply]
      by_cases h : k = σ j
      · subst h; simp
      · rw [if_neg h, if_neg (fun e => h (by rw [← e]; simp))]
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, gBlk,
      LinearMap.comp_apply, hgs, hg]
    have hB : Matrix.reindex e44 e44 B0 i j = B0 (e44.symm i) (e44.symm j) := rfl
    rw [hB]
    have hσ : ∀ x : Fin 8, σ x = ![0, 1, 2, 3, 6, 7, 4, 5] x := fun x => by
      fin_cases x <;> rfl
    rw [hσ j]
    fin_cases i <;> fin_cases j <;>
      simp [e44, B0, finSumFinEquiv, Matrix.fromBlocks, Fin.addCases]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_fin_two,
    Fin.prod_univ_four, Fin.prod_univ_two]
  simp only [Fin.isValue, cons_val_zero, cons_val_one]
  have hc : az ^ 2 * (c.re ^ 2 + c.im ^ 2) = (az ^ 2) ^ 2 := by
    have : c.re ^ 2 + c.im ^ 2 = Complex.normSq c := by simp [Complex.normSq_apply, sq]
    rw [this]; simp only [c, map_div₀, Complex.normSq_ofReal]
    have haz : az * az ≠ 0 := mul_ne_zero az_pos.ne' az_pos.ne'
    have hns : Complex.normSq muz = (az ^ 2) ^ 2 := by rw [muz_eq_sq, map_pow, ← az_sq]
    rw [hns]; field_simp
  calc lam1 * -lam1 * lam2 * -lam2 * (az * az * (c.re * c.re - -c.im * c.im))
      = lam1 ^ 2 * lam2 ^ 2 * (az ^ 2 * (c.re ^ 2 + c.im ^ 2)) := by ring
    _ = mu1 * mu2 * (az ^ 2) ^ 2 := by rw [hc, mu1_eq_sq, mu2_eq_sq]
    _ = 1 := weights_prod_one

private def cAlt {m : ℕ} (s : Fin m → Fin 8) : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin m) where
  toFun v := Matrix.det (Matrix.of fun a b : Fin m => v a (s b))
  map_update_add' := fun {inst} v i x y => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b => v a (s b)
    have heq : (Matrix.of fun a b : Fin m => Function.update v i (x + y) a (s b)) =
        M.updateRow i (fun b => x (s b) + y (s b)) := by
      ext a b; by_cases h : a = i <;>
        simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply,
          Pi.add_apply, h, ↓reduceIte]
    have hx : (Matrix.of fun a b : Fin m => Function.update v i x a (s b)) =
        M.updateRow i (fun b => x (s b)) := by
      ext a b; by_cases h : a = i <;>
        simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h,
          ↓reduceIte]
    have hy : (Matrix.of fun a b : Fin m => Function.update v i y a (s b)) =
        M.updateRow i (fun b => y (s b)) := by
      ext a b; by_cases h : a = i <;>
        simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h,
          ↓reduceIte]
    rw [heq, hx, hy]; exact Matrix.det_updateRow_add M i (fun b => x (s b)) (fun b => y (s b))
  map_update_smul' := fun {inst} v i c x => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b => v a (s b)
    have heq : (Matrix.of fun a b : Fin m => Function.update v i (c • x) a (s b)) =
        M.updateRow i (c • fun b => x (s b)) := by
      ext a b; by_cases h : a = i <;>
        simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply,
          Pi.smul_apply, h, ↓reduceIte]
    have hx : (Matrix.of fun a b : Fin m => Function.update v i x a (s b)) =
        M.updateRow i (fun b => x (s b)) := by
      ext a b; by_cases h : a = i <;>
        simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h,
          ↓reduceIte]
    rw [heq, hx, smul_eq_mul]; exact Matrix.det_updateRow_smul M i c (fun b => x (s b))
  map_eq_zero_of_eq' v i j h hij := Matrix.det_zero_of_row_eq hij (funext fun b => by simp [h])

private lemma strictMono_eq_of_range_eq {m : ℕ} {s t : Fin m → Fin 8}
    (hs : StrictMono s) (ht : StrictMono t) (hr : Set.range s = Set.range t) : s = t := by
  cases m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m =>
    have hle : ∀ {u v : Fin (m + 1) → Fin 8}, StrictMono u → StrictMono v →
        Set.range u ⊆ Set.range v → ∀ i, v i ≤ u i := fun {u v} hu hv hsub i => by
      induction i using Fin.induction with
      | zero =>
        obtain ⟨j, hj⟩ := hsub ⟨0, rfl⟩
        rw [← hj]; exact hv.monotone (Fin.zero_le j)
      | succ i ih =>
        obtain ⟨j, hj⟩ := hsub ⟨i.succ, rfl⟩
        rw [← hj]
        have hlt : v i.castSucc < v j :=
          lt_of_le_of_lt ih (by rw [hj]; exact hu Fin.castSucc_lt_succ)
        have hij : i.castSucc < j := by
          by_contra hge; exact not_le_of_gt hlt (hv.monotone (le_of_not_gt hge))
        exact hv.monotone (show i.succ ≤ j by rw [Fin.le_def]; exact hij)
    exact funext fun i => le_antisymm (hle ht hs hr.symm.subset i) (hle hs ht hr.subset i)

private lemma delta_det_strictMono {F : Type} [CommRing F] {m : ℕ} {s t : Fin m → Fin 8}
    (hs : StrictMono s) (ht : StrictMono t) :
    Matrix.det (Matrix.of fun a b : Fin m => if t a = s b then (1 : F) else 0) =
      if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst hst; rw [if_pos rfl]
    have hone : (Matrix.of fun a b : Fin m => if s a = s b then (1 : F) else 0) = 1 := by
      ext a b; simp [Matrix.one_apply, hs.injective.eq_iff]
    rw [hone, Matrix.det_one]
  · rw [if_neg hst]
    have hnot : ¬ Set.range t ⊆ Set.range s := fun hsub => by
      have hfeq : Finset.univ.image t = Finset.univ.image s := Finset.eq_of_subset_of_card_le
          (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases hsub ⟨a, rfl⟩ with ⟨b, hb⟩
            exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
          (by rw [Finset.card_image_of_injective _ hs.injective,
                Finset.card_image_of_injective _ ht.injective])
      refine hst (strictMono_eq_of_range_eq hs ht ?_)
      ext x; simpa using (Finset.ext_iff.mp hfeq x).symm
    obtain ⟨_, ⟨a, rfl⟩, hna⟩ := Set.not_subset.mp hnot
    exact Matrix.det_eq_zero_of_row_eq_zero a fun b => if_neg fun h => hna ⟨b, h.symm⟩

private lemma coordAlt_basis {m : ℕ} {s t : Fin m → Fin 8}
    (hs : StrictMono s) (ht : StrictMono t) :
    cAlt s (fun a => Pi.single (t a) (1 : ℝ)) = if s = t then 1 else 0 := by
  let v : Fin m → Fin 8 → ℝ := fun a => Pi.single (t a) 1
  have heq : (Matrix.of fun a b : Fin m => v a (s b)) =
      Matrix.of fun a b : Fin m => if t a = s b then (1 : ℝ) else 0 := by
    ext a b; simp [v, Pi.single_apply, eq_comm]
  change (Matrix.of fun a b : Fin m => v a (s b)).det = _
  rw [heq]; exact delta_det_strictMono hs ht

private lemma alt_finset_sum_apply {ι E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (S : Finset ι) (f : ι → AlternatingMap ℝ E ℝ (Fin m)) (v : Fin m → E) :
    (∑ i ∈ S, f i) v = ∑ i ∈ S, f i v :=
  map_sum ({ toFun := fun g : AlternatingMap ℝ E ℝ (Fin m) => g v, map_zero' := rfl
             map_add' := fun _ _ => rfl } : AlternatingMap ℝ E ℝ (Fin m) →+ ℝ) f S

private lemma alt_apply_eq_sum_strictMono {m : ℕ}
    (η : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin m)) (v : Fin m → (Fin 8 → ℝ)) :
    η v = ∑ t : {t : Fin m → Fin 8 // StrictMono t},
      η (fun a => Pi.single (t.1 a) 1) * cAlt t.1 v := by
  let diff : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin m) :=
    η - ∑ t : {t : Fin m → Fin 8 // StrictMono t}, η (fun a => Pi.single (t.1 a) 1) • cAlt t.1
  have hdiff_single : ∀ f : Fin m → Fin 8,
      diff (fun a => Pi.single (f a) (1 : ℝ)) = 0 := by
    intro f
    by_cases hfinj : Function.Injective f
    · let S : Finset (Fin 8) := Finset.univ.image f
      have hS : S.card = m := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let e := S.orderEmbOfFin hS
      let t₀ : {t : Fin m → Fin 8 // StrictMono t} := ⟨fun a => e a, e.strictMono⟩
      have hsurj : ∀ a, ∃ b, t₀.1 b = f a := fun a => by
        obtain ⟨b, hb⟩ : f a ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hS]; exact Finset.mem_image_of_mem f (Finset.mem_univ a)
        exact ⟨b, hb⟩
      let πfun : Fin m → Fin m := fun a => Classical.choose (hsurj a)
      have hπ : ∀ a, t₀.1 (πfun a) = f a := fun a => Classical.choose_spec (hsurj a)
      have hπ_inj : Function.Injective πfun := fun a b h =>
        hfinj ((hπ a).symm.trans ((congrArg t₀.1 h).trans (hπ b)))
      let π : Equiv.Perm (Fin m) := Equiv.ofBijective πfun
        ((Fintype.bijective_iff_injective_and_card πfun).mpr ⟨hπ_inj, rfl⟩)
      have hf_eq : (fun a => Pi.single (f a) (1 : ℝ)) =
          (fun a => Pi.single (t₀.1 a) (1 : ℝ)) ∘ π := by
        ext a j; simp [π, hπ a]
      rw [hf_eq, AlternatingMap.map_perm]
      have h0 : diff (fun a => Pi.single (t₀.1 a) (1 : ℝ)) = 0 := by
        simp only [diff, AlternatingMap.sub_apply, alt_finset_sum_apply,
          AlternatingMap.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single t₀
          (fun t _ ht => by
            rw [coordAlt_basis t.2 t₀.2, if_neg (fun h => ht (Subtype.ext h)), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h),
          coordAlt_basis t₀.2 t₀.2, if_pos rfl, mul_one, sub_self]
      rw [h0, smul_zero]
    · simp only [Function.Injective] at hfinj; push Not at hfinj
      obtain ⟨a, b, hab, hne⟩ := hfinj
      exact diff.map_eq_zero_of_eq _ (by simp [hab]) hne
  have hv : v = fun a => ∑ j : Fin 8, v a j • Pi.single j (1 : ℝ) := by
    ext a j; simp [Pi.single_apply]
  have hzero : diff v = 0 := by
    change diff.toMultilinearMap v = 0
    rw [hv, MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
    change (∏ i, v i (f i)) • diff (fun a => Pi.single (f a) 1) = 0
    rw [hdiff_single f, smul_zero]
  simpa only [diff, AlternatingMap.sub_apply, alt_finset_sum_apply,
    AlternatingMap.smul_apply, smul_eq_mul, sub_eq_zero] using hzero

private def dzForm (l : Fin 8) : (Fin 4 → ℂ) →ₗ[ℝ] ℂ where
  toFun w := if h : l.1 < 4 then w ⟨l.1, h⟩ else conj (w ⟨l.1 - 4, by omega⟩)
  map_add' _ _ := by by_cases h : l.1 < 4 <;> simp [h]
  map_smul' _ _ := by by_cases h : l.1 < 4 <;> simp [h, Complex.real_smul]

private def pqF {m : ℕ} (s : Fin m → Fin 8) (v : Fin m → (Fin 4 → ℂ)) : ℂ :=
  Matrix.det (Matrix.of fun a b : Fin m => dzForm (s b) (v a))

private lemma pqForm_update_add {m : ℕ} (s : Fin m → Fin 8) (v : Fin m → (Fin 4 → ℂ))
    (i : Fin m) (x y : Fin 4 → ℂ) :
    pqF s (Function.update v i (x + y)) =
      pqF s (Function.update v i x) + pqF s (Function.update v i y) := by
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => dzForm (s b) (v a)
  have h1 : (Matrix.of fun a b => dzForm (s b) (Function.update v i (x + y) a)) =
      M.updateRow i (fun b => dzForm (s b) x + dzForm (s b) y) := by
    ext a b; by_cases h : a = i <;>
      simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, map_add,
        h, ↓reduceIte]
  have h2 : (Matrix.of fun a b => dzForm (s b) (Function.update v i x a)) =
      M.updateRow i (fun b => dzForm (s b) x) := by
    ext a b; by_cases h : a = i <;>
      simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h, ↓reduceIte]
  have h3 : (Matrix.of fun a b => dzForm (s b) (Function.update v i y a)) =
      M.updateRow i (fun b => dzForm (s b) y) := by
    ext a b; by_cases h : a = i <;>
      simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h, ↓reduceIte]
  simp only [pqF, h1, h2, h3]; exact Matrix.det_updateRow_add M i _ _

private lemma pqForm_update_smul {m : ℕ} (s : Fin m → Fin 8) (v : Fin m → (Fin 4 → ℂ))
    (i : Fin m) (c : ℝ) (x : Fin 4 → ℂ) :
    pqF s (Function.update v i (c • x)) = (c : ℂ) * pqF s (Function.update v i x) := by
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => dzForm (s b) (v a)
  have h1 : (Matrix.of fun a b => dzForm (s b) (Function.update v i (c • x) a)) =
      M.updateRow i ((c : ℂ) • fun b => dzForm (s b) x) := by
    ext a b; by_cases h : a = i <;>
      simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, map_smul,
        Complex.real_smul, Pi.smul_apply, smul_eq_mul, h, ↓reduceIte]
  have h2 : (Matrix.of fun a b => dzForm (s b) (Function.update v i x a)) =
      M.updateRow i (fun b => dzForm (s b) x) := by
    ext a b; by_cases h : a = i <;>
      simp only [M, Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply, h, ↓reduceIte]
  simp only [pqF, h1, h2]; exact Matrix.det_updateRow_smul M i (c : ℂ) _

private def pqRe {m : ℕ} (s : Fin m → Fin 8) : AlternatingMap ℝ (Fin 4 → ℂ) ℝ (Fin m) where
  toFun v := (pqF s v).re
  map_update_add' := fun {inst} v i x y => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    exact (congrArg Complex.re (pqForm_update_add s v i x y)).trans (Complex.add_re _ _)
  map_update_smul' := fun {inst} v i c x => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    simpa using congrArg Complex.re (pqForm_update_smul s v i c x)
  map_eq_zero_of_eq' v i j h hij := by
    rw [show pqF s v = 0 from Matrix.det_zero_of_row_eq hij (funext fun _ => by simp [h]),
      Complex.zero_re]

private def pqIm {m : ℕ} (s : Fin m → Fin 8) : AlternatingMap ℝ (Fin 4 → ℂ) ℝ (Fin m) where
  toFun v := (pqF s v).im
  map_update_add' := fun {inst} v i x y => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    exact (congrArg Complex.im (pqForm_update_add s v i x y)).trans (Complex.add_im _ _)
  map_update_smul' := fun {inst} v i c x => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    simpa using congrArg Complex.im (pqForm_update_smul s v i c x)
  map_eq_zero_of_eq' v i j h hij := by
    rw [show pqF s v = 0 from Matrix.det_zero_of_row_eq hij (funext fun _ => by simp [h]),
      Complex.zero_im]

private lemma det_eq_zero_of_col_dep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin n → ℂ) (hc : c ≠ 0) (hmv : M.mulVec c = 0) : M.det = 0 := by
  by_contra hne
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 _ hne)
  have hc0 : c = 0 := by
    have := congrArg (Matrix.mulVec (↑U⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hmv
    rwa [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact hc hc0

private lemma pq_van {k : ℕ} (L : (Fin k → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (s : Fin (2 * k) → Fin 8)
    (hs : (Finset.univ.filter (fun b : Fin (2 * k) => (s b).1 < 4)).card ≠ k)
    (u : Fin (2 * k) → (Fin k → ℂ)) :
    pqF s (fun a => L (u a)) = 0 := by
  let H := Finset.univ.filter (fun b : Fin (2 * k) => (s b).1 < 4)
  let A := Finset.univ.filter (fun b : Fin (2 * k) => ¬ (s b).1 < 4)
  have hsum : H.card + A.card = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (fun b => (s b).1 < 4)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rcases (show k < H.card ∨ k < A.card by
    have : H.card ≠ k := hs; omega) with hH | hA
  · let f : H → (Fin k → ℂ) := fun b j =>
      L (Pi.single j 1) ⟨(s b.1).1, (Finset.mem_filter.mp b.2).2⟩
    have hnot : ¬ LinearIndependent ℂ f := fun hli => by
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at hle; omega
    obtain ⟨g, hg, b₀, hb₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    refine det_eq_zero_of_col_dep _ (fun b => if hb : b ∈ H then g ⟨b, hb⟩ else 0)
      (fun hc => hb₀ (by simpa [b₀.2] using congrFun hc b₀.1)) ?_
    ext a; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ H) (fun b _ hb => by simp [hb])]
    have hsub : (∑ b ∈ H, dzForm (s b) (L (u a)) * (if hb : b ∈ H then g ⟨b, hb⟩ else 0)) =
        ∑ b : H, g b * dzForm (s b.1) (L (u a)) := by
      refine (Finset.sum_bij (fun (b : H) _ => b.1) (fun b _ => b.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => by simp [b.2, mul_comm])).symm
    rw [hsub]
    have hw : u a = ∑ j : Fin k, u a j • Pi.single j (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    have hdz : ∀ b : H, dzForm (s b.1) (L (u a)) = ∑ j : Fin k, u a j * f b j := fun b => by
      simp only [dzForm, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (Finset.mem_filter.mp b.2).2]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, f]
    simp_rw [hdz, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ b : H, g b * f b j = 0 := by simpa using congrFun hg j
    calc ∑ b : H, g b * (u a j * f b j)
        = u a j * ∑ b : H, g b * f b j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hj, mul_zero]
  · let f : A → (Fin k → ℂ) := fun b j => conj (L (Pi.single j 1) ⟨(s b.1).1 - 4, by
        have := (Finset.mem_filter.mp b.2).2; omega⟩)
    have hnot : ¬ LinearIndependent ℂ f := fun hli => by
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at hle; omega
    obtain ⟨g, hg, b₀, hb₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    refine det_eq_zero_of_col_dep _ (fun b => if hb : b ∈ A then g ⟨b, hb⟩ else 0)
      (fun hc => hb₀ (by simpa [b₀.2] using congrFun hc b₀.1)) ?_
    ext a; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun b _ hb => by simp [hb])]
    have hsub : (∑ b ∈ A, dzForm (s b) (L (u a)) * (if hb : b ∈ A then g ⟨b, hb⟩ else 0)) =
        ∑ b : A, g b * dzForm (s b.1) (L (u a)) := by
      refine (Finset.sum_bij (fun (b : A) _ => b.1) (fun b _ => b.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => by simp [b.2, mul_comm])).symm
    rw [hsub]
    have hw : u a = ∑ j : Fin k, u a j • Pi.single j (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    have hdz : ∀ b : A, dzForm (s b.1) (L (u a)) = ∑ j : Fin k, conj (u a j) * f b j :=
      fun b => by
        simp only [dzForm, LinearMap.coe_mk, AddHom.coe_mk, dif_neg (Finset.mem_filter.mp b.2).2]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, f]
    simp_rw [hdz, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ b : A, g b * f b j = 0 := by simpa using congrFun hg j
    calc ∑ b : A, g b * (conj (u a j) * f b j)
        = conj (u a j) * ∑ b : A, g b * f b j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hj, mul_zero]

private def wirtForm (k : ℕ) : AlternatingMap ℝ (Fin 4 → ℂ) ℝ (Fin (2 * k)) where
  toFun v := ∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
    ∏ j : Fin k, omCpx wgtM (v (π ⟨2 * j.1, by omega⟩)) (v (π ⟨2 * j.1 + 1, by omega⟩))
  map_update_add' v i x y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← mul_add]; congr 1
    let j₀ : Fin k := ⟨(π.symm i).1 / 2, by have := (π.symm i).2; omega⟩
    have hrest : ∀ j : Fin k, j ≠ j₀ →
        π ⟨2 * j.1, by omega⟩ ≠ i ∧ π ⟨2 * j.1 + 1, by omega⟩ ≠ i := fun j hj => by
      refine ⟨fun h => hj (Fin.ext ?_), fun h => hj (Fin.ext ?_)⟩ <;>
        (have := congrArg (fun x => (π.symm x).1) h; simp at this; dsimp [j₀]; omega)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hpeq : ∀ z, (∏ j ∈ Finset.univ.erase j₀,
        omCpx wgtM (Function.update v i z (π ⟨2 * j.1, by omega⟩))
          (Function.update v i z (π ⟨2 * j.1 + 1, by omega⟩))) =
        ∏ j ∈ Finset.univ.erase j₀,
          omCpx wgtM (v (π ⟨2 * j.1, by omega⟩)) (v (π ⟨2 * j.1 + 1, by omega⟩)) := fun z =>
      Finset.prod_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := hrest j (Finset.mem_erase.mp hj).1
        simp [Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hpeq, hpeq, hpeq, ← add_mul]; congr 1
    by_cases hev : (π.symm i).1 % 2 = 0
    · have h1 : π ⟨2 * j₀.1, by omega⟩ = i := π.symm.injective (by simp; ext; dsimp [j₀]; omega)
      have h2 : π ⟨2 * j₀.1 + 1, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (π.injective (h.trans h1.symm)); dsimp at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h2, omCpx, om0,
        Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have h2 : π ⟨2 * j₀.1 + 1, by omega⟩ = i :=
        π.symm.injective (by simp; ext; dsimp [j₀]; omega)
      have h1 : π ⟨2 * j₀.1, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (π.injective (h.trans h2.symm)); dsimp at this; omega
      simp only [h2, Function.update_self, Function.update_of_ne h1, omCpx, om0,
        Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  map_update_smul' := fun {inst} v i c x => by
    cases Subsingleton.elim inst (instDecidableEqFin (2 * k))
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [mul_left_comm]; congr 1
    let j₀ : Fin k := ⟨(π.symm i).1 / 2, by have := (π.symm i).2; omega⟩
    have hrest : ∀ j : Fin k, j ≠ j₀ →
        π ⟨2 * j.1, by omega⟩ ≠ i ∧ π ⟨2 * j.1 + 1, by omega⟩ ≠ i := fun j hj => by
      refine ⟨fun h => hj (Fin.ext ?_), fun h => hj (Fin.ext ?_)⟩ <;>
        (have := congrArg (fun x => (π.symm x).1) h; simp at this; dsimp [j₀]; omega)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hpeq : ∀ y : Fin 4 → ℂ, (∏ j ∈ Finset.univ.erase j₀,
        omCpx wgtM (Function.update v i y (π ⟨2 * j.1, by omega⟩))
          (Function.update v i y (π ⟨2 * j.1 + 1, by omega⟩))) =
        ∏ j ∈ Finset.univ.erase j₀,
          omCpx wgtM (v (π ⟨2 * j.1, by omega⟩)) (v (π ⟨2 * j.1 + 1, by omega⟩)) := fun y =>
      Finset.prod_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := hrest j (Finset.mem_erase.mp hj).1
        simp [Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hpeq (c • x), hpeq x, ← mul_assoc]; congr 1
    by_cases hev : (π.symm i).1 % 2 = 0
    · have h1 : π ⟨2 * j₀.1, by omega⟩ = i := π.symm.injective (by simp; ext; dsimp [j₀]; omega)
      have h2 : π ⟨2 * j₀.1 + 1, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (π.injective (h.trans h1.symm)); dsimp at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h2, omCpx, om0,
        Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have h2 : π ⟨2 * j₀.1 + 1, by omega⟩ = i :=
        π.symm.injective (by simp; ext; dsimp [j₀]; omega)
      have h1 : π ⟨2 * j₀.1, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (π.injective (h.trans h2.symm)); dsimp at this; omega
      simp only [h2, Function.update_self, Function.update_of_ne h1, omCpx, om0,
        Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  map_eq_zero_of_eq' v a b hab hne := by
    have hinv : ∀ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign (Equiv.swap a b * π) : ℝ) *
          (∏ j : Fin k, omCpx wgtM (v ((Equiv.swap a b * π) ⟨2 * j.1, by omega⟩))
            (v ((Equiv.swap a b * π) ⟨2 * j.1 + 1, by omega⟩))) =
        -((Equiv.Perm.sign π : ℝ) * ∏ j : Fin k, omCpx wgtM (v (π ⟨2 * j.1, by omega⟩))
            (v (π ⟨2 * j.1 + 1, by omega⟩))) := fun π => by
      have hvs : ∀ x, v (Equiv.swap a b x) = v x := fun x => by
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · by_cases hxb : x = b
          · subst hxb; simp [hab]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      simp [map_mul, Equiv.Perm.sign_swap hne, hvs]
    have h2 : 2 * (∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
        ∏ j : Fin k, omCpx wgtM (v (π ⟨2 * j.1, by omega⟩))
          (v (π ⟨2 * j.1 + 1, by omega⟩))) = 0 := by
      rw [two_mul]
      conv_lhs => arg 1; rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
      simp only [Equiv.coe_mulLeft, hinv, Finset.sum_neg_distrib, neg_add_cancel]
    linarith

private def cpxRBas (k : ℕ) (a : Fin (2 * k)) : Fin k → ℂ :=
  Pi.single ⟨a.1 / 2, by omega⟩ (if a.1 % 2 = 0 then 1 else Complex.I)

private lemma stdCpxRealBasis_sum_eq {k : ℕ} (w : Fin k → ℂ) :
    w = ∑ a : Fin (2 * k), (if a.1 % 2 = 0 then (w ⟨a.1 / 2, by omega⟩).re
       else (w ⟨a.1 / 2, by omega⟩).im) • cpxRBas k a := by
  ext j; apply Complex.ext
  · simp only [Finset.sum_apply, Pi.smul_apply, cpxRBas, Complex.re_sum, Complex.real_smul]
    rw [Finset.sum_eq_single ⟨2 * j.1, by omega⟩
      (fun b _ hb => by
        by_cases hj : (⟨b.1 / 2, by omega⟩ : Fin k) = j
        · have hv : b.1 / 2 = j.1 := congrArg Fin.val hj
          have hne : b.1 % 2 ≠ 0 := fun h => hb (Fin.ext (by dsimp; omega))
          simp [hj, hne]
        · simp [Ne.symm hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hje : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hm : (2 * j.1) % 2 = 0 := by omega
    simp [hm]
  · simp only [Finset.sum_apply, Pi.smul_apply, cpxRBas, Complex.im_sum, Complex.real_smul]
    rw [Finset.sum_eq_single ⟨2 * j.1 + 1, by omega⟩
      (fun b _ hb => by
        by_cases hj : (⟨b.1 / 2, by omega⟩ : Fin k) = j
        · have hv : b.1 / 2 = j.1 := congrArg Fin.val hj
          have hev : b.1 % 2 = 0 := by
            have : b.1 ≠ 2 * j.1 + 1 := fun h => hb (Fin.ext h); omega
          simp [hj, hev]
        · simp [Ne.symm hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hje : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    simp [hje]

private def stdCpxRealModuleBasis (k : ℕ) : Module.Basis (Fin (2 * k)) ℝ (Fin k → ℂ) :=
  Module.Basis.mk (v := cpxRBas k)
    (Fintype.linearIndependent_iff.mpr fun g hg a => by
      have hm := congrFun hg ⟨a.1 / 2, by omega⟩
      by_cases hev : a.1 % 2 = 0
      · have hre := congrArg Complex.re hm
        simp only [Finset.sum_apply, Pi.smul_apply, cpxRBas,
          Pi.single_apply, Complex.re_sum] at hre
        rw [Finset.sum_eq_single a
          (fun b _ hba => by
            by_cases hj : (⟨b.1 / 2, by omega⟩ : Fin k) = ⟨a.1 / 2, by omega⟩
            · have hv : b.1 / 2 = a.1 / 2 := congrArg Fin.val hj
              have hbm : b.1 % 2 ≠ 0 := fun h => hba (Fin.ext (by omega))
              rw [if_pos hj.symm, if_neg hbm]; simp
            · rw [if_neg (Ne.symm hj)]; simp)
          (fun h => absurd (Finset.mem_univ _) h)] at hre
        simpa [hev] using hre
      · have him := congrArg Complex.im hm
        simp only [Finset.sum_apply, Pi.smul_apply, cpxRBas,
          Pi.single_apply, Complex.im_sum] at him
        rw [Finset.sum_eq_single a
          (fun b _ hba => by
            by_cases hj : (⟨b.1 / 2, by omega⟩ : Fin k) = ⟨a.1 / 2, by omega⟩
            · have hv : b.1 / 2 = a.1 / 2 := congrArg Fin.val hj
              have hbm : b.1 % 2 = 0 := by
                have : b.1 ≠ a.1 := fun h => hba (Fin.ext h); omega
              rw [if_pos hj.symm, if_pos hbm]; simp
            · rw [if_neg (Ne.symm hj)]; simp)
          (fun h => absurd (Finset.mem_univ _) h)] at him
        simpa [hev] using him)
    (fun w _ => by
      rw [stdCpxRealBasis_sum_eq w]; exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

private lemma det_cpx_r {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ((Matrix.fromBlocks (B.map Complex.re) (-B.map Complex.im)
        (B.map Complex.im) (B.map Complex.re)).det) = Complex.normSq B.det := by
  let X : Matrix (Fin k) (Fin k) ℂ := B.map fun z => (z.re : ℂ)
  let Y : Matrix (Fin k) (Fin k) ℂ := B.map fun z => (z.im : ℂ)
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks X (-Y) Y X
  let I0 : Matrix (Fin k) (Fin k) ℂ := 1
  let U : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks I0 (Complex.I • I0) 0 I0
  let V : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.fromBlocks I0 (-(Complex.I • I0)) 0 I0
  have hdetU : U.det = 1 := by simp [U, I0]
  have hdetV : V.det = 1 := by simp [V, I0]
  have hconj : U * M * V = Matrix.fromBlocks B 0 Y (B.map (starRingEnd ℂ)) := by
    simp only [U, M, V, Matrix.fromBlocks_multiply, I0, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
      Matrix.mul_neg]
    ext (i | i) (j | j)
    · apply Complex.ext <;> simp [X, Y]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(Y i j) * Complex.I_sq
    · rfl
    · apply Complex.ext <;> simp [X, Y]
  have hdetM : M.det = (Complex.normSq B.det : ℂ) := by
    have hd := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, hdetU, hdetV, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂,
        show B.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix B from rfl,
      ← (starRingEnd ℂ).map_det B,
      Complex.mul_conj] at hd
    exact hd
  have hcast : ((Matrix.fromBlocks (B.map Complex.re) (-B.map Complex.im)
      (B.map Complex.im) (B.map Complex.re)).det : ℂ) = M.det := by
    change Complex.ofRealHom _ = M.det
    rw [RingHom.map_det Complex.ofRealHom]
    congr 1; ext (i | i) (j | j) <;> simp [M, X, Y]
  exact Complex.ofReal_injective (hcast.trans hdetM)

private lemma cpx_rdet {k : ℕ} (f : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) :
    LinearMap.det (f.restrictScalars ℝ) = Complex.normSq (LinearMap.det f) := by
  let B : Matrix (Fin k) (Fin k) ℂ :=
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin k)) (Pi.basisFun ℂ (Fin k)) f
  let vSum : Fin k ⊕ Fin k → Fin k → ℂ
    | Sum.inl j => Pi.single j 1
    | Sum.inr j => Pi.single j Complex.I
  have hsum_eq : ∀ w : Fin k → ℂ, w = (∑ j : Fin k, (w j).re • vSum (Sum.inl j)) +
          (∑ j : Fin k, (w j).im • vSum (Sum.inr j)) := fun w => by
    ext j; apply Complex.ext <;> simp [vSum, Pi.single_apply]
  let bS : Module.Basis (Fin k ⊕ Fin k) ℝ (Fin k → ℂ) := Module.Basis.mk (v := vSum)
      (Fintype.linearIndependent_iff.mpr fun g hg s => by
        rw [Fintype.sum_sum_type] at hg
        rcases s with j | j
        · simpa [vSum, Pi.single_apply] using congrArg (fun w => (w j).re) hg
        · simpa [vSum, Pi.single_apply] using congrArg (fun w => (w j).im) hg)
      (fun w _ => by
        rw [hsum_eq w]; exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩))
          (Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)))
  have hrepr : ∀ (w : Fin k → ℂ) (s : Fin k ⊕ Fin k),
      bS.repr w s = Sum.elim (fun j => (w j).re) (fun j => (w j).im) s := fun w s => by
    let g : Fin k ⊕ Fin k → ℝ := Sum.elim (fun j => (w j).re) (fun j => (w j).im)
    have hw : w = ∑ t : Fin k ⊕ Fin k, g t • bS t := by
      rw [Fintype.sum_sum_type]; simpa [g, bS] using hsum_eq w
    conv_lhs => rw [hw]
    cases s <;> simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply, g]
  have hI : ∀ j : Fin k, f (Pi.single j Complex.I) = Complex.I • f (Pi.single j 1) := fun j => by
    rw [← map_smul]; congr 1; ext l; simp [Pi.single_apply]
  have hmat : LinearMap.toMatrix bS bS (f.restrictScalars ℝ) =
      Matrix.fromBlocks (B.map Complex.re) (-B.map Complex.im)
        (B.map Complex.im) (B.map Complex.re) := by
    ext (i | i) (j | j) <;> (
       rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hrepr]
       simp [bS, vSum, hI, B])
  rw [← LinearMap.det_toMatrix bS, hmat, det_cpx_r,
    LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin k))]

private lemma pfaff_det {k : ℕ} (u : Fin (2 * k) → Fin k → ℂ) :
    (∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
      ∏ j : Fin k, om0 (u (π ⟨2 * j.1, by omega⟩) j) (u (π ⟨2 * j.1 + 1, by omega⟩) j)) =
    (2 : ℝ) ^ k * Matrix.det (Matrix.of fun a b : Fin (2 * k) =>
      if b.1 % 2 = 0 then (u a ⟨b.1 / 2, by omega⟩).re
      else (u a ⟨b.1 / 2, by omega⟩).im) := by
  let R : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun a b =>
    if b.1 % 2 = 0 then (u a ⟨b.1 / 2, by omega⟩).re else (u a ⟨b.1 / 2, by omega⟩).im
  let flipIdx (ε : Fin k → Bool) (b : Fin (2 * k)) : Fin (2 * k) :=
    if ε ⟨b.1 / 2, by omega⟩ then ⟨2 * (b.1 / 2) + (1 - b.1 % 2), by omega⟩ else b
  have hterm : ∀ π : Equiv.Perm (Fin (2 * k)),
      (∏ j : Fin k, om0 (u (π ⟨2 * j.1, by omega⟩) j) (u (π ⟨2 * j.1 + 1, by omega⟩) j)) =
      ∑ ε : Fin k → Bool, (∏ j : Fin k, if ε j then (-1 : ℝ) else 1) *
        ∏ b : Fin (2 * k), R (π (flipIdx ε b)) b := fun π => by
    let g : Fin k → Bool → ℝ := fun j bl =>
      if bl then -((u (π ⟨2 * j.1, by omega⟩) j).im * (u (π ⟨2 * j.1 + 1, by omega⟩) j).re)
      else (u (π ⟨2 * j.1, by omega⟩) j).re * (u (π ⟨2 * j.1 + 1, by omega⟩) j).im
    have h1 : (∏ j : Fin k, om0 (u (π ⟨2 * j.1, by omega⟩) j) (u (π ⟨2 * j.1 + 1, by omega⟩) j)) =
        ∑ ε : Fin k → Bool, ∏ j : Fin k, g j (ε j) := by
      rw [← Fintype.prod_sum]; exact Finset.prod_congr rfl fun j _ => by
        rw [Fintype.sum_bool]; simp [om0, g, sub_eq_add_neg, add_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun ε _ => ?_
    let ep : Fin k × Bool ≃ Fin (2 * k) :=
      { toFun := fun p => ⟨2 * p.1.1 + if p.2 then 1 else 0, by
          rcases p with ⟨⟨_, hj⟩, _ | _⟩ <;> dsimp <;> omega⟩
        invFun := fun b => (⟨b.1 / 2, by omega⟩, (if b.1 % 2 = 1 then true else false))
        left_inv := fun ⟨j, bl⟩ => by
          have h0 : (2 * j.1) % 2 = 0 := by omega
          have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
          cases bl
          · apply Prod.ext; exact Fin.ext (by dsimp; omega); simp [h0]
          · apply Prod.ext; exact Fin.ext (by dsimp; omega); simp [h1]
        right_inv := fun b => Fin.ext (by
          dsimp; by_cases h : b.1 % 2 = 1 <;> simp [h] <;> omega) }
    rw [← Equiv.prod_comp ep, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool]
    have hj0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hj1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hm0 : (2 * j.1) % 2 = 0 := by omega
    have hm1 : (2 * j.1 + 1) % 2 = 1 := by omega
    have h2j0 : 2 * (2 * j.1 / 2) = 2 * j.1 := by omega
    have h2j1 : 2 * ((2 * j.1 + 1) / 2) = 2 * j.1 := by omega
    cases hε : ε j <;>
      simp only [ep, Equiv.coe_fn_mk, flipIdx, R, Matrix.of_apply, g,
        Bool.false_eq_true, ↓reduceIte, add_zero, hj0, hj1, hm0, hm1, h2j0, h2j1, hε,
        Nat.reduceEqDiff, Nat.sub_zero, Nat.sub_self, one_mul, neg_one_mul]; ring
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have heach : ∀ ε : Fin k → Bool, (∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
        ((∏ j : Fin k, if ε j then (-1 : ℝ) else 1) *
          ∏ b : Fin (2 * k), R (π (flipIdx ε b)) b)) = R.det := fun ε => by
    have hinv : Function.Involutive (flipIdx ε) := fun b => by
      dsimp only [flipIdx]
      cases h : ε ⟨b.1 / 2, by omega⟩
      · simp [h]
      · simp only [↓reduceIte]
        have hj : (⟨(2 * (b.1 / 2) + (1 - b.1 % 2)) / 2, by omega⟩ : Fin k) =
            ⟨b.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hj, h, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    let τ : Equiv.Perm (Fin (2 * k)) := hinv.toPerm (flipIdx ε)
    let stepP (n : ℕ) (hn : n < k) : Equiv.Perm (Fin (2 * k)) := if ε ⟨n, hn⟩ then
        Equiv.swap (⟨2 * n, by omega⟩ : Fin (2 * k)) ⟨2 * n + 1, by omega⟩ else 1
    let prefPerm : (n : ℕ) → n ≤ k → Equiv.Perm (Fin (2 * k)) := fun n =>
      Nat.rec (motive := fun m => m ≤ k → Equiv.Perm (Fin (2 * k)))
        (fun _ => 1) (fun m rec hm => stepP m hm * rec (Nat.le_of_succ_le hm)) n
    have hpref : ∀ (n : ℕ) (hn : n ≤ k), (Equiv.Perm.sign (prefPerm n hn) : ℝ) =
          (∏ i : Fin n, if ε ⟨i.1, by omega⟩ then (-1 : ℝ) else 1) ∧
        ∀ b : Fin (2 * k), prefPerm n hn b = if b.1 / 2 < n ∧ ε ⟨b.1 / 2, by omega⟩ = true then
            ⟨2 * (b.1 / 2) + (1 - b.1 % 2), by omega⟩ else b := by
      intro n; induction n with
      | zero => intro _; exact ⟨by simp [prefPerm], fun _ => by simp [prefPerm]⟩
      | succ n ih =>
        intro hn; obtain ⟨ihs, ihb⟩ := ih (Nat.le_of_succ_le hn)
        refine ⟨?_, fun b => ?_⟩
        · change (Equiv.Perm.sign (stepP n hn * prefPerm n (Nat.le_of_succ_le hn)) : ℝ) = _
          rw [map_mul, Units.val_mul, Int.cast_mul, ihs, Fin.prod_univ_castSucc]
          dsimp only [stepP]
          cases hε : ε ⟨n, hn⟩
          · simp [hε]
          · simp only [↓reduceIte, Fin.val_last, hε]
            rw [Equiv.Perm.sign_swap (fun h => by
              have := congrArg Fin.val h; dsimp at this; omega)]
            simp
        · change stepP n hn (prefPerm n (Nat.le_of_succ_le hn) b) = _
          rw [ihb b]; dsimp only [stepP]
          by_cases hlt : b.1 / 2 < n
          · have hlt' : b.1 / 2 < n + 1 := by omega
            cases hε : ε ⟨b.1 / 2, by omega⟩ <;> simp only [hlt, hlt', and_self, ↓reduceIte]
            · cases hεn : ε ⟨n, hn⟩
              · simp
              · simp only [↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => by
                    have hv := congrArg Fin.val h
                    simp only [Bool.false_eq_true, and_false, ↓reduceIte] at hv; omega)
                  (fun h => by
                    have hv := congrArg Fin.val h
                    simp only [Bool.false_eq_true, and_false, ↓reduceIte] at hv; omega)
            · cases hεn : ε ⟨n, hn⟩
              · simp
              · simp only [↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have hv := congrArg Fin.val h; simp only at hv; omega)
                  (fun h => by have hv := congrArg Fin.val h; simp only at hv; omega)
          · simp only [hlt, false_and, ↓reduceIte]
            by_cases heq : b.1 / 2 = n
            · have hlt' : b.1 / 2 < n + 1 := by omega
              have hje : (⟨b.1 / 2, by omega⟩ : Fin k) = ⟨n, hn⟩ := Fin.ext heq
              simp only [hlt', true_and, hje]
              cases hε : ε ⟨n, hn⟩
              · simp
              · simp only [↓reduceIte]
                by_cases hm : b.1 % 2 = 0
                · rw [show b = ⟨2 * n, by omega⟩ from Fin.ext (by dsimp; omega),
                    Equiv.swap_apply_left]; exact Fin.ext (by dsimp; omega)
                · rw [show b = ⟨2 * n + 1, by omega⟩ from Fin.ext (by dsimp; omega),
                    Equiv.swap_apply_right]; exact Fin.ext (by dsimp; omega)
            · have hlt' : ¬ b.1 / 2 < n + 1 := by omega
              simp only [hlt', false_and, ↓reduceIte]
              cases hεn : ε ⟨n, hn⟩
              · simp
              · simp only [↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have hv := congrArg Fin.val h; simp only at hv; omega)
                  (fun h => by have hv := congrArg Fin.val h; simp only at hv; omega)
    have hτ_eq : τ = prefPerm k le_rfl := by
      ext b; rw [(hpref k le_rfl).2 b]
      have hlt : b.1 / 2 < k := by omega
      simp [τ, flipIdx, hlt]
    have hτ_sign : (Equiv.Perm.sign τ : ℝ) = ∏ j : Fin k, if ε j then (-1 : ℝ) else 1 := by
      rw [hτ_eq, (hpref k le_rfl).1]
    rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹), Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hsign : (Equiv.Perm.sign (π * τ⁻¹) : ℝ) * (Equiv.Perm.sign τ : ℝ) =
        (Equiv.Perm.sign π : ℝ) := by
      have hs : Equiv.Perm.sign (π * τ⁻¹) * Equiv.Perm.sign τ = Equiv.Perm.sign π := by
        rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      have hsc : ((Equiv.Perm.sign (π * τ⁻¹) * Equiv.Perm.sign τ : ℤˣ) : ℤ) =
          (Equiv.Perm.sign π : ℤ) := congrArg Units.val hs
      exact_mod_cast hsc
    have hfb : ∀ b, (π * τ⁻¹) (flipIdx ε b) = π b := fun b => by
      change π (τ.symm (τ b)) = π b; rw [Equiv.symm_apply_apply]
    simp only [Equiv.coe_mulRight, hfb, ← hτ_sign, ← mul_assoc, hsign,
      Units.smul_def, zsmul_eq_mul]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl

private lemma blk_rdet {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.det (Matrix.of fun a b : Fin (2 * k) => if b.1 % 2 = 0 then
        (((if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
          A ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩)).re
      else
        (((if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
          A ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩)).im) = Complex.normSq A.det := by
  let bR := stdCpxRealModuleBasis k
  let fC : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.toLin' Aᵀ
  have hrepr : ∀ (w : Fin k → ℂ) (b : Fin (2 * k)),
      bR.repr w b = if b.1 % 2 = 0 then (w ⟨b.1 / 2, by omega⟩).re
        else (w ⟨b.1 / 2, by omega⟩).im := fun w b => by
    let g : Fin (2 * k) → ℝ := fun c =>
      if c.1 % 2 = 0 then (w ⟨c.1 / 2, by omega⟩).re else (w ⟨c.1 / 2, by omega⟩).im
    have hw : w = ∑ c : Fin (2 * k), g c • bR c := by
      simpa [g, bR, stdCpxRealModuleBasis] using stdCpxRealBasis_sum_eq w
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, g]
    simp
  have hfa : ∀ (a : Fin (2 * k)) (j : Fin k), fC (bR a) j =
      (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) * A ⟨a.1 / 2, by omega⟩ j := fun a j => by
    simp only [fC, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      bR, stdCpxRealModuleBasis, Module.Basis.coe_mk]
    rw [Finset.sum_eq_single ⟨a.1 / 2, by omega⟩
      (fun l _ hl => by simp [cpxRBas, hl.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [cpxRBas, mul_comm]
  have hRT : (LinearMap.toMatrix bR bR (fC.restrictScalars ℝ))ᵀ =
      Matrix.of (fun a b : Fin (2 * k) => if b.1 % 2 = 0 then
          (((if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
            A ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩)).re
        else
          (((if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
            A ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩)).im) := by
    ext a b
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars,
      hrepr, hfa, Matrix.of_apply]
  rw [← hRT, Matrix.det_transpose, LinearMap.det_toMatrix,
    cpx_rdet, LinearMap.det_toLin', Matrix.det_transpose]

private lemma ex_minor {k : ℕ}
    (L : (Fin k → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (hLinj : Function.Injective L) :
    ∃ f : Fin k → Fin 4,
      Matrix.det (Matrix.of fun i j : Fin k => L (Pi.single i 1) (f j)) ≠ 0 := by
  let row : Fin k → (Fin 4 → ℂ) := fun i => L (Pi.single i 1)
  have hli_row : LinearIndependent ℂ row := Fintype.linearIndependent_iff.mpr fun g hg i => by
      have h0 : L (∑ j : Fin k, g j • Pi.single j 1) = 0 := by
        simpa [map_sum, map_smul, row] using hg
      simpa [Pi.single_apply] using congrFun (hLinj (h0.trans L.map_zero.symm)) i
  let col : Fin 4 → (Fin k → ℂ) := fun m i => row i m
  have hspan : Submodule.span ℂ (Set.range col) = ⊤ := by
    by_contra hne
    let S := Submodule.span ℂ (Set.range col)
    have hlt : Module.finrank ℂ S < k := by
      simpa using (Submodule.finrank_lt hne : Module.finrank ℂ S < Module.finrank ℂ (Fin k → ℂ))
    let T : (Fin k → ℂ) →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
      { toFun := fun c =>
          { toFun := fun y => ∑ i : Fin k, c i * y.1 i
            map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring }
        map_add' := fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by
          ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      have hall : ∑ i : Fin k, c i • row i = 0 := by
        ext m
        simpa [T, col] using LinearMap.congr_fun hc ⟨col m, Submodule.subset_span ⟨m, rfl⟩⟩
      ext i; exact Fintype.linearIndependent_iff.mp hli_row c hall i
    have hle : k ≤ Module.finrank ℂ (S →ₗ[ℂ] ℂ) := by
      simpa using LinearMap.finrank_le_finrank_of_injective hTinj
    have hdual : Module.finrank ℂ (S →ₗ[ℂ] ℂ) = Module.finrank ℂ S :=
      LinearEquiv.finrank_eq (Module.Basis.toDualEquiv (Module.finBasis ℂ S)).symm
    omega
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℂ (Set.range col)
  rw [hspan] at hBspan
  have hfinB : B.Finite := (Set.finite_range col).subset hBsub
  let _ : Fintype B := hfinB.fintype
  have hcardB : Fintype.card B = k := by
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : B → Fin k → ℂ)) := by
      rw [Subtype.range_coe]; exact hBspan.ge
    simpa using (Module.finrank_eq_card_basis (Module.Basis.mk hBli hsp)).symm
  let eB : Fin k ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardB])
  let f : Fin k → Fin 4 := fun j => Classical.choose (hBsub (eB j).2)
  have hf : ∀ j, col (f j) = (eB j).1 := fun j => Classical.choose_spec (hBsub (eB j).2)
  refine ⟨f, ?_⟩
  have hli_f : LinearIndependent ℂ (fun j : Fin k => col (f j)) := by
    rw [show (fun j : Fin k => col (f j)) = Subtype.val ∘ eB from funext hf]
    exact hBli.comp eB eB.injective
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => L (Pi.single i 1) (f j)
  have hinjM : Function.Injective (Matrix.toLin' M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hsum : ∑ j : Fin k, c j • col (f j) = 0 := by
      ext i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, col, row, mul_comm] using
        congrFun hc i
    ext j; exact Fintype.linearIndependent_iff.mp hli_f c hsum j
  have hbijM : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinjM, (LinearMap.injective_iff_surjective.mp hinjM)⟩
  have hdet_eq : LinearMap.det (Matrix.toLin' M) = M.det := LinearMap.det_toLin' M
  rw [← hdet_eq]; exact (LinearEquiv.ofBijective _ hbijM).isUnit_det'.ne_zero

private lemma wirt_pos {k : ℕ}
    (L : (Fin k → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (hLinj : Function.Injective L) :
    0 < wirtForm k (fun a => L (cpxRBas k a)) := by
  let v : Fin (2 * k) → (Fin 4 → ℂ) := fun a => L (cpxRBas k a)
  change 0 < ∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
    ∏ j : Fin k, ∑ m : Fin 4, wgtM m * om0 (v (π ⟨2 * j.1, by omega⟩) m)
      (v (π ⟨2 * j.1 + 1, by omega⟩) m)
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin k → Fin 4, (∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
        ∏ j : Fin k, wgtM (f j) *
          om0 (v (π ⟨2 * j.1, by omega⟩) (f j)) (v (π ⟨2 * j.1 + 1, by omega⟩) (f j))) =
      (2 : ℝ) ^ k * (∏ j : Fin k, wgtM (f j)) *
        Complex.normSq (Matrix.det (Matrix.of fun i j : Fin k => L (Pi.single i 1) (f j))) := by
    intro f
    have hv_eq : ∀ (a : Fin (2 * k)) (j : Fin k),
        v a (f j) = (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
          L (Pi.single ⟨a.1 / 2, by omega⟩ 1) (f j) := fun a j => by
      have hs : cpxRBas k a =
          (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) • Pi.single ⟨a.1 / 2, by omega⟩ 1 := by
        ext l; simp [cpxRBas, Pi.single_apply]
      dsimp only [v]; rw [hs, map_smul]; rfl
    calc (∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
          ∏ j : Fin k, wgtM (f j) *
            om0 (v (π ⟨2 * j.1, by omega⟩) (f j)) (v (π ⟨2 * j.1 + 1, by omega⟩) (f j)))
        = (∏ j : Fin k, wgtM (f j)) * ∑ π : Equiv.Perm (Fin (2 * k)), (Equiv.Perm.sign π : ℝ) *
              ∏ j : Fin k, om0 (v (π ⟨2 * j.1, by omega⟩) (f j))
                (v (π ⟨2 * j.1 + 1, by omega⟩) (f j)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
              rw [Finset.prod_mul_distrib]; ring
      _ = (∏ j : Fin k, wgtM (f j)) * ((2 : ℝ) ^ k *
            Complex.normSq (Matrix.det (Matrix.of fun i j : Fin k =>
              L (Pi.single i 1) (f j)))) := by
            rw [pfaff_det (fun a j => v a (f j))]
            simp_rw [hv_eq]
            congr 2
            exact blk_rdet (Matrix.of fun i j : Fin k => L (Pi.single i 1) (f j))
      _ = _ := by ring
  simp_rw [hterm]
  obtain ⟨f₀, hf₀⟩ := ex_minor L hLinj
  refine Finset.sum_pos' (fun f _ => mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => (wgtM_pos (f j)).le)) (Complex.normSq_nonneg _))
    ⟨f₀, Finset.mem_univ f₀, mul_pos (mul_pos (by positivity)
      (Finset.prod_pos fun j _ => wgtM_pos (f₀ j))) (Complex.normSq_pos.mpr hf₀)⟩

private def matG : Matrix (Fin 8) (Fin 8) SpL := fun r j =>
  let i : Fin 4 := ⟨r.1 / 2, by omega⟩
  if r.1 % 2 = 0 then
    if j.1 < 4 then (if j.1 = 0 then 1 else 4 * (qRootL i) ^ j.1) else 0
  else
    if j.1 < 4 then 0 else (if j.1 - 4 = 0 then 1 else 4 * (qRootL i) ^ (j.1 - 4))

private lemma matG_val (r j : Fin 8) : (matG r j : ℂ) =
      let i : Fin 4 := ⟨r.1 / 2, by omega⟩
      if r.1 % 2 = 0 then
        if h : j.1 < 4 then oBas (qRt i) ⟨j.1, h⟩ else 0
      else
        if j.1 < 4 then 0 else oBas (qRt i) ⟨j.1 - 4, by omega⟩ := by
  dsimp only [matG]
  by_cases hr : r.1 % 2 = 0 <;>
    (fin_cases j <;> simp [hr, oBas, qRootL, show ((4 : SpL) : ℂ) = 4 from rfl])

private def liftPerm8 (σ : Equiv.Perm (Fin 4)) (r : Fin 8) : Fin 8 :=
  ⟨2 * (σ ⟨r.1 / 2, by omega⟩).1 + r.1 % 2, by have := (σ ⟨r.1 / 2, by omega⟩).2; omega⟩

private lemma liftPerm8_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (liftPerm8 σ) := fun r₁ r₂ h => by
  have hv := congrArg Fin.val h; dsimp [liftPerm8] at hv
  have hmod : r₁.1 % 2 = r₂.1 % 2 := by omega
  have hdiv : (σ ⟨r₁.1 / 2, by omega⟩).1 = (σ ⟨r₂.1 / 2, by omega⟩).1 := by omega
  have hi : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val (σ.injective (Fin.ext hdiv))
  exact Fin.ext (by omega)

private lemma matG_gal (σ : Equiv.Perm (Fin 4)) (τ : SpL ≃ₐ[ℚ] SpL)
    (hτ : ∀ i : Fin 4, (τ (qRootL i) : ℂ) = qRt (σ i)) (r j : Fin 8) :
    τ (matG r j) = matG (liftPerm8 σ r) j := by
  apply Subtype.ext
  have hj : (⟨(liftPerm8 σ r).1 / 2, by omega⟩ : Fin 4) = σ ⟨r.1 / 2, by omega⟩ :=
    Fin.ext (by dsimp [liftPerm8]; omega)
  have hmod : (liftPerm8 σ r).1 % 2 = r.1 % 2 := by dsimp [liftPerm8]; omega
  dsimp only [matG]; simp only [hj, hmod]
  have h4 : ((τ 4 : SpL) : ℂ) = 4 := by rw [map_ofNat]; rfl
  by_cases hr : r.1 % 2 = 0 <;> by_cases hlt : j.1 < 4 <;> simp only [hr, hlt, ↓reduceIte]
  · have hrt : ((τ (qRootL ⟨r.1 / 2, by omega⟩) : SpL) : ℂ) = qRt (σ ⟨r.1 / 2, by omega⟩) :=
      hτ ⟨r.1 / 2, by omega⟩
    by_cases hj0 : j.1 = 0 <;> simp only [hj0, ↓reduceIte, map_one, map_mul, map_pow]
    change ((τ 4 : SpL) : ℂ) * ((τ (qRootL ⟨r.1 / 2, by omega⟩) : SpL) : ℂ) ^ j.1 =
        4 * (qRt (σ ⟨r.1 / 2, by omega⟩)) ^ j.1
    rw [h4, hrt]
  · simp
  · simp
  · have hrt : ((τ (qRootL ⟨r.1 / 2, by omega⟩) : SpL) : ℂ) = qRt (σ ⟨r.1 / 2, by omega⟩) :=
      hτ ⟨r.1 / 2, by omega⟩
    by_cases hj4 : j.1 - 4 = 0 <;> simp only [hj4, ↓reduceIte, map_one, map_mul, map_pow]
    change ((τ 4 : SpL) : ℂ) * ((τ (qRootL ⟨r.1 / 2, by omega⟩) : SpL) : ℂ) ^ (j.1 - 4) =
        4 * (qRt (σ ⟨r.1 / 2, by omega⟩)) ^ (j.1 - 4)
    rw [h4, hrt]

private lemma matG_isUnit : IsUnit (matG.map (algebraMap SpL ℂ)) := by
  obtain ⟨u, hu⟩ := oBasisMat_isUnit
  let uinv : Matrix (Fin 4) (Fin 4) ℂ := ↑u⁻¹
  have hmul : oBasM * uinv = 1 := by rw [← hu, Units.mul_inv]
  let Ginv : Matrix (Fin 8) (Fin 8) ℂ := fun j r =>
    let i : Fin 4 := ⟨r.1 / 2, by omega⟩
    if r.1 % 2 = 0 then
      if h : j.1 < 4 then uinv ⟨j.1, h⟩ i else 0
    else
      if j.1 < 4 then 0 else uinv ⟨j.1 - 4, by omega⟩ i
  have hprod : matG.map (algebraMap SpL ℂ) * Ginv = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hval : ∀ j, (algebraMap SpL ℂ) (matG r₁ j) = (matG r₁ j : ℂ) := fun _ => rfl
    simp_rw [hval, matG_val, Ginv]
    by_cases h1 : r₁.1 % 2 = 0 <;> by_cases h2 : r₂.1 % 2 = 0
    · simp only [h1, h2, ↓reduceIte]
      have hsum : (∑ j : Fin 8,
          (if h : j.1 < 4 then oBas (qRt ⟨r₁.1 / 2, by omega⟩) ⟨j.1, h⟩ else 0) *
          (if h : j.1 < 4 then uinv ⟨j.1, h⟩ ⟨r₂.1 / 2, by omega⟩ else 0)) =
          ∑ l : Fin 4, oBasM ⟨r₁.1 / 2, by omega⟩ l * uinv l ⟨r₂.1 / 2, by omega⟩ := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp [oBasM]
      rw [hsum]
      have hc := congrFun (congrFun hmul ⟨r₁.1 / 2, by omega⟩) ⟨r₂.1 / 2, by omega⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hc
      rw [hc]; by_cases hd : r₁.1 / 2 = r₂.1 / 2 <;> simp [hd, Fin.ext_iff] <;> omega
    · simp only [h1, h2, ↓reduceIte, if_neg (show r₁ ≠ r₂ from fun h => h2 (h ▸ h1))]
      exact Finset.sum_eq_zero fun j _ => by by_cases hj : j.1 < 4 <;> simp [hj]
    · simp only [h1, h2, ↓reduceIte, if_neg (show r₁ ≠ r₂ from fun h => h1 (h ▸ h2))]
      exact Finset.sum_eq_zero fun j _ => by by_cases hj : j.1 < 4 <;> simp [hj]
    · simp only [h1, h2, ↓reduceIte]
      have hsum : (∑ j : Fin 8,
          (if j.1 < 4 then 0 else oBas (qRt ⟨r₁.1 / 2, by omega⟩) ⟨j.1 - 4, by omega⟩) *
          (if j.1 < 4 then 0 else uinv ⟨j.1 - 4, by omega⟩ ⟨r₂.1 / 2, by omega⟩)) =
          ∑ l : Fin 4, oBasM ⟨r₁.1 / 2, by omega⟩ l * uinv l ⟨r₂.1 / 2, by omega⟩ := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_four]; simp [oBasM]
      rw [hsum]
      have hc := congrFun (congrFun hmul ⟨r₁.1 / 2, by omega⟩) ⟨r₂.1 / 2, by omega⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hc
      rw [hc]; by_cases hd : r₁.1 / 2 = r₂.1 / 2 <;> simp [hd, Fin.ext_iff] <;> omega
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one Ginv.det (by rw [← Matrix.det_mul, hprod, Matrix.det_one]))

private def matP : Matrix (Fin 8) (Fin 8) ℂ := fun l r => match l.1, r.1 with
  | 0, 0 => (lam1 : ℂ) * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹)
  | 0, 1 => (r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹
  | 4, 0 => (lam1 : ℂ) * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹)
  | 4, 1 => (r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹
  | 1, 2 => (lam2 : ℂ) * ((r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹)
  | 1, 3 => (r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹
  | 5, 2 => (lam2 : ℂ) * ((r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹)
  | 5, 3 => (r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹
  | 2, 4 => (az : ℂ)
  | 3, 5 => 1
  | 6, 6 => (az : ℂ)
  | 7, 7 => 1
  | _, _ => 0

private lemma matP_b00 : matP 0 0 = (lam1 : ℂ) * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) := rfl
private lemma matP_b01 : matP 0 1 = (r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹ := rfl
private lemma matP_b40 : matP 4 0 = (lam1 : ℂ) * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹) := rfl
private lemma matP_b41 : matP 4 1 = (r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹ := rfl
private lemma matP_b12 : matP 1 2 = (lam2 : ℂ) * ((r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹) := rfl
private lemma matP_b13 : matP 1 3 = (r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹ := rfl
private lemma matP_b52 : matP 5 2 = (lam2 : ℂ) * ((r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹) := rfl
private lemma matP_b53 : matP 5 3 = (r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹ := rfl
private lemma matP_zero_of {l r : Fin 8}
    (h : (l, r) ∉ ({(0, 0), (0, 1), (4, 0), (4, 1), (1, 2), (1, 3), (5, 2), (5, 3),
      (2, 4), (3, 5), (6, 6), (7, 7)} : Finset (Fin 8 × Fin 8))) : matP l r = 0 := by
  fin_cases l <;> fin_cases r <;> first | rfl | (exfalso; exact h (by simp))

private lemma evalAR_single (x : ℝ) (j : Fin 8) :
    evalAR x (Pi.single j 1) = if h : j.1 < 4 then oBasR x ⟨j.1, h⟩ else 0 := by
  simp only [evalAR]
  by_cases h : j.1 < 4
  · rw [dif_pos h, Finset.sum_eq_single ⟨j.1, h⟩
      (fun l _ hl => by simp [Fin.ext_iff, Fin.val_ne_of_ne hl])
      (fun g => absurd (Finset.mem_univ _) g)]
    simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun l _ => by
      simp [show (⟨l.1, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)]

private lemma evalBR_single (x : ℝ) (j : Fin 8) :
    evalBR x (Pi.single j 1) = if j.1 < 4 then 0 else oBasR x ⟨j.1 - 4, by omega⟩ := by
  simp only [evalBR]
  by_cases h : j.1 < 4
  · rw [if_pos h]
    exact Finset.sum_eq_zero fun l _ => by
      simp [show (⟨l.1 + 4, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)]
  · rw [if_neg h, Finset.sum_eq_single ⟨j.1 - 4, by omega⟩
      (fun l _ hl => by
        have hne : l.1 ≠ j.1 - 4 := Fin.val_ne_of_ne hl
        simp [show (⟨l.1 + 4, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)])
      (fun g => absurd (Finset.mem_univ _) g)]
    have he : (⟨j.1 - 4 + 4, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
    simp [he]

private lemma dzForm_phiLin_single (l j : Fin 8) :
    dzForm l (pLin (Pi.single j 1)) = ∑ r : Fin 8, matP l r * (matG r j : ℂ) := by
  have heA : ∀ i : Fin 4, evalA i (fun k => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) k : ℂ)) =
      (matG ⟨2 * i.1, by omega⟩ j : ℂ) := fun i => by
    rw [matG_val]
    have hd : (⟨(2 * i.1) / 2, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
    have hm : (2 * i.1) % 2 = 0 := by omega
    simp only [hd, hm, ↓reduceIte, evalA]
    by_cases h : j.1 < 4
    · rw [dif_pos h, Finset.sum_eq_single ⟨j.1, h⟩
        (fun l _ hl => by simp [Fin.ext_iff, Fin.val_ne_of_ne hl])
        (fun g => absurd (Finset.mem_univ _) g)]; simp
    · rw [dif_neg h]; exact Finset.sum_eq_zero fun l _ => by
        simp [show (⟨l.1, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)]
  have heB : ∀ i : Fin 4, evalB i (fun k => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) k : ℂ)) =
      (matG ⟨2 * i.1 + 1, by omega⟩ j : ℂ) := fun i => by
    rw [matG_val]
    have hd : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
    have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    simp only [hd, hm, ↓reduceIte, evalB]
    by_cases h : j.1 < 4
    · rw [if_pos h]; exact Finset.sum_eq_zero fun l _ => by
        simp [show (⟨l.1 + 4, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)]
    · rw [if_neg h, Finset.sum_eq_single ⟨j.1 - 4, by omega⟩
        (fun l _ hl => by
          have hne : l.1 ≠ j.1 - 4 := Fin.val_ne_of_ne hl
          simp [show (⟨l.1 + 4, by omega⟩ : Fin 8) ≠ j from Fin.ne_of_val_ne (by dsimp; omega)])
        (fun g => absurd (Finset.mem_univ _) g)]
      have he : (⟨j.1 - 4 + 4, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
      simp [he]
  have hob3 : ∀ t : Fin 4, conj (oBas (qRt 2) t) = oBas (qRt 3) t := fun t => by
    fin_cases t <;> simp [oBas, qRt, map_ofNat]
  rw [Fin.sum_univ_eight]
  fin_cases l
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show (0 : ℕ) < 4 by omega,
      ↓reduceDIte, pLin, matP, zero_mul, add_zero, matG_val, evalAR_single, evalBR_single]
    by_cases h : j.1 < 4 <;> (apply Complex.ext <;> (simp [h, qRt, oBasis_ofReal]; try ring))
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show (1 : ℕ) < 4 by omega,
      ↓reduceDIte, pLin, matP, zero_mul, add_zero, zero_add, matG_val, evalAR_single,
      evalBR_single]
    by_cases h : j.1 < 4 <;> (apply Complex.ext <;> (simp [h, qRt, oBasis_ofReal]; try ring))
  · simp [dzForm, pLin, matP, heA 2]
  · simp [dzForm, pLin, matP, heB 2]
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show ¬(4 : ℕ) < 4 by omega,
      ↓reduceDIte, pLin, matP, zero_mul, add_zero, matG_val, evalAR_single, evalBR_single]
    by_cases h : j.1 < 4 <;> (apply Complex.ext <;> (simp [h, qRt, oBasis_ofReal]; try ring))
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show ¬(5 : ℕ) < 4 by omega,
      ↓reduceDIte, pLin, matP, zero_mul, add_zero, zero_add, matG_val, evalAR_single,
      evalBR_single]
    by_cases h : j.1 < 4 <;> (apply Complex.ext <;> (simp [h, qRt, oBasis_ofReal]; try ring))
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show ¬(6 : ℕ) < 4 by omega,
      ↓reduceDIte, show (⟨6 - 4, _⟩ : Fin 4) = 2 from rfl, pLin, map_mul, Complex.conj_ofReal,
      heA 2, matP, zero_mul, add_zero, zero_add, matG_val]
    by_cases h : j.1 < 4 <;> simp [h, hob3]
  · simp only [Fin.isValue, dzForm, LinearMap.coe_mk, AddHom.coe_mk, show ¬(7 : ℕ) < 4 by omega,
      ↓reduceDIte, show (⟨7 - 4, _⟩ : Fin 4) = 3 from rfl, pLin, heB 2, matP, zero_mul,
      zero_add, matG_val]
    by_cases h : j.1 < 4 <;> simp [h, hob3]

private def galT {m : ℕ} (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ)
    (r : Fin m → Fin 8) : SpL :=
  ∑ t : {t : Fin m → Fin 8 // StrictMono t},
    (wt t : SpL) * Matrix.det (Matrix.of fun a b : Fin m => matG (r b) (t.1 a))

private lemma galTensor_perm {m : ℕ} (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ)
    (r : Fin m → Fin 8) (π : Equiv.Perm (Fin m)) :
    galT wt (r ∘ π) = (Equiv.Perm.sign π : SpL) * galT wt r := by
  simp only [galT, Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  let M : Matrix (Fin m) (Fin m) SpL := Matrix.of fun b a => matG (r b) (t.1 a)
  have hdet : (Matrix.of fun a b : Fin m => matG (r (π b)) (t.1 a)).det =
      (Equiv.Perm.sign π : SpL) * (Matrix.of fun a b : Fin m => matG (r b) (t.1 a)).det := by
    have h1 := Matrix.det_permute π M
    have h2 : (M.submatrix π id)ᵀ = Matrix.of fun a b : Fin m => matG (r (π b)) (t.1 a) := rfl
    have h3 : Mᵀ = Matrix.of fun a b : Fin m => matG (r b) (t.1 a) := rfl
    rw [← h2, ← h3, Matrix.det_transpose, Matrix.det_transpose, h1]
  rw [hdet]; ring

private lemma galTensor_eq_zero_of_not_injective {m : ℕ}
    (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ)
    {r : Fin m → Fin 8} (hn : ¬ Function.Injective r) : galT wt r = 0 := by
  simp only [Function.Injective] at hn; push Not at hn
  obtain ⟨b₁, b₂, heq, hne⟩ := hn
  refine Finset.sum_eq_zero fun t _ => ?_
  have hd : (Matrix.of fun a b : Fin m => matG (r b) (t.1 a)).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun _ => by simp [heq])
  rw [hd, mul_zero]

private lemma galTensor_aut {m : ℕ} (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ)
    (σ : Equiv.Perm (Fin 4)) (τ : SpL ≃ₐ[ℚ] SpL)
    (hτ : ∀ i : Fin 4, (τ (qRootL i) : ℂ) = qRt (σ i)) (r : Fin m → Fin 8) :
    τ (galT wt r) = galT wt (liftPerm8 σ ∘ r) := by
  simp only [galT, map_sum, map_mul, map_ratCast, Function.comp_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine (τ.toRingHom.map_det (Matrix.of fun a b : Fin m => matG (r b) (t.1 a))).trans ?_
  congr 1; ext a b; simp [matG_gal σ τ hτ (r b) (t.1 a)]

private lemma det_col_sum_expand {m : ℕ} (A : Fin m → Fin 8 → ℂ) (B : Fin 8 → Fin m → ℂ) :
    (Matrix.of fun a b : Fin m => ∑ r : Fin 8, A b r * B r a).det =
      ∑ r : Fin m → Fin 8, (∏ b : Fin m, A b (r b)) *
        (Matrix.of fun a b : Fin m => B (r b) a).det := by
  rw [Matrix.det_apply]; simp only [Matrix.of_apply]
  have hstep : ∀ π : Equiv.Perm (Fin m),
      Equiv.Perm.sign π • (∏ b : Fin m, ∑ r : Fin 8, A b r * B r (π b)) =
      ∑ r : Fin m → Fin 8, (∏ b : Fin m, A b (r b)) *
        (Equiv.Perm.sign π • ∏ b : Fin m, B (r b) (π b)) := fun π => by
    rw [Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]; ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Matrix.det_apply]; rfl

private lemma splitL_coe_galTensor {m : ℕ} (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ)
    (r : Fin m → Fin 8) :
    (galT wt r : ℂ) = ∑ t : {t : Fin m → Fin 8 // StrictMono t},
      (wt t : ℂ) * (Matrix.of fun a b : Fin m => (matG (r b) (t.1 a) : ℂ)).det := by
  change SpL.val (galT wt r) = _
  simp only [galT, map_sum, map_mul, map_ratCast]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact RingHom.map_det SpL.val.toRingHom (Matrix.of fun a b : Fin m => matG (r b) (t.1 a))

private lemma pq_galT {m : ℕ} (wt : {t : Fin m → Fin 8 // StrictMono t} → ℚ) (s : Fin m → Fin 8) :
    (∑ t : {t : Fin m → Fin 8 // StrictMono t},
      (wt t : ℂ) * pqF s (fun a => pLin (Pi.single (t.1 a) 1))) =
    ∑ r : Fin m → Fin 8, (∏ b : Fin m, matP (s b) (r b)) * (galT wt r : ℂ) := by
  simp only [pqF, dzForm_phiLin_single]
  simp_rw [det_col_sum_expand (fun b r => matP (s b) r), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [splitL_coe_galTensor, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma tq_zero {F : Subfield ℂ} {r : ℝ} (hr : 0 < r)
    (htr : ¬ IsAlgebraic F (r : ℂ)) (hI : Complex.I ∈ F)
    {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) (sgn : Bool)
    (heq : ((r : ℂ) + (if sgn then 1 else -1) * Complex.I * (r : ℂ)⁻¹) * a +
           ((r : ℂ) - (if sgn then 1 else -1) * Complex.I * (r : ℂ)⁻¹) * b = 0) :
    a = 0 ∧ b = 0 := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set ε : ℂ := if sgn then 1 else -1
  have hεF : ε ∈ F := by dsimp [ε]; cases sgn <;> simp [F.one_mem, F.neg_mem]
  have hε0 : ε ≠ 0 := by dsimp [ε]; cases sgn <;> norm_num
  have hpoly : (a + b) * (r : ℂ) ^ 2 + ε * Complex.I * (a - b) = 0 := by
    have hmul := congrArg ((r : ℂ) * ·) heq
    have hri : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr0
    simp only [mul_zero] at hmul
    linear_combination hmul - ε * Complex.I * (a - b) * hri
  let c₂ : F := ⟨a + b, F.add_mem ha hb⟩
  let c₀ : F := ⟨ε * Complex.I * (a - b), F.mul_mem (F.mul_mem hεF hI) (F.sub_mem ha hb)⟩
  let P : F[X] := C c₂ * X ^ 2 + C c₀
  have hP0 : P = 0 := by
    by_contra hne
    refine htr ⟨P, hne, ?_⟩
    have : Polynomial.aeval (r : ℂ) P = (c₂ : ℂ) * (r : ℂ) ^ 2 + (c₀ : ℂ) := by simp [P]; rfl
    rw [this]; exact hpoly
  have hsum : a + b = 0 := by
    simpa [P, c₂, coeff_X_pow] using congrArg (fun q => (q.coeff 2 : ℂ)) hP0
  have hdiff0 : ε * Complex.I * (a - b) = 0 := by
    simpa [P, c₀, coeff_X_pow] using congrArg (fun q => (q.coeff 0 : ℂ)) hP0
  have hdiff : a - b = 0 :=
    (mul_eq_zero.mp hdiff0).resolve_left (mul_ne_zero hε0 Complex.I_ne_zero)
  exact ⟨by linear_combination (1 / 2 : ℂ) * (hsum + hdiff),
    by linear_combination (1 / 2 : ℂ) * (hsum - hdiff)⟩

private lemma lam1_mem_F1 : (lam1 : ℂ) ∈ FieldF1 := by
  change ((rho1 ^ 15 : ℝ) : ℂ) ∈ FieldF1
  push_cast
  exact FieldF1.pow_mem (splitL_subset_F1 (qRootL 0).2) 15

private lemma lam2_mem_F1 : (lam2 : ℂ) ∈ FieldF1 := by
  change ((rho2 ^ 15 : ℝ) : ℂ) ∈ FieldF1
  push_cast
  exact FieldF1.pow_mem (splitL_subset_F1 (qRootL 1).2) 15

private lemma matP_block0_eq {a b : ℂ} (ha : a ∈ FieldF1) (hb : b ∈ FieldF1) (s0 : Bool)
    (h : matP (if s0 then 0 else 4) 0 * a + matP (if s0 then 0 else 4) 1 * b = 0) :
    a = 0 ∧ b = 0 := by
  have h' : ((r1 : ℂ) + (if s0 then 1 else -1) * Complex.I * (r1 : ℂ)⁻¹) * ((lam1 : ℂ) * a) +
      ((r1 : ℂ) - (if s0 then 1 else -1) * Complex.I * (r1 : ℂ)⁻¹) * b = 0 := by
    cases s0
    · simp only [↓reduceIte, Bool.false_eq_true, matP_b40, matP_b41] at h ⊢; linear_combination h
    · simp only [↓reduceIte, matP_b00, matP_b01] at h ⊢; linear_combination h
  obtain ⟨h1, h2⟩ := tq_zero r1_pos r1_trans I_mem_F1 (FieldF1.mul_mem lam1_mem_F1 ha) hb s0 h'
  exact ⟨(mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr lam1_pos.ne'), h2⟩

private lemma matP_block1_eq {a b : ℂ} (ha : a ∈ FieldF2) (hb : b ∈ FieldF2) (s1 : Bool)
    (h : matP (if s1 then 1 else 5) 2 * a + matP (if s1 then 1 else 5) 3 * b = 0) :
    a = 0 ∧ b = 0 := by
  have h' : ((r2 : ℂ) + (if s1 then 1 else -1) * Complex.I * (r2 : ℂ)⁻¹) * ((lam2 : ℂ) * a) +
      ((r2 : ℂ) - (if s1 then 1 else -1) * Complex.I * (r2 : ℂ)⁻¹) * b = 0 := by
    cases s1
    · simp only [↓reduceIte, Bool.false_eq_true, matP_b52, matP_b53] at h ⊢; linear_combination h
    · simp only [↓reduceIte, matP_b12, matP_b13] at h ⊢; linear_combination h
  obtain ⟨h1, h2⟩ := tq_zero r2_pos r2_trans (F1_subset_F2 I_mem_F1)
    (FieldF2.mul_mem (F1_subset_F2 lam2_mem_F1) ha) hb s1 h'
  exact ⟨(mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr lam2_ne_zero), h2⟩

private lemma matP_0_mem_F2 (s0 : Bool) (c : Fin 8) (hc : c = 0 ∨ c = 1) :
    matP (if s0 then 0 else 4) c ∈ FieldF2 := by
  have hr1 : (r1 : ℂ) ∈ FieldF2 := r1_mem_F2
  have hI : Complex.I ∈ FieldF2 := F1_subset_F2 I_mem_F1
  have hl1 : (lam1 : ℂ) ∈ FieldF2 := F1_subset_F2 lam1_mem_F1
  rcases hc with rfl | rfl <;> cases s0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, matP, Fin.isValue]
  · exact FieldF2.mul_mem hl1 (FieldF2.sub_mem hr1 (FieldF2.mul_mem hI (FieldF2.inv_mem hr1)))
  · exact FieldF2.mul_mem hl1 (FieldF2.add_mem hr1 (FieldF2.mul_mem hI (FieldF2.inv_mem hr1)))
  · exact FieldF2.add_mem hr1 (FieldF2.mul_mem hI (FieldF2.inv_mem hr1))
  · exact FieldF2.sub_mem hr1 (FieldF2.mul_mem hI (FieldF2.inv_mem hr1))

private def rowSup (l r : Fin 8) : Prop := match l.1 with
  | 0 => r.1 = 0 ∨ r.1 = 1
  | 4 => r.1 = 0 ∨ r.1 = 1
  | 1 => r.1 = 2 ∨ r.1 = 3
  | 5 => r.1 = 2 ∨ r.1 = 3
  | 2 => r.1 = 4
  | 3 => r.1 = 5
  | 6 => r.1 = 6
  | 7 => r.1 = 7
  | _ => False

private lemma matP_eq_zero_of_not_support {l r : Fin 8} (h : ¬ rowSup l r) :
    matP l r = 0 := by
  fin_cases l <;> fin_cases r <;> simp [rowSup, matP] at h ⊢

private def blkCnt {m : ℕ} (r : Fin m → Fin 8) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun b : Fin m => (r b).1 / 2 = i.1)).card

private lemma blockCount_le_two {m : ℕ} {r : Fin m → Fin 8} (hr : Function.Injective r)
    (i : Fin 4) : blkCnt r i ≤ 2 := by
  let S : Finset (Fin 8) := {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}
  have hsub : Finset.image r (Finset.univ.filter (fun b : Fin m => (r b).1 / 2 = i.1)) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    have hd := (Finset.mem_filter.mp hb).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  calc blkCnt r i
      = (Finset.image r (Finset.univ.filter (fun b => (r b).1 / 2 = i.1))).card :=
          (Finset.card_image_of_injective _ hr).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma sum_blockCount {m : ℕ} (r : Fin m → Fin 8) :
    blkCnt r 0 + blkCnt r 1 + blkCnt r 2 + blkCnt r 3 = m := by
  have hsum : ∑ i : Fin 4, blkCnt r i = (Finset.univ : Finset (Fin m)).card := by
    simp only [blkCnt]
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun b hbi hbj => hij (Fin.ext (by
        rw [← (Finset.mem_filter.mp hbi).2, (Finset.mem_filter.mp hbj).2])))]
    congr 1; ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨⟨(r b).1 / 2, by omega⟩, rfl⟩
  rw [Fin.sum_univ_four, Finset.card_fin] at hsum; exact hsum

private lemma blockCount_liftPerm8 {m : ℕ} (σ : Equiv.Perm (Fin 4)) (r : Fin m → Fin 8)
    (i : Fin 4) : blkCnt (liftPerm8 σ ∘ r) i = blkCnt r (σ.symm i) := by
  simp only [blkCnt, Function.comp_apply]; congr 1; ext b
  have hd : (liftPerm8 σ (r b)).1 / 2 = (σ ⟨(r b).1 / 2, by omega⟩).1 := by
    dsimp [liftPerm8]; omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]; exact ⟨fun h => by
      have := congrArg σ.symm (show σ ⟨(r b).1 / 2, by omega⟩ = i from Fin.ext h)
      simpa [Fin.ext_iff] using this,
    fun h => by
      have := congrArg σ (show (⟨(r b).1 / 2, by omega⟩ : Fin 4) = σ.symm i from Fin.ext h)
      simpa [Fin.ext_iff] using this⟩

private def hRow (d0 d1 : ℕ) (x : Fin 8) (s0 s1 : Bool) : Fin 8 := match x.1 with
  | 0 => if d0 = 2 then 0 else if s0 then 0 else 4
  | 1 => if d0 = 2 then 4 else if s0 then 0 else 4
  | 2 => if d1 = 2 then 1 else if s1 then 1 else 5
  | 3 => if d1 = 2 then 5 else if s1 then 1 else 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | 7 => 7
  | _ => 0

private lemma hdg_col {k : ℕ} (hk1 : 1 ≤ k) (wt : {t : Fin (2 * k) → Fin 8 // StrictMono t} → ℚ)
    (hdet0_ne : matP 0 0 * matP 4 1 - matP 0 1 * matP 4 0 ≠ 0)
    (hdet1_ne : matP 1 2 * matP 5 3 - matP 1 3 * matP 5 2 ≠ 0)
    (r : Fin (2 * k) → Fin 8) (hrinj : Function.Injective r)
    (hex_mem : ∀ (i : Fin 4) (c : Fin 8), c.1 / 2 = i.1 → blkCnt r i = 2 →
      ∃ b : Fin (2 * k), r b = c)
    (hrow_supp : ∀ (x r' : Fin 8) (s0 s1 : Bool),
      rowSup (hRow (blkCnt r 0) (blkCnt r 1) x s0 s1) r' →
        (x.1 / 2 < 2 ∧ r'.1 / 2 = x.1 / 2) ∨ (2 ≤ x.1 / 2 ∧ r' = x))
    (s0 s1 : Bool)
    (hzero : ∑ r' : Fin (2 * k) → Fin 8, (∏ b : Fin (2 * k),
        matP (hRow (blkCnt r 0) (blkCnt r 1) (r b) s0 s1) (r' b)) *
        (galT wt r' : ℂ) = 0) :
    let m := 2 * k
    let bRow := hRow (blkCnt r 0) (blkCnt r 1)
    let isFree (b : Fin m) : Prop :=
      (blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0) ∨ (blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1)
    let fSet : Finset (Fin m) := Finset.univ.filter isFree
    let goodU : Finset (Fin m → Fin 8) := Finset.univ.filter fun u => ∀ b : Fin m,
      if blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0 then (u b).1 / 2 = 0
      else if blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1 then (u b).1 / 2 = 1
      else u b = r b
    ∑ u ∈ goodU, (∏ b ∈ fSet, matP (bRow (r b) s0 s1) (u b)) *
      (galT wt u : ℂ) = 0 := by
  intro m bRow isFree fSet goodU
  let s : Fin m → Fin 8 := fun b => bRow (r b) s0 s1
  let tSet : Finset (Fin m) := Finset.univ.filter (fun b => 2 ≤ (r b).1 / 2)
  let tPrd : ℂ := ∏ b ∈ tSet, matP (s b) (r b)
  have htail_ne : tPrd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
    have hd := (Finset.mem_filter.mp hb).2
    rcases hrb : r b with ⟨v, hv⟩; dsimp only [s]; rw [hrb] at hd ⊢; dsimp only at hd
    have haz : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr az_pos.ne'
    interval_cases v
    · omega
    · omega
    · omega
    · omega
    · exact haz
    · exact one_ne_zero
    · exact haz
    · exact one_ne_zero
  let hb02 : Prop := blkCnt r 0 = 2
  let hb12 : Prop := blkCnt r 1 = 2
  let fac0 : ℂ := if hb02 then matP 0 0 * matP 4 1 - matP 0 1 * matP 4 0 else 1
  let fac1 : ℂ := if hb12 then matP 1 2 * matP 5 3 - matP 1 3 * matP 5 2 else 1
  have hfac_ne : fac0 * fac1 * tPrd ≠ 0 := mul_ne_zero (mul_ne_zero
      (by dsimp [fac0]; split_ifs <;> [exact hdet0_ne; exact one_ne_zero])
      (by dsimp [fac1]; split_ifs <;> [exact hdet1_ne; exact one_ne_zero])) htail_ne
  suffices hfact : (∑ r' : Fin m → Fin 8, (∏ b : Fin m, matP (s b) (r' b)) * (galT wt r' : ℂ)) =
      (fac0 * fac1 * tPrd) *
        ∑ u ∈ goodU, (∏ b ∈ fSet, matP (s b) (u b)) * (galT wt u : ℂ) by
    exact (mul_eq_zero.mp (hfact ▸ hzero)).resolve_left hfac_ne
  have hm_pos : 0 < m := by omega
  let dflt : Fin m := ⟨0, hm_pos⟩
  let b00 : Fin m := if h : hb02 then Classical.choose (hex_mem 0 0 rfl h) else dflt
  let b01 : Fin m := if h : hb02 then Classical.choose (hex_mem 0 1 rfl h) else dflt
  let b10 : Fin m := if h : hb12 then Classical.choose (hex_mem 1 2 rfl h) else dflt
  let b11 : Fin m := if h : hb12 then Classical.choose (hex_mem 1 3 rfl h) else dflt
  have hb00 : hb02 → r b00 = 0 := fun h => by
    simpa [b00, dif_pos h] using Classical.choose_spec (hex_mem 0 0 rfl h)
  have hb01 : hb02 → r b01 = 1 := fun h => by
    simpa [b01, dif_pos h] using Classical.choose_spec (hex_mem 0 1 rfl h)
  have hb10 : hb12 → r b10 = 2 := fun h => by
    simpa [b10, dif_pos h] using Classical.choose_spec (hex_mem 1 2 rfl h)
  have hb11 : hb12 → r b11 = 3 := fun h => by
    simpa [b11, dif_pos h] using Classical.choose_spec (hex_mem 1 3 rfl h)
  let prm (p : Bool × Bool) : Equiv.Perm (Fin m) :=
    (if hb02 ∧ p.1 = true then Equiv.swap b00 b01 else 1) *
    (if hb12 ∧ p.2 = true then Equiv.swap b10 b11 else 1)
  classical
  let valP : Finset (Bool × Bool) := Finset.univ.filter fun p =>
    (p.1 = true → hb02) ∧ (p.2 = true → hb12)
  let suppR : Finset (Fin m → Fin 8) := Finset.univ.filter fun r' =>
    Function.Injective r' ∧ ∀ b : Fin m, rowSup (s b) (r' b)
  have hrest : (∑ r' : Fin m → Fin 8, (∏ b : Fin m, matP (s b) (r' b)) * (galT wt r' : ℂ)) =
      ∑ r' ∈ suppR, (∏ b : Fin m, matP (s b) (r' b)) * (galT wt r' : ℂ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun r' _ hnr => ?_
    simp only [suppR, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall] at hnr
    by_cases hinj : Function.Injective r'
    · obtain ⟨b, hb⟩ := hnr hinj
      rw [Finset.prod_eq_zero (Finset.mem_univ b) (matP_eq_zero_of_not_support hb), zero_mul]
    · simp [galTensor_eq_zero_of_not_injective wt hinj]
  rw [hrest]
  have hperm_out0 : ∀ p : Bool × Bool, ∀ b : Fin m, (r b).1 / 2 ≠ 0 →
      (if hb02 ∧ p.1 = true then Equiv.swap b00 b01 else (1 : Equiv.Perm (Fin m))) b = b := by
    intro p b hd; split_ifs with h
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => hd (by rw [e, hb00 h.1]; rfl))
        (fun e => hd (by rw [e, hb01 h.1]; rfl))
    · rfl
  have hperm_out1 : ∀ p : Bool × Bool, ∀ b : Fin m, (r b).1 / 2 ≠ 1 →
      (if hb12 ∧ p.2 = true then Equiv.swap b10 b11 else (1 : Equiv.Perm (Fin m))) b = b := by
    intro p b hd; split_ifs with h
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => hd (by rw [e, hb10 h.1]; rfl))
        (fun e => hd (by rw [e, hb11 h.1]; rfl))
    · rfl
  have hperm_fix : ∀ p : Bool × Bool, ∀ b : Fin m,
      ¬ (hb02 ∧ (r b).1 / 2 = 0) → ¬ (hb12 ∧ (r b).1 / 2 = 1) → prm p b = b := by
    intro p b h0 h1; dsimp only [prm, Equiv.Perm.mul_apply]
    have s1eq : (if hb12 ∧ p.2 = true then Equiv.swap b10 b11 else 1) b = b := by
      split_ifs with g
      · simpa [g] using hperm_out1 p b fun d => h1 ⟨g.1, d⟩
      · rfl
    rw [s1eq]
    split_ifs with g
    · simpa [g] using hperm_out0 p b fun d => h0 ⟨g.1, d⟩
    · rfl
  have hu_block : ∀ u ∈ goodU, ∀ b : Fin m, (u b).1 / 2 = (r b).1 / 2 := by
    intro u hu b
    have hub := (Finset.mem_filter.mp hu).2 b
    split_ifs at hub with g0 g1
    · rw [hub, g0.2]
    · rw [hub, g1.2]
    · rw [hub]
  have hu_nonfree : ∀ u ∈ goodU, ∀ b : Fin m, ¬ isFree b → u b = r b := by
    intro u hu b hnf
    have hub := (Finset.mem_filter.mp hu).2 b
    have g0 : ¬ (blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0) := fun g => hnf (Or.inl g)
    have g1 : ¬ (blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1) := fun g => hnf (Or.inr g)
    simp only [g0, g1, ↓reduceIte] at hub; exact hub
  have hu_inj : ∀ u ∈ goodU, Function.Injective u := by
    intro u hu a b hab
    have hda : (r a).1 / 2 = (r b).1 / 2 := by
      rw [← hu_block u hu a, hab, hu_block u hu b]
    by_cases g0 : blkCnt r 0 = 1 ∧ (r a).1 / 2 = 0
    · exact Finset.card_le_one.mp (le_of_eq g0.1) a
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, g0.2⟩) b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hda ▸ g0.2⟩)
    · by_cases g1 : blkCnt r 1 = 1 ∧ (r a).1 / 2 = 1
      · exact Finset.card_le_one.mp (le_of_eq g1.1) a
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, g1.2⟩) b
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hda ▸ g1.2⟩)
      · have ha_eq := hu_nonfree u hu a (by rintro (h | h); exact g0 h; exact g1 h)
        have hb_eq := hu_nonfree u hu b (by
          rintro (h | h)
          · exact g0 ⟨h.1, hda.trans h.2⟩
          · exact g1 ⟨h.1, hda.trans h.2⟩)
        exact hrinj ((ha_eq.symm.trans hab).trans hb_eq)
  have hbij : (∑ r' ∈ suppR, (∏ b : Fin m, matP (s b) (r' b)) * (galT wt r' : ℂ)) =
      ∑ up ∈ goodU ×ˢ valP, (∏ b : Fin m, matP (s b) (up.1 (prm up.2 b))) *
          (galT wt (up.1 ∘ prm up.2) : ℂ) := by
    symm
    refine Finset.sum_bij (fun up _ => up.1 ∘ prm up.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨u, p⟩ hup
      obtain ⟨hu, _⟩ := Finset.mem_product.mp hup
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hu_inj u hu).comp (prm p).injective, fun b => ?_⟩
      have hpb : (r (prm p b)).1 / 2 = (r b).1 / 2 := by
        by_cases d0 : hb02 ∧ (r b).1 / 2 = 0
        · dsimp only [prm, Equiv.Perm.mul_apply]
          rw [hperm_out1 p b (by omega)]
          split_ifs with g
          · by_cases e0 : b = b00
            · rw [e0, Equiv.swap_apply_left, hb01 d0.1, hb00 d0.1]; norm_num
            · by_cases e1 : b = b01
              · rw [e1, Equiv.swap_apply_right, hb00 d0.1, hb01 d0.1]; norm_num
              · rw [Equiv.swap_apply_of_ne_of_ne e0 e1]
          · rfl
        · by_cases d1 : hb12 ∧ (r b).1 / 2 = 1
          · dsimp only [prm, Equiv.Perm.mul_apply]
            have hd1' : (r ((if hb12 ∧ p.2 = true then Equiv.swap b10 b11 else 1) b)).1 / 2 =
                1 := by
              split_ifs with g
              · by_cases e0 : b = b10
                · rw [e0, Equiv.swap_apply_left, hb11 d1.1]; rfl
                · by_cases e1 : b = b11
                  · rw [e1, Equiv.swap_apply_right, hb10 d1.1]; rfl
                  · rw [Equiv.swap_apply_of_ne_of_ne e0 e1, d1.2]
              · exact d1.2
            rw [hperm_out0 p _ (by omega), hd1', d1.2]
          · rw [hperm_fix p b d0 d1]
      by_cases hlt : (r b).1 / 2 < 2
      · have hud : (u (prm p b)).1 / 2 = (r b).1 / 2 := (hu_block u hu _).trans hpb
        have hrs0 : ∀ w : Fin 8, w.1 / 2 = 0 → rowSup 0 w ∧ rowSup 4 w := fun w hw => by
          fin_cases w <;> simp [rowSup] at hw ⊢
        have hrs1 : ∀ w : Fin 8, w.1 / 2 = 1 → rowSup 1 w ∧ rowSup 5 w := fun w hw => by
          fin_cases w <;> simp [rowSup] at hw ⊢
        change rowSup (bRow (r b) s0 s1) (u (prm p b))
        generalize hrb : r b = rb at hlt hud ⊢
        fin_cases rb
        · change rowSup (if blkCnt r 0 = 2 then 0 else if s0 then 0 else 4) (u (prm p b))
          split_ifs
          · exact (hrs0 _ hud).1
          · exact (hrs0 _ hud).1
          · exact (hrs0 _ hud).2
        · change rowSup (if blkCnt r 0 = 2 then 4 else if s0 then 0 else 4) (u (prm p b))
          split_ifs
          · exact (hrs0 _ hud).2
          · exact (hrs0 _ hud).1
          · exact (hrs0 _ hud).2
        · change rowSup (if blkCnt r 1 = 2 then 1 else if s1 then 1 else 5) (u (prm p b))
          split_ifs
          · exact (hrs1 _ hud).1
          · exact (hrs1 _ hud).1
          · exact (hrs1 _ hud).2
        · change rowSup (if blkCnt r 1 = 2 then 5 else if s1 then 1 else 5) (u (prm p b))
          split_ifs
          · exact (hrs1 _ hud).2
          · exact (hrs1 _ hud).1
          · exact (hrs1 _ hud).2
        · exact absurd hlt (by norm_num)
        · exact absurd hlt (by norm_num)
        · exact absurd hlt (by norm_num)
        · exact absurd hlt (by norm_num)
      · have hfix : prm p b = b :=
          hperm_fix p b (fun g => hlt (by omega)) (fun g => hlt (by omega))
        have hunf : u b = r b := hu_nonfree u hu b (by rintro (g | g) <;> omega)
        change rowSup (bRow (r b) s0 s1) (u (prm p b))
        rw [hfix, hunf]
        generalize hrb : r b = rb at hlt ⊢
        fin_cases rb
        · exact absurd (by norm_num : (0 : Fin 8).1 / 2 < 2) hlt
        · exact absurd (by norm_num : (1 : Fin 8).1 / 2 < 2) hlt
        · exact absurd (by norm_num : (2 : Fin 8).1 / 2 < 2) hlt
        · exact absurd (by norm_num : (3 : Fin 8).1 / 2 < 2) hlt
        · dsimp only [bRow, hRow, rowSup]; trivial
        · dsimp only [bRow, hRow, rowSup]; trivial
        · dsimp only [bRow, hRow, rowSup]; trivial
        · dsimp only [bRow, hRow, rowSup]; trivial
    · rintro ⟨u₁, p₁, q₁⟩ h₁ ⟨u₂, p₂, q₂⟩ h₂ heq
      obtain ⟨hu₁, hp₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hu₂, hp₂⟩ := Finset.mem_product.mp h₂
      obtain ⟨hp₁0, hq₁0⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨hp₂0, hq₂0⟩ := (Finset.mem_filter.mp hp₂).2
      have hueq : u₁ = u₂ := by
        ext b
        by_cases hf : isFree b
        · have f1 : prm (p₁, q₁) b = b := hperm_fix _ b
            (fun g => by
              rcases hf with h | h <;> [exact absurd (h.1.symm.trans g.1) (by norm_num); omega])
            (fun g => by rcases hf with h | h <;> [omega;
              exact absurd (h.1.symm.trans g.1) (by norm_num)])
          have f2 : prm (p₂, q₂) b = b := hperm_fix _ b
            (fun g => by
              rcases hf with h | h <;> [exact absurd (h.1.symm.trans g.1) (by norm_num); omega])
            (fun g => by rcases hf with h | h <;> [omega;
              exact absurd (h.1.symm.trans g.1) (by norm_num)])
          have hb := congrFun heq b; simp only [Function.comp_apply, f1, f2] at hb;
            exact congrArg Fin.val hb
        · rw [hu_nonfree u₁ hu₁ b hf, hu_nonfree u₂ hu₂ b hf]
      have hpeq : p₁ = p₂ := by
        by_cases g0 : hb02
        · have hval := congrFun heq b00
          dsimp only [Function.comp_apply, prm, Equiv.Perm.mul_apply] at hval
          rw [hperm_out1 (p₁, q₁) b00 (by rw [hb00 g0]; norm_num),
            hperm_out1 (p₂, q₂) b00 (by rw [hb00 g0]; norm_num)] at hval
          have hnf0 : ¬ isFree b00 := by
            rintro (h | h)
            · exact absurd (h.1.symm.trans g0) (by norm_num)
            · rw [hb00 g0] at h; norm_num at h
          have hnf1 : ¬ isFree b01 := by
            rintro (h | h)
            · exact absurd (h.1.symm.trans g0) (by norm_num)
            · rw [hb01 g0] at h; norm_num at h
          cases p₁ <;> cases p₂ <;> simp only [g0, true_and, ↓reduceIte,
            Bool.false_eq_true, Equiv.Perm.one_apply, Equiv.swap_apply_left,
            hu_nonfree u₁ hu₁ _ hnf0, hu_nonfree u₁ hu₁ _ hnf1,
            hu_nonfree u₂ hu₂ _ hnf0, hu_nonfree u₂ hu₂ _ hnf1,
            hb00 g0, hb01 g0] at hval ⊢
          · exact absurd (congrArg Fin.val hval) (by norm_num)
          · exact absurd (congrArg Fin.val hval) (by norm_num)
        · cases p₁ <;> cases p₂ <;>
            [rfl; exact absurd (hp₂0 rfl) g0; exact absurd (hp₁0 rfl) g0; rfl]
      have hqeq : q₁ = q₂ := by
        by_cases g1 : hb12
        · have hval := congrFun heq b10
          dsimp only [Function.comp_apply, prm, Equiv.Perm.mul_apply] at hval
          have hnf0 : ¬ isFree b10 := by
            rintro (h | h)
            · rw [hb10 g1] at h; norm_num at h
            · exact absurd (h.1.symm.trans g1) (by norm_num)
          have hnf1 : ¬ isFree b11 := by
            rintro (h | h)
            · rw [hb11 g1] at h; norm_num at h
            · exact absurd (h.1.symm.trans g1) (by norm_num)
          cases q₁ <;> cases q₂ <;> simp only [g1, true_and, ↓reduceIte,
            Bool.false_eq_true, Equiv.Perm.one_apply, Equiv.swap_apply_left] at hval ⊢
          · rw [hperm_out0 (p₁, false) b10 (by rw [hb10 g1]; norm_num),
              hperm_out0 (p₂, true) b11 (by rw [hb11 g1]; norm_num),
              hu_nonfree u₁ hu₁ _ hnf0, hu_nonfree u₂ hu₂ _ hnf1,
              hb10 g1, hb11 g1] at hval
            exact absurd (congrArg Fin.val hval) (by norm_num)
          · rw [hperm_out0 (p₁, true) b11 (by rw [hb11 g1]; norm_num),
              hperm_out0 (p₂, false) b10 (by rw [hb10 g1]; norm_num),
              hu_nonfree u₁ hu₁ _ hnf1, hu_nonfree u₂ hu₂ _ hnf0,
              hb10 g1, hb11 g1] at hval
            exact absurd (congrArg Fin.val hval) (by norm_num)
        · cases q₁ <;> cases q₂ <;>
            [rfl; exact absurd (hq₂0 rfl) g1; exact absurd (hq₁0 rfl) g1; rfl]
      simp [hueq, hpeq, hqeq]
    · intro r' hr'
      obtain ⟨hr'inj, hr's⟩ := (Finset.mem_filter.mp hr').2
      let u : Fin m → Fin 8 := fun b => if isFree b then r' b else r b
      have hu : u ∈ goodU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => by
        by_cases g0 : blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0
        · simp only [if_pos g0, u, if_pos (show isFree b from Or.inl g0)]
          rcases hrow_supp (r b) (r' b) s0 s1 (hr's b) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h.trans g0.2
          · omega
        · simp only [if_neg g0]
          by_cases g1 : blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1
          · simp only [if_pos g1, u, if_pos (show isFree b from Or.inr g1)]
            rcases hrow_supp (r b) (r' b) s0 s1 (hr's b) with ⟨_, h⟩ | ⟨h, _⟩
            · exact h.trans g1.2
            · omega
          · have hnf : ¬ isFree b := by rintro (h | h); exact g0 h; exact g1 h
            simp [u, hnf]⟩
      let p : Bool × Bool :=
        (if hb02 ∧ r' b00 = 1 then true else false, if hb12 ∧ r' b10 = 3 then true else false)
      have hp : p ∈ valP := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => by dsimp only [p] at h; split_ifs at h with g; exact g.1,
        fun h => by dsimp only [p] at h; split_ifs at h with g; exact g.1⟩
      refine ⟨(u, p), Finset.mem_product.mpr ⟨hu, hp⟩, funext fun b => ?_⟩
      dsimp only [Function.comp_apply]
      by_cases d0 : hb02 ∧ (r b).1 / 2 = 0
      · have hb_cases : b = b00 ∨ b = b01 := by
          rcases hrb : r b with ⟨v, hv⟩; have hd := d0.2; rw [hrb] at hd; dsimp only at hd
          interval_cases v
          · exact Or.inl (hrinj (hrb.trans (hb00 d0.1).symm))
          · exact Or.inr (hrinj (hrb.trans (hb01 d0.1).symm))
          all_goals omega
        have hr00 : r' b00 = 0 ∨ r' b00 = 1 := by
          rcases hrow_supp _ _ s0 s1 (hr's b00) with ⟨_, h⟩ | ⟨h, _⟩
          · rw [hb00 d0.1] at h; rcases e : r' b00 with ⟨w, hw⟩; rw [e] at h
            simp only [Fin.ext_iff]; dsimp at h ⊢; omega
          · rw [hb00 d0.1] at h; norm_num at h
        have hr01 : r' b01 = 0 ∨ r' b01 = 1 := by
          rcases hrow_supp _ _ s0 s1 (hr's b01) with ⟨_, h⟩ | ⟨h, _⟩
          · rw [hb01 d0.1] at h; rcases e : r' b01 with ⟨w, hw⟩; rw [e] at h
            simp only [Fin.ext_iff]; dsimp at h ⊢; omega
          · rw [hb01 d0.1] at h; norm_num at h
        have hne01 : b00 ≠ b01 := fun e => by
          have := (hb00 d0.1).symm.trans (e ▸ hb01 d0.1); norm_num [Fin.ext_iff] at this
        have hnf0 : ¬ isFree b00 := by
          rintro (h | h)
          · exact absurd (h.1.symm.trans d0.1) (by norm_num)
          · rw [hb00 d0.1] at h; norm_num at h
        have hnf1 : ¬ isFree b01 := by
          rintro (h | h)
          · exact absurd (h.1.symm.trans d0.1) (by norm_num)
          · rw [hb01 d0.1] at h; norm_num at h
        dsimp only [prm, Equiv.Perm.mul_apply]; rw [hperm_out1 p b (by omega)]
        rcases hr00 with e0 | e0
        · have hp1 : ¬ (hb02 ∧ p.1 = true) := fun g => by
            have hg2 := g.2; dsimp only [p] at hg2; split_ifs at hg2 with h; rw [e0] at h;
              norm_num [Fin.ext_iff] at h
          have e1 : r' b01 = 1 := hr01.resolve_left fun h => hne01 (hr'inj (e0.trans h.symm))
          rw [if_neg hp1, Equiv.Perm.one_apply]
          rcases hb_cases with rfl | rfl <;>
            simp [u, hnf0, hnf1, hb00 d0.1, hb01 d0.1, e0, e1]
        · have hp1 : hb02 ∧ p.1 = true := ⟨d0.1, if_pos ⟨d0.1, e0⟩⟩
          have e1 : r' b01 = 0 := hr01.resolve_right fun h => hne01 (hr'inj (e0.trans h.symm))
          rw [if_pos hp1]
          rcases hb_cases with rfl | rfl <;>
            simp [u, hnf0, hnf1, hb00 d0.1, hb01 d0.1, e0, e1]
      · by_cases d1 : hb12 ∧ (r b).1 / 2 = 1
        · have hb_cases : b = b10 ∨ b = b11 := by
            rcases hrb : r b with ⟨v, hv⟩; have hd := d1.2; rw [hrb] at hd; dsimp only at hd
            interval_cases v
            · omega
            · omega
            · exact Or.inl (hrinj (hrb.trans (hb10 d1.1).symm))
            · exact Or.inr (hrinj (hrb.trans (hb11 d1.1).symm))
            all_goals omega
          have hr10 : r' b10 = 2 ∨ r' b10 = 3 := by
            rcases hrow_supp _ _ s0 s1 (hr's b10) with ⟨_, h⟩ | ⟨h, _⟩
            · rw [hb10 d1.1] at h; rcases e : r' b10 with ⟨w, hw⟩; rw [e] at h
              simp only [Fin.ext_iff]; dsimp at h ⊢; omega
            · rw [hb10 d1.1] at h; norm_num at h
          have hr11 : r' b11 = 2 ∨ r' b11 = 3 := by
            rcases hrow_supp _ _ s0 s1 (hr's b11) with ⟨_, h⟩ | ⟨h, _⟩
            · rw [hb11 d1.1] at h; rcases e : r' b11 with ⟨w, hw⟩; rw [e] at h
              simp only [Fin.ext_iff]; dsimp at h ⊢; omega
            · rw [hb11 d1.1] at h; norm_num at h
          have hne11 : b10 ≠ b11 := fun e => by
            have := (hb10 d1.1).symm.trans (e ▸ hb11 d1.1); norm_num [Fin.ext_iff] at this
          have hnf0 : ¬ isFree b10 := by
            rintro (h | h)
            · rw [hb10 d1.1] at h; norm_num at h
            · exact absurd (h.1.symm.trans d1.1) (by norm_num)
          have hnf1 : ¬ isFree b11 := by
            rintro (h | h)
            · rw [hb11 d1.1] at h; norm_num at h
            · exact absurd (h.1.symm.trans d1.1) (by norm_num)
          dsimp only [prm, Equiv.Perm.mul_apply]
          rcases hr10 with e0 | e0
          · have hp2 : ¬ (hb12 ∧ p.2 = true) := fun g => by
              have hg2 := g.2; dsimp only [p] at hg2; split_ifs at hg2 with h; rw [e0] at h;
                norm_num [Fin.ext_iff] at h
            have e1 : r' b11 = 3 := hr11.resolve_left fun h => hne11 (hr'inj (e0.trans h.symm))
            rw [if_neg hp2, Equiv.Perm.one_apply, hperm_out0 p b (by omega)]
            rcases hb_cases with rfl | rfl <;>
              simp [u, hnf0, hnf1, hb10 d1.1, hb11 d1.1, e0, e1]
          · have hp2 : hb12 ∧ p.2 = true := ⟨d1.1, if_pos ⟨d1.1, e0⟩⟩
            have e1 : r' b11 = 2 := hr11.resolve_right fun h => hne11 (hr'inj (e0.trans h.symm))
            rw [if_pos hp2]
            rcases hb_cases with rfl | rfl
            · rw [Equiv.swap_apply_left, hperm_out0 p b11 (by rw [hb11 d1.1]; norm_num)]
              simp [u, hnf1, hb11 d1.1, e0]
            · rw [Equiv.swap_apply_right, hperm_out0 p b10 (by rw [hb10 d1.1]; norm_num)]
              simp [u, hnf0, hb10 d1.1, e1]
        · rw [hperm_fix p b d0 d1]
          by_cases hf : isFree b
          · simp [u, hf]
          · simp only [u, if_neg hf]
            rcases hrow_supp _ _ s0 s1 (hr's b) with ⟨hlt, _⟩ | ⟨_, he⟩
            · exfalso
              by_cases z0 : (r b).1 / 2 = 0
              · have hbc0 : blkCnt r 0 = 0 := by
                  have := blockCount_le_two hrinj 0
                  have : blkCnt r 0 ≠ 1 := fun h => hf (Or.inl ⟨h, z0⟩)
                  have : blkCnt r 0 ≠ 2 := fun h => d0 ⟨h, z0⟩
                  omega
                exact Finset.notMem_empty b (Finset.card_eq_zero.mp hbc0 ▸
                  Finset.mem_filter.mpr ⟨Finset.mem_univ b, z0⟩)
              · have z1 : (r b).1 / 2 = 1 := by omega
                have hbc1 : blkCnt r 1 = 0 := by
                  have := blockCount_le_two hrinj 1
                  have : blkCnt r 1 ≠ 1 := fun h => hf (Or.inr ⟨h, z1⟩)
                  have : blkCnt r 1 ≠ 2 := fun h => d1 ⟨h, z1⟩
                  omega
                exact Finset.notMem_empty b (Finset.card_eq_zero.mp hbc1 ▸
                  Finset.mem_filter.mpr ⟨Finset.mem_univ b, z1⟩)
            · exact he.symm
  rw [hbij, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hsign_p : ∀ p : Bool × Bool, (galT wt (u ∘ prm p) : ℂ) =
        (if hb02 ∧ p.1 = true then -1 else 1) *
        (if hb12 ∧ p.2 = true then -1 else 1) * (galT wt u : ℂ) := fun p => by
    rw [galTensor_perm]
    push_cast
    simp only [prm, map_mul, Units.val_mul, Int.cast_mul]
    congr 2
    · split_ifs with g
      · rw [Equiv.Perm.sign_swap (fun e => by
          have := (hb00 g.1).symm.trans (e ▸ hb01 g.1); norm_num [Fin.ext_iff] at this)]
        simp
      · simp
    · split_ifs with g
      · rw [Equiv.Perm.sign_swap (fun e => by
          have := (hb10 g.1).symm.trans (e ▸ hb11 g.1); norm_num [Fin.ext_iff] at this)]
        simp
      · simp
  let B0s : Finset (Fin m) := Finset.univ.filter fun b => hb02 ∧ (r b).1 / 2 = 0
  let B1s : Finset (Fin m) := Finset.univ.filter fun b => hb12 ∧ (r b).1 / 2 = 1
  have hprod_p : ∀ p : Bool × Bool, (∏ b : Fin m, matP (s b) (u (prm p b))) = (if hb02 then
          if p.1 then matP 0 1 * matP 4 0 else matP 0 0 * matP 4 1
         else 1) *
        (if hb12 then
          if p.2 then matP 1 3 * matP 5 2 else matP 1 2 * matP 5 3
         else 1) *
        tPrd * (∏ b ∈ fSet, matP (s b) (u b)) := fun p => by
    have huniv : (Finset.univ : Finset (Fin m)) = B0s ∪ B1s ∪ tSet ∪ fSet := by
      ext b
      simp only [B0s, B1s, tSet, fSet, isFree, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]
      by_cases h2 : 2 ≤ (r b).1 / 2
      · exact Or.inl (Or.inr h2)
      · by_cases z0 : (r b).1 / 2 = 0
        · have hle0 : blkCnt r 0 ≤ 2 := blockCount_le_two hrinj 0
          dsimp only [hb02]; generalize hbc0 : blkCnt r 0 = bc0 at hle0 ⊢; interval_cases bc0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, z0⟩)
              (Finset.card_eq_zero.mp hbc0 ▸ Finset.notMem_empty b)
          · exact Or.inr (Or.inl ⟨rfl, z0⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨rfl, z0⟩))
        · have z1 : (r b).1 / 2 = 1 := by omega
          have hle1 : blkCnt r 1 ≤ 2 := blockCount_le_two hrinj 1
          dsimp only [hb12]; generalize hbc1 : blkCnt r 1 = bc1 at hle1 ⊢; interval_cases bc1
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, z1⟩)
              (Finset.card_eq_zero.mp hbc1 ▸ Finset.notMem_empty b)
          · exact Or.inr (Or.inr ⟨rfl, z1⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨rfl, z1⟩))
    have hdA : Disjoint B0s B1s := Finset.disjoint_left.mpr fun b h0 h1 => by
      have := (Finset.mem_filter.mp h0).2.2; have := (Finset.mem_filter.mp h1).2.2; omega
    have hdB : Disjoint (B0s ∪ B1s) tSet := Finset.disjoint_left.mpr fun b h01 ht => by
      have := (Finset.mem_filter.mp ht).2
      rcases Finset.mem_union.mp h01 with h | h <;> (have := (Finset.mem_filter.mp h).2.2; omega)
    have hdC : Disjoint (B0s ∪ B1s ∪ tSet) fSet :=
      Finset.disjoint_left.mpr fun b h01t hf => by
        have hfm := (Finset.mem_filter.mp hf).2
        rcases Finset.mem_union.mp h01t with h01 | ht
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨g2, d0⟩ := (Finset.mem_filter.mp h0).2
            change blkCnt r 0 = 2 at g2
            rcases hfm with ⟨g1, _⟩ | ⟨_, d1⟩ <;> omega
          · obtain ⟨g2, d1⟩ := (Finset.mem_filter.mp h1).2
            change blkCnt r 1 = 2 at g2
            rcases hfm with ⟨_, d0⟩ | ⟨g1, _⟩ <;> omega
        · have := (Finset.mem_filter.mp ht).2
          rcases hfm with ⟨_, d0⟩ | ⟨_, d1⟩ <;> omega
    conv_lhs => rw [huniv]
    rw [Finset.prod_union hdC, Finset.prod_union hdB, Finset.prod_union hdA]
    congr 1
    · congr 1
      · congr 1
        · by_cases g0 : hb02
          · have hne01 : b00 ≠ b01 := fun e => by
              have := (hb00 g0).symm.trans (e ▸ hb01 g0); norm_num [Fin.ext_iff] at this
            have hB0 : B0s = {b00, b01} := by
              ext b; simp only [B0s, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨_, d⟩ => ?_, fun h => ?_⟩
              · rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at d; dsimp only at d
                interval_cases v
                · exact Or.inl (hrinj (hrb.trans (hb00 g0).symm))
                · exact Or.inr (hrinj (hrb.trans (hb01 g0).symm))
                all_goals omega
              · rcases h with rfl | rfl <;> [simp [g0, hb00 g0]; simp [g0, hb01 g0]]
            have hnf0 : ¬ isFree b00 := by
              rintro (h | h) <;> [exact absurd (h.1.symm.trans g0) (by norm_num);
                (rw [hb00 g0] at h; norm_num at h)]
            have hnf1 : ¬ isFree b01 := by
              rintro (h | h) <;> [exact absurd (h.1.symm.trans g0) (by norm_num);
                (rw [hb01 g0] at h; norm_num at h)]
            rw [hB0, Finset.prod_pair hne01, if_pos g0]
            have hs00 : s b00 = 0 := by
              change bRow (r b00) s0 s1 = 0; rw [hb00 g0]; exact if_pos g0
            have hs01 : s b01 = 4 := by
              change bRow (r b01) s0 s1 = 4; rw [hb01 g0]; exact if_pos g0
            rw [hs00, hs01]; dsimp only [prm, Equiv.Perm.mul_apply]
            rw [hperm_out1 p b00 (by rw [hb00 g0]; norm_num),
              hperm_out1 p b01 (by rw [hb01 g0]; norm_num)]
            cases hp1 : p.1
            · simp only [g0, Bool.false_eq_true, and_false, ↓reduceIte, Equiv.Perm.one_apply,
                hu_nonfree u hu _ hnf0, hu_nonfree u hu _ hnf1, hb00 g0, hb01 g0]
            · simp only [g0, and_self, ↓reduceIte, Equiv.swap_apply_left,
                Equiv.swap_apply_right, hu_nonfree u hu _ hnf0, hu_nonfree u hu _ hnf1,
                hb00 g0, hb01 g0]
          · have hB0 : B0s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
              g0 (Finset.mem_filter.mp hb).2.1
            rw [hB0, Finset.prod_empty, if_neg g0]
        · by_cases g1 : hb12
          · have hne11 : b10 ≠ b11 := fun e => by
              have := (hb10 g1).symm.trans (e ▸ hb11 g1); norm_num [Fin.ext_iff] at this
            have hB1 : B1s = {b10, b11} := by
              ext b; simp only [B1s, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨_, d⟩ => ?_, fun h => ?_⟩
              · rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at d; dsimp only at d
                interval_cases v
                · omega
                · omega
                · exact Or.inl (hrinj (hrb.trans (hb10 g1).symm))
                · exact Or.inr (hrinj (hrb.trans (hb11 g1).symm))
                all_goals omega
              · rcases h with rfl | rfl <;> [simp [g1, hb10 g1]; simp [g1, hb11 g1]]
            have hnf0 : ¬ isFree b10 := by
              rintro (h | h) <;> [(rw [hb10 g1] at h; norm_num at h);
                exact absurd (h.1.symm.trans g1) (by norm_num)]
            have hnf1 : ¬ isFree b11 := by
              rintro (h | h) <;> [(rw [hb11 g1] at h; norm_num at h);
                exact absurd (h.1.symm.trans g1) (by norm_num)]
            rw [hB1, Finset.prod_pair hne11, if_pos g1]
            have hs10 : s b10 = 1 := by
              change bRow (r b10) s0 s1 = 1; rw [hb10 g1]; exact if_pos g1
            have hs11 : s b11 = 5 := by
              change bRow (r b11) s0 s1 = 5; rw [hb11 g1]; exact if_pos g1
            rw [hs10, hs11]; dsimp only [prm, Equiv.Perm.mul_apply]
            cases hp2 : p.2
            · simp only [g1, Bool.false_eq_true, and_false, ↓reduceIte, Equiv.Perm.one_apply]
              rw [hperm_out0 p b10 (by rw [hb10 g1]; norm_num),
                hperm_out0 p b11 (by rw [hb11 g1]; norm_num),
                hu_nonfree u hu _ hnf0, hu_nonfree u hu _ hnf1, hb10 g1, hb11 g1]
            · simp only [g1, and_self, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
              rw [hperm_out0 p b11 (by rw [hb11 g1]; norm_num),
                hperm_out0 p b10 (by rw [hb10 g1]; norm_num),
                hu_nonfree u hu _ hnf0, hu_nonfree u hu _ hnf1, hb10 g1, hb11 g1]
          · have hB1 : B1s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
              g1 (Finset.mem_filter.mp hb).2.1
            rw [hB1, Finset.prod_empty, if_neg g1]
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hd := (Finset.mem_filter.mp hb).2
        rw [hperm_fix p b (fun g => by omega) (fun g => by omega),
          hu_nonfree u hu b (by rintro (g | g) <;> omega)]
    · refine Finset.prod_congr rfl fun b hb => ?_
      have hfm := (Finset.mem_filter.mp hb).2
      rw [hperm_fix p b
        (fun g => by rcases hfm with ⟨h, _⟩ | ⟨_, d⟩ <;>
          [exact absurd (h.symm.trans g.1) (by norm_num); omega])
        (fun g => by rcases hfm with ⟨_, d⟩ | ⟨h, _⟩ <;>
          [omega; exact absurd (h.symm.trans g.1) (by norm_num)])]
  have hsumP : ∑ p ∈ valP, (∏ b : Fin m, matP (s b) (u (prm p b))) * (galT wt (u ∘ prm p) : ℂ) =
      (fac0 * fac1 * tPrd) *
        ((∏ b ∈ fSet, matP (s b) (u b)) * (galT wt u : ℂ)) := by
    have hvp : valP = (if hb02 then ({false, true} : Finset Bool) else ({false} : Finset Bool)) ×ˢ
        (if hb12 then ({false, true} : Finset Bool) else ({false} : Finset Bool)) := by
      ext ⟨p1, p2⟩
      by_cases g0 : hb02 <;> by_cases g1 : hb12 <;>
        (cases p1 <;> cases p2 <;> simp [valP, g0, g1])
    simp_rw [hprod_p, hsign_p]
    rw [hvp, Finset.sum_product]
    by_cases g0 : hb02 <;> by_cases g1 : hb12 <;>
      (simp only [fac0, fac1, g0, g1, ↓reduceIte, and_self, and_false, Finset.sum_insert,
        Finset.mem_singleton, Bool.false_eq_true, not_false_eq_true, Finset.sum_singleton]; ring)
  exact hsumP

private lemma hdg_van {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (wt : {t : Fin (2 * k) → Fin 8 // StrictMono t} → ℚ)
    (hvan : ∀ s : Fin (2 * k) → Fin 8,
      (Finset.univ.filter (fun b : Fin (2 * k) => (s b).1 < 4)).card ≠ k →
      ∑ t : {t : Fin (2 * k) → Fin 8 // StrictMono t},
        (wt t : ℂ) * pqF s (fun a => pLin (Pi.single (t.1 a) 1)) = 0) :
    wt = 0 := by
  let m := 2 * k
  have hpair : ∀ s : Fin m → Fin 8, (Finset.univ.filter (fun b : Fin m => (s b).1 < 4)).card ≠ k →
      ∑ r : Fin m → Fin 8, (∏ b : Fin m, matP (s b) (r b)) * (galT wt r : ℂ) = 0 :=
    fun s hs => (pq_galT wt s).symm.trans (hvan s hs)
  have hdet0_ne : matP 0 0 * matP 4 1 - matP 0 1 * matP 4 0 ≠ 0 := by
    have hr : (r1 : ℂ) * (r1 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr r1_pos.ne')
    have heq : matP 0 0 * matP 4 1 - matP 0 1 * matP 4 0 = 4 * Complex.I * (lam1 : ℂ) := by
      rw [matP_b00, matP_b41, matP_b01, matP_b40];
        linear_combination 4 * Complex.I * (lam1 : ℂ) * hr
    rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr lam1_pos.ne')
  have hdet1_ne : matP 1 2 * matP 5 3 - matP 1 3 * matP 5 2 ≠ 0 := by
    have hr : (r2 : ℂ) * (r2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr r2_pos.ne')
    have heq : matP 1 2 * matP 5 3 - matP 1 3 * matP 5 2 = 4 * Complex.I * (lam2 : ℂ) := by
      rw [matP_b12, matP_b53, matP_b13, matP_b52];
        linear_combination 4 * Complex.I * (lam2 : ℂ) * hr
    rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr lam2_ne_zero)
  have hdirect : ∀ r : Fin m → Fin 8, Function.Injective r →
      (blkCnt r 0 = 1 ∨ blkCnt r 1 = 1 ∨ blkCnt r 2 ≠ blkCnt r 3) →
      galT wt r = 0 := by
    intro r hrinj hcond
    have hd0 := blockCount_le_two hrinj 0
    have hd1 := blockCount_le_two hrinj 1
    have hd2 := blockCount_le_two hrinj 2
    have hd3 := blockCount_le_two hrinj 3
    have hdsum := sum_blockCount r
    let bRow := hRow (blkCnt r 0) (blkCnt r 1)
    have hex_mem : ∀ (i : Fin 4) (c : Fin 8), c.1 / 2 = i.1 → blkCnt r i = 2 →
        ∃ b : Fin m, r b = c := fun i c hci hbc => by
      by_contra hno; push Not at hno
      have hle : blkCnt r i ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hrinj (Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hna : (r a).1 ≠ c.1 := fun h => hno a (Fin.ext h)
        have hnb : (r b).1 ≠ c.1 := fun h => hno b (Fin.ext h)
        omega))
      omega
    have hhol_card : ∀ s0 s1 : Bool,
        (Finset.univ.filter (fun b : Fin m => (bRow (r b) s0 s1).1 < 4)).card =
          (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ s0 = true then 1 else 0) +
          (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ s1 = true then 1 else 0) +
          blkCnt r 2 := fun s0 s1 => by
      let F (i : Fin 3) := Finset.univ.filter
        (fun b : Fin m => (r b).1 / 2 = i.1 ∧ (bRow (r b) s0 s1).1 < 4)
      have hunion : Finset.univ.filter (fun b : Fin m => (bRow (r b) s0 s1).1 < 4) =
          F 0 ∪ F 1 ∪ F 2 := by
        ext b
        simp only [F, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Fin.isValue]
        rcases hrb : r b with ⟨v, hv⟩
        interval_cases v <;> simp [bRow, hRow]
      have hd01 : Disjoint (F 0) (F 1) := Finset.disjoint_left.mpr fun b h0 h1 => by
        have := (Finset.mem_filter.mp h0).2.1; have := (Finset.mem_filter.mp h1).2.1; omega
      have hd012 : Disjoint (F 0 ∪ F 1) (F 2) := Finset.disjoint_left.mpr fun b h01 h2 => by
        have := (Finset.mem_filter.mp h2).2.1
        rcases Finset.mem_union.mp h01 with h | h <;>
          (have := (Finset.mem_filter.mp h).2.1; omega)
      rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      have hc0 : (F 0).card =
          if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ s0 = true then 1 else 0 := by
        interval_cases hbc : blkCnt r 0
        · simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro b hb
          have hm : b ∈ Finset.univ.filter (fun b => (r b).1 / 2 = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
          exact Finset.notMem_empty b (Finset.card_eq_zero.mp hbc ▸ hm)
        · cases s0
          · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, and_false,
              Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro b hb
            obtain ⟨hd, hlt⟩ := (Finset.mem_filter.mp hb).2
            rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at hd hlt; simp only at hd hlt
            interval_cases v <;> simp [bRow, hRow, hbc] at hd hlt
          · simp only [Nat.reduceEqDiff, ↓reduceIte, and_self]
            rw [← hbc]; congr 1; ext b
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
              and_iff_left_iff_imp]
            intro hd; generalize hrb : r b = x at hd ⊢;
              fin_cases x <;> simp [bRow, hRow, hbc] at hd ⊢
        · simp only [↓reduceIte]
          obtain ⟨b₀, hb₀⟩ := hex_mem 0 0 rfl hbc
          have hF : F 0 = {b₀} := by
            ext b; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
              Finset.mem_singleton]
            refine ⟨fun ⟨hd, hlt⟩ => ?_, fun h => by
              subst h
              simp [hb₀, bRow, hRow, hbc]⟩
            rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at hd hlt; dsimp only at hd
            interval_cases v
            · exact hrinj (hrb.trans hb₀.symm)
            · simp [bRow, hRow, hbc] at hlt
            all_goals omega
          rw [hF, Finset.card_singleton]
      have hc1 : (F 1).card =
          if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ s1 = true then 1 else 0 := by
        interval_cases hbc : blkCnt r 1
        · simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro b hb
          have hm : b ∈ Finset.univ.filter (fun b => (r b).1 / 2 = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
          exact Finset.notMem_empty b (Finset.card_eq_zero.mp hbc ▸ hm)
        · cases s1
          · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, and_false,
              Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro b hb
            obtain ⟨hd, hlt⟩ := (Finset.mem_filter.mp hb).2
            rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at hd hlt; simp only at hd hlt
            interval_cases v <;> simp [bRow, hRow, hbc] at hd hlt
          · simp only [Nat.reduceEqDiff, ↓reduceIte, and_self]
            rw [← hbc]; congr 1; ext b
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one,
              and_iff_left_iff_imp]
            intro hd; generalize hrb : r b = x at hd ⊢;
              fin_cases x <;> simp [bRow, hRow, hbc] at hd ⊢
        · simp only [↓reduceIte]
          obtain ⟨b₀, hb₀⟩ := hex_mem 1 2 rfl hbc
          have hF : F 1 = {b₀} := by
            ext b; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one,
              Finset.mem_singleton]
            refine ⟨fun ⟨hd, hlt⟩ => ?_, fun h => by
              subst h
              simp [hb₀, bRow, hRow, hbc]⟩
            rcases hrb : r b with ⟨v, hv⟩; rw [hrb] at hd hlt; dsimp only at hd
            interval_cases v
            · omega
            · omega
            · exact hrinj (hrb.trans hb₀.symm)
            · simp [bRow, hRow, hbc] at hlt
            all_goals omega
          rw [hF, Finset.card_singleton]
      have hc2 : (F 2).card = blkCnt r 2 := by
        simp only [F, blkCnt]; congr 1; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_two, and_iff_left_iff_imp]
        intro hd; generalize hrb : r b = x at hd ⊢;
          fin_cases x <;> simp [bRow, hRow] at hd ⊢
      rw [hc0, hc1, hc2]
    let isFree (b : Fin m) : Prop :=
      (blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0) ∨ (blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1)
    let fSet : Finset (Fin m) := Finset.univ.filter isFree
    let goodU : Finset (Fin m → Fin 8) := Finset.univ.filter fun u => ∀ b : Fin m,
      if blkCnt r 0 = 1 ∧ (r b).1 / 2 = 0 then (u b).1 / 2 = 0
      else if blkCnt r 1 = 1 ∧ (r b).1 / 2 = 1 then (u b).1 / 2 = 1
      else u b = r b
    have hrow_supp : ∀ (x r' : Fin 8) (s0 s1 : Bool), rowSup (bRow x s0 s1) r' →
          (x.1 / 2 < 2 ∧ r'.1 / 2 = x.1 / 2) ∨ (2 ≤ x.1 / 2 ∧ r' = x) := by
      intro x r' s0 s1 hs
      have h0 : rowSup 0 r' → r'.1 / 2 = 0 := by fin_cases r' <;> simp [rowSup]
      have h4 : rowSup 4 r' → r'.1 / 2 = 0 := by fin_cases r' <;> simp [rowSup]
      have h1 : rowSup 1 r' → r'.1 / 2 = 1 := by fin_cases r' <;> simp [rowSup]
      have h5 : rowSup 5 r' → r'.1 / 2 = 1 := by fin_cases r' <;> simp [rowSup]
      have h2 : rowSup 2 r' → r' = 4 := by fin_cases r' <;> simp [rowSup]
      have h3 : rowSup 3 r' → r' = 5 := by fin_cases r' <;> simp [rowSup]
      have h6 : rowSup 6 r' → r' = 6 := by fin_cases r' <;> simp [rowSup]
      have h7 : rowSup 7 r' → r' = 7 := by fin_cases r' <;> simp [rowSup]
      fin_cases x
      · left; refine ⟨by norm_num, ?_⟩; dsimp only [bRow, hRow] at hs;
          by_cases d2 : blkCnt r 0 = 2
        · simp only [d2, ↓reduceIte] at hs; exact h0 hs
        · cases s0 <;> simp only [d2, ↓reduceIte, Bool.false_eq_true] at hs <;> [exact h4 hs;
            exact h0 hs]
      · left; refine ⟨by norm_num, ?_⟩; dsimp only [bRow, hRow] at hs;
          by_cases d2 : blkCnt r 0 = 2
        · simp only [d2, ↓reduceIte] at hs; exact h4 hs
        · cases s0 <;> simp only [d2, ↓reduceIte, Bool.false_eq_true] at hs <;> [exact h4 hs;
            exact h0 hs]
      · left; refine ⟨by norm_num, ?_⟩; dsimp only [bRow, hRow] at hs;
          by_cases d2 : blkCnt r 1 = 2
        · simp only [d2, ↓reduceIte] at hs; exact h1 hs
        · cases s1 <;> simp only [d2, ↓reduceIte, Bool.false_eq_true] at hs <;> [exact h5 hs;
            exact h1 hs]
      · left; refine ⟨by norm_num, ?_⟩; dsimp only [bRow, hRow] at hs;
          by_cases d2 : blkCnt r 1 = 2
        · simp only [d2, ↓reduceIte] at hs; exact h5 hs
        · cases s1 <;> simp only [d2, ↓reduceIte, Bool.false_eq_true] at hs <;> [exact h5 hs;
            exact h1 hs]
      · exact Or.inr ⟨by norm_num, h2 hs⟩
      · exact Or.inr ⟨by norm_num, h3 hs⟩
      · exact Or.inr ⟨by norm_num, h6 hs⟩
      · exact Or.inr ⟨by norm_num, h7 hs⟩
    have hcol : ∀ s0 s1 : Bool,
        (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ s0 = true then 1 else 0) +
        (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ s1 = true then 1 else 0) +
        blkCnt r 2 ≠ k →
        ∑ u ∈ goodU, (∏ b ∈ fSet, matP (bRow (r b) s0 s1) (u b)) *
          (galT wt u : ℂ) = 0 := fun s0 s1 hnek =>
      hdg_col hk1 wt hdet0_ne hdet1_ne r hrinj hex_mem hrow_supp s0 s1
        (hpair _ (by rw [hhol_card]; exact hnek))
    have hbase0 : ∀ (c : Fin 8) (s0 s1 : Bool), blkCnt r 0 = 1 → c.1 / 2 = 0 →
        bRow c s0 s1 = if s0 then 0 else 4 := by
      intro c s0 s1 h0 hc; fin_cases c <;> simp [bRow, hRow, h0] at hc ⊢
    have hbase1 : ∀ (c : Fin 8) (s0 s1 : Bool), blkCnt r 1 = 1 → c.1 / 2 = 1 →
        bRow c s0 s1 = if s1 then 1 else 5 := by
      intro c s0 s1 h1 hc; fin_cases c <;> simp [bRow, hRow, h1] at hc ⊢
    by_cases h1 : blkCnt r 1 = 1
    · obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.mp h1
      have hrb1 : (r b₁).1 / 2 = 1 :=
        (Finset.mem_filter.mp (show b₁ ∈ Finset.univ.filter (fun b =>
          (r b).1 / 2 = (1 : Fin 4).1) by rw [hb₁]; simp)).2
      have huniq1 : ∀ b, (r b).1 / 2 = 1 → b = b₁ := fun b hb =>
        Finset.mem_singleton.mp (hb₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      by_cases h0 : blkCnt r 0 = 1
      · -- d0 = 1 and d1 = 1: eliminate r2 over FieldF2, then r1 over FieldF1!
        obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h0
        have hrb0 : (r b₀).1 / 2 = 0 :=
          (Finset.mem_filter.mp (show b₀ ∈ Finset.univ.filter (fun b =>
            (r b).1 / 2 = (0 : Fin 4).1) by rw [hb₀]; simp)).2
        have huniq0 : ∀ b, (r b).1 / 2 = 0 → b = b₀ := fun b hb =>
          Finset.mem_singleton.mp (hb₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
        have hne01 : b₀ ≠ b₁ := fun e => by rw [e, hrb1] at hrb0; norm_num at hrb0
        let s1 : Bool := if 1 + blkCnt r 2 = k then true else false
        have hnek : (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ true =
          true then 1 else 0) +
            (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ s1 = true then 1 else 0) +
            blkCnt r 2 ≠ k := by
          by_cases hk : 1 + blkCnt r 2 = k
          · simp only [h0, h1, s1, hk, ↓reduceIte, and_self, Nat.reduceEqDiff]; omega
          · simp only [h0, h1, s1, hk, ↓reduceIte, and_self, and_false, Bool.false_eq_true,
              Nat.reduceEqDiff]; omega
        have heq := hcol true s1 hnek
        let mkU (c₀ c₁ : Fin 8) (b : Fin m) : Fin 8 :=
          if b = b₀ then c₀ else if b = b₁ then c₁ else r b
        have hfree : fSet = {b₀, b₁} := by
          ext b; simp only [fSet, isFree, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, h0, h1]
          exact ⟨fun h => h.elim (Or.inl ∘ huniq0 b) (Or.inr ∘ huniq1 b),
            fun h => h.elim (fun e => Or.inl (e ▸ hrb0)) (fun e => Or.inr (e ▸ hrb1))⟩
        have hgood : goodU = (({(0 : Fin 8), 1} : Finset (Fin 8)) ×ˢ ({(2 : Fin 8),
          3} : Finset (Fin 8))).image
            (fun cc : Fin 8 × Fin 8 => mkU cc.1 cc.2) := by
          ext u; simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Prod.exists]
          constructor
          · intro hu
            have hu0 : u b₀ = 0 ∨ u b₀ = 1 := by
              have := hu b₀; simp only [h0, hrb0, and_self, ↓reduceIte] at this
              rcases e : u b₀ with ⟨w, hw⟩; rw [e] at this
              simp only [Fin.ext_iff]; dsimp at this ⊢; omega
            have hu1 : u b₁ = 2 ∨ u b₁ = 3 := by
              have := hu b₁; simp only [h0, h1, hrb1, and_self, ↓reduceIte,
                Nat.reduceEqDiff, and_false] at this
              rcases e : u b₁ with ⟨w, hw⟩; rw [e] at this
              simp only [Fin.ext_iff]; dsimp at this ⊢; omega
            refine ⟨u b₀, u b₁, ⟨hu0, hu1⟩, funext fun b => ?_⟩
            by_cases e0 : b = b₀
            · subst e0; simp [mkU]
            · by_cases e1 : b = b₁
              · subst e1; simp [mkU, e0]
              · have := hu b
                have n0 : (r b).1 / 2 ≠ 0 := fun d => e0 (huniq0 b d)
                have n1 : (r b).1 / 2 ≠ 1 := fun d => e1 (huniq1 b d)
                simp only [n0, n1, and_false, ↓reduceIte] at this;
                  simp only [mkU, if_neg e0, if_neg e1, this]
          · rintro ⟨c₀, c₁, ⟨hc0, hc1⟩, rfl⟩ b
            by_cases e0 : b = b₀
            · subst e0; rcases hc0 with rfl | rfl <;> simp [mkU, h0, hrb0]
            · by_cases e1 : b = b₁
              · subst e1; rcases hc1 with rfl | rfl <;> simp [mkU, e0, h1, hrb1]
              · have n0 : (r b).1 / 2 ≠ 0 := fun d => e0 (huniq0 b d)
                have n1 : (r b).1 / 2 ≠ 1 := fun d => e1 (huniq1 b d)
                simp [mkU, e0, e1, n0, n1]
        have hinjU : Function.Injective (fun cc : Fin 8 × Fin 8 => mkU cc.1 cc.2) := by
          rintro ⟨c₀, c₁⟩ ⟨d₀, d₁⟩ h
          have e0 : c₀ = d₀ := by simpa [mkU] using congrFun h b₀
          have e1 : c₁ = d₁ := by simpa [mkU, hne01.symm] using congrFun h b₁
          exact Prod.ext e0 e1
        rw [hgood, Finset.sum_image (fun _ _ _ _ h => hinjU h), Finset.sum_product] at heq
        simp only [hfree, Finset.prod_pair hne01, mkU, ↓reduceIte, if_neg hne01.symm,
          hbase0 _ true s1 h0 hrb0, hbase1 _ true s1 h1 hrb1] at heq
        rw [Finset.sum_pair (fun h => absurd (congrArg Fin.val h) (by norm_num)),
          Finset.sum_pair (fun h => absurd (congrArg Fin.val h) (by norm_num)),
          Finset.sum_pair (fun h => absurd (congrArg Fin.val h) (by norm_num))] at heq
        let a2 : ℂ := matP 0 0 * (galT wt (mkU 0 2) : ℂ) + matP 0 1 * (galT wt (mkU 1 2) : ℂ)
        let a3 : ℂ := matP 0 0 * (galT wt (mkU 0 3) : ℂ) + matP 0 1 * (galT wt (mkU 1 3) : ℂ)
        have h1eq : matP (if s1 then 1 else 5) 2 * a2 + matP (if s1 then 1 else 5) 3 * a3 = 0 := by
          dsimp [a2, a3, mkU]; linear_combination heq
        have ha2F : a2 ∈ FieldF2 := FieldF2.add_mem
          (FieldF2.mul_mem (matP_0_mem_F2 true 0 (Or.inl rfl))
            (F1_subset_F2 (splitL_subset_F1 (galT wt _).2)))
          (FieldF2.mul_mem (matP_0_mem_F2 true 1 (Or.inr rfl))
            (F1_subset_F2 (splitL_subset_F1 (galT wt _).2)))
        have ha3F : a3 ∈ FieldF2 := FieldF2.add_mem
          (FieldF2.mul_mem (matP_0_mem_F2 true 0 (Or.inl rfl))
            (F1_subset_F2 (splitL_subset_F1 (galT wt _).2)))
          (FieldF2.mul_mem (matP_0_mem_F2 true 1 (Or.inr rfl))
            (F1_subset_F2 (splitL_subset_F1 (galT wt _).2)))
        obtain ⟨ha20, ha30⟩ := matP_block1_eq ha2F ha3F s1 h1eq
        obtain ⟨hg02, hg12⟩ := matP_block0_eq (splitL_subset_F1 (galT wt _).2)
          (splitL_subset_F1 (galT wt _).2) true (by simpa [a2] using ha20)
        obtain ⟨hg03, hg13⟩ := matP_block0_eq (splitL_subset_F1 (galT wt _).2)
          (splitL_subset_F1 (galT wt _).2) true (by simpa [a3] using ha30)
        have hreq : r = mkU (r b₀) (r b₁) := by
          ext b; by_cases e0 : b = b₀
          · subst e0; simp [mkU]
          · by_cases e1 : b = b₁ <;> simp [mkU, e0, e1, hne01.symm]
        have hc0 : r b₀ = 0 ∨ r b₀ = 1 := by
          rcases e : r b₀ with ⟨w, hw⟩; rw [e] at hrb0
          simp only [Fin.ext_iff]; dsimp at hrb0 ⊢; omega
        have hc1 : r b₁ = 2 ∨ r b₁ = 3 := by
          rcases e : r b₁ with ⟨w, hw⟩; rw [e] at hrb1
          simp only [Fin.ext_iff]; dsimp at hrb1 ⊢; omega
        apply Subtype.ext; change (galT wt r : ℂ) = 0; rw [hreq]
        rcases hc0 with e0 | e0 <;> rcases hc1 with e1 | e1 <;> rw [e0, e1] <;> assumption
      · -- d0 ≠ 1 and d1 = 1: eliminate r2 directly!
        let c0 := (if blkCnt r 0 = 2 then 1 else 0) + blkCnt r 2
        let s1 : Bool := if c0 = k then true else false
        have hnek : (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ false =
          true then 1 else 0) +
            (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ s1 = true then 1 else 0) +
            blkCnt r 2 ≠ k := by
          by_cases hk : c0 = k <;> (simp [h1, s1, hk, c0]; try omega)
        have heq := hcol false s1 hnek
        let mkU (c₁ : Fin 8) (b : Fin m) : Fin 8 := if b = b₁ then c₁ else r b
        have hfree : fSet = {b₁} := by
          ext b; simp [fSet, isFree, h0, h1]
          exact ⟨huniq1 b, fun e => e ▸ hrb1⟩
        have hgood : goodU = ({(2 : Fin 8), 3} : Finset (Fin 8)).image mkU := by
          ext u; simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and, h0, false_and,
            ↓reduceIte, h1, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            have hu1 : u b₁ = 2 ∨ u b₁ = 3 := by
              have := hu b₁; rw [if_pos hrb1] at this
              rcases e : u b₁ with ⟨w, hw⟩; rw [e] at this
              simp only [Fin.ext_iff]; dsimp at this ⊢; omega
            refine ⟨u b₁, hu1, funext fun b => ?_⟩
            by_cases e1 : b = b₁
            · subst e1; simp [mkU]
            · have hub := hu b; rw [if_neg (fun d => e1 (huniq1 b d))] at hub; simp [mkU, e1, hub]
          · rintro ⟨c₁, hc1, rfl⟩ b
            by_cases e1 : b = b₁
            · subst e1; rcases hc1 with rfl | rfl <;> simp [mkU, hrb1]
            · simp [mkU, e1, show (r b).1 / 2 ≠ 1 from fun d => e1 (huniq1 b d)]
        rw [hgood, Finset.sum_image (fun c _ d _ h => by simpa [mkU] using congrFun h b₁),
          Finset.sum_pair (fun h => absurd (congrArg Fin.val h) (by norm_num))] at heq
        simp only [hfree, Finset.prod_singleton, mkU, ↓reduceIte,
          hbase1 _ false s1 h1 hrb1] at heq
        obtain ⟨hg2, hg3⟩ := matP_block1_eq (F1_subset_F2 (splitL_subset_F1 (galT wt _).2))
          (F1_subset_F2 (splitL_subset_F1 (galT wt _).2)) s1 heq
        have hreq : r = mkU (r b₁) := by ext b; by_cases e : b = b₁ <;> simp [mkU, e]
        have hc1 : r b₁ = 2 ∨ r b₁ = 3 := by
          rcases e : r b₁ with ⟨w, hw⟩; rw [e] at hrb1
          simp only [Fin.ext_iff]; dsimp at hrb1 ⊢; omega
        apply Subtype.ext; change (galT wt r : ℂ) = 0; rw [hreq]
        rcases hc1 with e | e <;> rw [e] <;> assumption
    · by_cases h0 : blkCnt r 0 = 1
      · -- d0 = 1 and d1 ≠ 1: eliminate r1 directly!
        obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h0
        have hrb0 : (r b₀).1 / 2 = 0 :=
          (Finset.mem_filter.mp (show b₀ ∈ Finset.univ.filter (fun b =>
            (r b).1 / 2 = (0 : Fin 4).1) by rw [hb₀]; simp)).2
        have huniq0 : ∀ b, (r b).1 / 2 = 0 → b = b₀ := fun b hb =>
          Finset.mem_singleton.mp (hb₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
        let c1 := (if blkCnt r 1 = 2 then 1 else 0) + blkCnt r 2
        let s0 : Bool := if c1 = k then true else false
        have hnek : (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ s0 = true then 1 else 0) +
            (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ false = true then 1 else 0) +
            blkCnt r 2 ≠ k := by
          by_cases hk : c1 = k <;> (simp [h0, s0, hk, c1]; try omega)
        have heq := hcol s0 false hnek
        let mkU (c₀ : Fin 8) (b : Fin m) : Fin 8 := if b = b₀ then c₀ else r b
        have hfree : fSet = {b₀} := by
          ext b; simp only [fSet, isFree, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, h0, h1, false_and, or_false, true_and]
          exact ⟨huniq0 b, fun e => e ▸ hrb0⟩
        have hgood : goodU = ({(0 : Fin 8), 1} : Finset (Fin 8)).image mkU := by
          ext u; simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and, h0, true_and,
            h1, false_and, ↓reduceIte, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            have hu0 : u b₀ = 0 ∨ u b₀ = 1 := by
              have := hu b₀; rw [if_pos hrb0] at this
              rcases e : u b₀ with ⟨w, hw⟩; rw [e] at this
              simp only [Fin.ext_iff]; dsimp at this ⊢; omega
            refine ⟨u b₀, hu0, funext fun b => ?_⟩
            by_cases e0 : b = b₀
            · subst e0; simp [mkU]
            · have hub := hu b; rw [if_neg (fun d => e0 (huniq0 b d))] at hub; simp [mkU, e0, hub]
          · rintro ⟨c₀, hc0, rfl⟩ b
            by_cases e0 : b = b₀
            · subst e0; rcases hc0 with rfl | rfl <;> simp [mkU, hrb0]
            · simp [mkU, e0, show (r b).1 / 2 ≠ 0 from fun d => e0 (huniq0 b d)]
        rw [hgood, Finset.sum_image (fun c _ d _ h => by simpa [mkU] using congrFun h b₀),
          Finset.sum_pair (fun h => absurd (congrArg Fin.val h) (by norm_num))] at heq
        simp only [hfree, Finset.prod_singleton, mkU, ↓reduceIte,
          hbase0 _ s0 false h0 hrb0] at heq
        obtain ⟨hg0, hg1⟩ := matP_block0_eq (splitL_subset_F1 (galT wt _).2)
          (splitL_subset_F1 (galT wt _).2) s0 heq
        have hreq : r = mkU (r b₀) := by ext b; by_cases e : b = b₀ <;> simp [mkU, e]
        have hc0 : r b₀ = 0 ∨ r b₀ = 1 := by
          rcases e : r b₀ with ⟨w, hw⟩; rw [e] at hrb0
          simp only [Fin.ext_iff]; dsimp at hrb0 ⊢; omega
        apply Subtype.ext; change (galT wt r : ℂ) = 0; rw [hreq]
        rcases hc0 with e | e <;> rw [e] <;> assumption
      · -- d0 ∈ {0, 2}, d1 ∈ {0, 2}, d2 ≠ d3: single term collapses directly!
        have hd23 : blkCnt r 2 ≠ blkCnt r 3 := (hcond.resolve_left h0).resolve_left h1
        have hnek : (if blkCnt r 0 = 2 then 1 else if blkCnt r 0 = 1 ∧ false =
          true then 1 else 0) + (if blkCnt r 1 = 2 then 1 else if blkCnt r 1 = 1 ∧ false =
              true then 1 else 0) +
            blkCnt r 2 ≠ k := by
          have : m = 2 * k := rfl
          split_ifs <;> omega
        have heq := hcol false false hnek
        have hfree : fSet = ∅ := by ext b; simp [fSet, isFree, h0, h1]
        have hgood : goodU = {r} := by
          ext u; simp [goodU, h0, h1, funext_iff]
        rw [hgood, hfree, Finset.sum_singleton, Finset.prod_empty, one_mul] at heq
        exact Subtype.ext heq
  have hall : ∀ r : Fin m → Fin 8, galT wt r = 0 := fun r => by
    by_cases hrinj : Function.Injective r
    · by_cases hc : blkCnt r 0 = 1 ∨ blkCnt r 1 = 1 ∨ blkCnt r 2 ≠ blkCnt r 3
      · exact hdirect r hrinj hc
      · push Not at hc
        obtain ⟨h0, h1, h23⟩ := hc
        have hd0 := blockCount_le_two hrinj 0
        have hd1 := blockCount_le_two hrinj 1
        have hdsum : blkCnt r 0 + blkCnt r 1 + blkCnt r 2 + blkCnt r 3 = 2 * k := sum_blockCount r
        have hneq : blkCnt r 0 ≠ blkCnt r 2 ∨ blkCnt r 1 ≠ blkCnt r 2 := by omega
        rcases hneq with h02 | h12
        · obtain ⟨τ, hτ⟩ := exists_gal_of_perm (Equiv.swap 0 2)
          apply τ.injective
          rw [map_zero, galTensor_aut wt _ τ hτ]
          refine hdirect _ ((liftPerm8_injective _).comp hrinj) (Or.inr (Or.inr ?_))
          rw [blockCount_liftPerm8, blockCount_liftPerm8]
          rw [Equiv.symm_swap, show (Equiv.swap (0 : Fin 4) 2) 2 = 0 from rfl,
            show (Equiv.swap (0 : Fin 4) 2) 3 = 3 from rfl, ← h23]; exact h02
        · obtain ⟨τ, hτ⟩ := exists_gal_of_perm (Equiv.swap 1 2)
          apply τ.injective
          rw [map_zero, galTensor_aut wt _ τ hτ]
          refine hdirect _ ((liftPerm8_injective _).comp hrinj) (Or.inr (Or.inr ?_))
          rw [blockCount_liftPerm8, blockCount_liftPerm8]
          rw [Equiv.symm_swap, show (Equiv.swap (1 : Fin 4) 2) 2 = 1 from rfl,
            show (Equiv.swap (1 : Fin 4) 2) 3 = 3 from rfl, ← h23]; exact h12
    · exact galTensor_eq_zero_of_not_injective wt hrinj
  obtain ⟨U, hU⟩ := matG_isUnit
  let Ginv : Matrix (Fin 8) (Fin 8) ℂ := ↑U⁻¹
  have hmul : Ginv * matG.map (algebraMap SpL ℂ) = 1 := by rw [← hU, Units.inv_mul]
  ext t₀
  have h0 : ∑ r : Fin m → Fin 8, (∏ b : Fin m, Ginv (t₀.1 b) (r b)) * (galT wt r : ℂ) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [hall r]; simp
  have hlhs : (∑ r : Fin m → Fin 8, (∏ b : Fin m, Ginv (t₀.1 b) (r b)) * (galT wt r : ℂ)) =
      (wt t₀ : ℂ) := by
    simp_rw [splitL_coe_galTensor, Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach : ∀ t : {t : Fin m → Fin 8 // StrictMono t},
        (∑ r : Fin m → Fin 8, (∏ b : Fin m, Ginv (t₀.1 b) (r b)) *
          ((wt t : ℂ) * (Matrix.of fun a b : Fin m => (matG (r b) (t.1 a) : ℂ)).det)) =
        if t₀ = t then (wt t : ℂ) else 0 := fun t => by
      calc (∑ r : Fin m → Fin 8, (∏ b : Fin m, Ginv (t₀.1 b) (r b)) *
              ((wt t : ℂ) * (Matrix.of fun a b : Fin m => (matG (r b) (t.1 a) : ℂ)).det))
          = (wt t : ℂ) * ∑ r : Fin m → Fin 8, (∏ b : Fin m, Ginv (t₀.1 b) (r b)) *
              (Matrix.of fun a b : Fin m => (matG (r b) (t.1 a) : ℂ)).det := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (wt t : ℂ) * (Matrix.of fun a b : Fin m =>
              ∑ r : Fin 8, Ginv (t₀.1 b) r * (matG r (t.1 a) : ℂ)).det := by
              rw [det_col_sum_expand]
        _ = (wt t : ℂ) * (Matrix.of fun a b : Fin m =>
              if t.1 a = t₀.1 b then (1 : ℂ) else 0).det := by
              congr 2; ext a b
              have hc := congrFun (congrFun hmul (t₀.1 b)) (t.1 a)
              simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hc
        _ = if t₀ = t then (wt t : ℂ) else 0 := by
              rw [delta_det_strictMono t₀.2 t.2]
              by_cases h : t₀ = t
              · subst h; simp
              · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, mul_zero]
    exact (Finset.sum_congr rfl fun t _ => heach t).trans (by simp)
  rw [hlhs] at h0
  exact_mod_cast h0

/-! ### Section 3. The compact Kähler 4-tori `KM` and `KN` on `Tor8 = ℝ⁸ / ℤ⁸` and the
diffeomorphisms `ν` (symplectomorphism), `φ` (biholomorphism), and `χ` (orientation-preserving
isometry) -/

private def isIntVec {m : ℕ} (v : Fin m → ℝ) : Prop := ∀ i : Fin m, ∃ z : ℤ, v i = (z : ℝ)

private lemma isIntVec_zero (m : ℕ) : isIntVec (0 : Fin m → ℝ) := fun _ => ⟨0, by simp⟩

private lemma isIntVec_neg {m : ℕ} {v : Fin m → ℝ} (hv : isIntVec v) : isIntVec (-v) :=
  fun i => let ⟨z, hz⟩ := hv i; ⟨-z, by simp [hz]⟩

private lemma isIntVec_add {m : ℕ} {u v : Fin m → ℝ} (hu : isIntVec u) (hv : isIntVec v) :
    isIntVec (u + v) :=
  fun i => let ⟨a, ha⟩ := hu i; let ⟨b, hb⟩ := hv i; ⟨a + b, by simp [ha, hb]⟩

private lemma isIntVec_sub {m : ℕ} {u v : Fin m → ℝ} (hu : isIntVec u) (hv : isIntVec v) :
    isIntVec (u - v) := by
  rw [sub_eq_add_neg]; exact isIntVec_add hu (isIntVec_neg hv)

private lemma isIntVec_eq_zero_of_abs_lt_one {m : ℕ} {v : Fin m → ℝ} (hv : isIntVec v)
    (hlt : ∀ i, |v i| < 1) : v = 0 := by
  ext i; obtain ⟨z, hz⟩ := hv i
  have h1 : |(z : ℝ)| < 1 := hz ▸ hlt i
  have hz0 : z = 0 := by
    have := abs_lt.mp (show |z| < 1 by exact_mod_cast h1)
    omega
  simp [hz, hz0]

private lemma isIntVec_const_of_continuous {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {m : ℕ} {g : X → Fin m → ℝ} (hgc : Continuous g) (hgi : ∀ x, isIntVec (g x))
    (x₀ : X) : ∀ x, g x = g x₀ := by
  intro x; ext i
  have hci : Continuous (fun y => g y i) := (continuous_apply i).comp hgc
  have hopen : ∀ z : ℤ, IsOpen {y : X | g y i = (z : ℝ)} := fun z => by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    filter_upwards [hci.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g y i) one_pos)]
      with w hw
    obtain ⟨zw, hzw⟩ := hgi w i
    have hd : |(zw : ℝ) - (z : ℝ)| < 1 := by
      simpa [Real.dist_eq, hzw, (show g y i = (z : ℝ) from hy)] using hw
    have hzeq : zw = z := by
      have := abs_lt.mp (show |zw - z| < 1 by exact_mod_cast hd)
      omega
    rw [hzw, hzeq]
  obtain ⟨z₀, hz₀⟩ := hgi x₀ i
  have hcl : IsClosed {y : X | g y i = (z₀ : ℝ)} := by
    rw [← isOpen_compl_iff]
    have hc : {y : X | g y i = (z₀ : ℝ)}ᶜ = ⋃ z ∈ ({z : ℤ | z ≠ z₀}), {y : X | g y i = (z : ℝ)} :=
      by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_iUnion, exists_prop]
      obtain ⟨z, hz⟩ := hgi y i
      exact ⟨fun h => ⟨z, fun e => h (hz.trans (e ▸ rfl)), hz⟩,
        fun ⟨z, hne, hy⟩ h => hne (Int.cast_injective (hy.symm.trans h))⟩
    rw [hc]; exact isOpen_biUnion fun z _ => hopen z
  have huniv : {y : X | g y i = (z₀ : ℝ)} = Set.univ := IsClopen.eq_univ ⟨hcl, hopen z₀⟩ ⟨x₀, hz₀⟩
  have hx : g x i = (z₀ : ℝ) := Set.eq_univ_iff_forall.mp huniv x
  rw [hx, hz₀]

private def intLatSetoid (m : ℕ) : Setoid (Fin m → ℝ) where
  r x y := isIntVec (x - y)
  iseqv :=
    { refl := fun x => by simpa using isIntVec_zero m
      symm := fun {x y} h => by simpa [neg_sub] using isIntVec_neg h
      trans := fun {x y z} h1 h2 => by
        simpa [sub_add_sub_cancel] using isIntVec_add h1 h2 }

private def Torus (m : ℕ) : Type := Quotient (intLatSetoid m)

private instance (m : ℕ) : TopologicalSpace (Torus m) := instTopologicalSpaceQuotient

private def mkT {m : ℕ} (x : Fin m → ℝ) : Torus m := Quotient.mk (intLatSetoid m) x

private lemma mkT_eq {m : ℕ} {x y : Fin m → ℝ} : mkT x = mkT y ↔ isIntVec (x - y) := Quotient.eq

private lemma mkTorus_surjective (m : ℕ) : Function.Surjective (@mkT m) := Quotient.mk_surjective

private lemma cont_mkT (m : ℕ) : Continuous (@mkT m) := continuous_coinduced_rng

private lemma isOpenMap_mkTorus (m : ℕ) : IsOpenMap (@mkT m) := by
  intro U hU
  change IsOpen (mkT ⁻¹' (mkT '' U))
  have hpre : mkT ⁻¹' (mkT '' U) =
      ⋃ z : Fin m → ℤ, (fun x : Fin m → ℝ => x + fun i => (z i : ℝ)) ⁻¹' U := by
    ext x; simp only [mem_preimage, mem_image, mkT_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨fun i => Classical.choose (hxy i), ?_⟩
      convert hy using 1; ext i
      have hi := Classical.choose_spec (hxy i)
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    · rintro ⟨z, hz⟩
      exact ⟨x + fun i => (z i : ℝ), hz, fun i => ⟨z i, by simp⟩⟩
  rw [hpre]; exact isOpen_iUnion fun z => hU.preimage (continuous_id.add continuous_const)

private lemma mkTorus_add_int {m : ℕ} (x : Fin m → ℝ) (z : Fin m → ℤ) :
    mkT (x + fun i => (z i : ℝ)) = mkT x :=
  mkT_eq.mpr fun i => ⟨z i, by simp⟩

private instance torus_t2 (m : ℕ) : T2Space (Torus m) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, rfl⟩ := mkTorus_surjective m p
  obtain ⟨y, rfl⟩ := mkTorus_surjective m q
  have hni : ¬ isIntVec (x - y) := fun h => hpq (mkT_eq.mpr h)
  simp only [isIntVec, not_forall] at hni
  obtain ⟨i₀, hi₀⟩ := hni
  let d : ℝ := x i₀ - y i₀
  let r : ℝ := min (d - Int.floor d) (Int.floor d + 1 - d)
  have hr_pos : 0 < r := lt_min
    (sub_pos.mpr ((Int.floor_le d).lt_of_ne fun e => hi₀ ⟨Int.floor d, e.symm⟩))
    (sub_pos.mpr ((Int.lt_floor_add_one d)))
  have hδ : 0 < r / 3 := by linarith
  refine ⟨mkT '' ball x (r / 3), mkT '' ball y (r / 3),
    isOpenMap_mkTorus m _ isOpen_ball, isOpenMap_mkTorus m _ isOpen_ball,
    ⟨x, mem_ball_self hδ, rfl⟩, ⟨y, mem_ball_self hδ, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', heq⟩
  obtain ⟨z, hz⟩ := (mkT_eq.mp heq.symm) i₀
  have hdx : |x' i₀ - x i₀| < r / 3 :=
    lt_of_le_of_lt (norm_le_pi_norm (x' - x) i₀) (by simpa [dist_eq_norm] using hx')
  have hdy : |y' i₀ - y i₀| < r / 3 :=
    lt_of_le_of_lt (norm_le_pi_norm (y' - y) i₀) (by simpa [dist_eq_norm] using hy')
  have hdz : |d - (z : ℝ)| < r := by
    have hdeq : d - (z : ℝ) = (x i₀ - x' i₀) + (y' i₀ - y i₀) := by
      have h1 : (z : ℝ) = x' i₀ - y' i₀ := hz.symm
      calc d - (z : ℝ) = (x i₀ - y i₀) - (z : ℝ) := rfl
        _ = (x i₀ - y i₀) - (x' i₀ - y' i₀) := by rw [h1]
        _ = (x i₀ - x' i₀) + (y' i₀ - y i₀) := by ring
    rw [abs_lt] at hdx hdy; rw [hdeq, abs_lt]; constructor <;> linarith
  have hle1 : r ≤ d - Int.floor d := min_le_left _ _
  have hle2 : r ≤ Int.floor d + 1 - d := min_le_right _ _
  rw [abs_lt] at hdz
  by_cases hzf : z ≤ Int.floor d
  · have : (z : ℝ) ≤ (Int.floor d : ℝ) := by exact_mod_cast hzf
    linarith
  · have : (Int.floor d : ℝ) + 1 ≤ (z : ℝ) := by
      have : Int.floor d + 1 ≤ z := by omega
      exact_mod_cast this
    linarith

private instance tor_sc (m : ℕ) : SecondCountableTopology (Torus m) := by
  obtain ⟨B, hBc, hBn, hBb⟩ := TopologicalSpace.exists_countable_basis (Fin m → ℝ)
  have htb : TopologicalSpace.IsTopologicalBasis ((fun U => (@mkT m) '' U) '' B) :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun W hW => by
        rcases hW with ⟨U, hUB, rfl⟩
        exact isOpenMap_mkTorus m U (hBb.isOpen hUB))
      (fun p W hp hW => by
        obtain ⟨x, rfl⟩ := mkTorus_surjective m p
        obtain ⟨U, hUB, hxU, hUW⟩ := hBb.exists_subset_of_mem_open hp (hW.preimage (cont_mkT m))
        exact ⟨mkT '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUW⟩)
  exact ⟨⟨_, hBc.image _, htb.eq_generateFrom⟩⟩

private instance tor_cmp (m : ℕ) : CompactSpace (Torus m) := by
  refine ⟨?_⟩
  let Q : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Icc (0 : ℝ) 1
  have hQc : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hsurj : mkT '' Q = Set.univ := Set.eq_univ_of_forall fun p => by
    obtain ⟨x, rfl⟩ := mkTorus_surjective m p
    refine ⟨fun i => Int.fract (x i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      mkT_eq.mpr fun i =>
        ⟨-Int.floor (x i), by simp only [Pi.sub_apply, Int.fract, Int.cast_neg]; ring⟩⟩
  rw [← hsurj]; exact hQc.image (cont_mkT m)

private instance tor_con (m : ℕ) : ConnectedSpace (Torus m) := @ConnectedSpace.mk (Torus m) _
    ⟨by
      rw [← Set.range_eq_univ.mpr (mkTorus_surjective m)]
      exact isPreconnected_range (cont_mkT m)⟩
    ⟨mkT 0⟩

private abbrev Tor8 : Type := Torus 8

private def euc8 : EucSpace 4 ≃L[ℝ] (Fin 8 → ℝ) := EuclideanSpace.equiv (Fin 8) ℝ

private lemma euc8_coord_le_norm (y : EucSpace 4) (i : Fin 8) :
    |euc8 y i| ≤ ‖y‖ := by
  simpa [euc8] using PiLp.norm_apply_le y i

private lemma mkTorus8_injOn_ball (p₀ : Fin 8 → ℝ) :
    InjOn (fun y : EucSpace 4 => mkT (p₀ + euc8 y)) (ball 0 (1 / 3)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hnorm : ‖y₁ - y₂‖ < 1 := by
    have h1 : ‖y₁‖ < 1 / 3 := by simpa using hy₁
    have h2 : ‖y₂‖ < 1 / 3 := by simpa using hy₂
    linarith [norm_sub_le y₁ y₂]
  have hsub : euc8 (y₁ - y₂) = 0 := isIntVec_eq_zero_of_abs_lt_one
      (by simpa [map_sub] using mkT_eq.mp heq)
      (fun i => lt_of_le_of_lt (euc8_coord_le_norm (y₁ - y₂) i) hnorm)
  exact sub_eq_zero.mp (euc8.injective (hsub.trans euc8.map_zero.symm))

private def t8Ch (p₀ : Fin 8 → ℝ) : OpenPartialHomeomorph Tor8 (EucSpace 4) := by
  let emb : EucSpace 4 → Tor8 := fun y => mkT (p₀ + euc8 y)
  let B : Set (EucSpace 4) := ball 0 (1 / 3)
  have hemb_cont : Continuous emb := (cont_mkT 8).comp (continuous_const.add euc8.continuous)
  have hemb_open : ∀ V ⊆ B, IsOpen V → IsOpen (emb '' V) := fun V _ hV => by
    have heq : emb '' V = mkT '' ((fun x => x - p₀) ⁻¹' (euc8.symm ⁻¹' V)) := by
      ext q; simp only [emb, mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hq⟩ => ⟨p₀ + euc8 y, by simpa using hy, hq⟩,
        fun ⟨x, hx, hq⟩ => ⟨euc8.symm (x - p₀), hx, by simp [hq]⟩⟩
    rw [heq]; exact isOpenMap_mkTorus 8 _
      ((hV.preimage euc8.symm.continuous).preimage (continuous_id.sub continuous_const))
  have hinj : InjOn emb B := mkTorus8_injOn_ball p₀
  classical
  let inv : Tor8 → EucSpace 4 := fun q => if h : q ∈ emb '' B then Classical.choose h else 0
  have hleft : ∀ q ∈ emb '' B, emb (inv q) = q := fun q hq => by
    simp only [inv, dif_pos hq]; exact (Classical.choose_spec hq).2
  have hmem : ∀ q ∈ emb '' B, inv q ∈ B := fun q hq => by
    simp only [inv, dif_pos hq]; exact (Classical.choose_spec hq).1
  have hright : ∀ y ∈ B, inv (emb y) = y := fun y hy =>
    hinj (hmem _ ⟨y, hy, rfl⟩) hy (hleft _ ⟨y, hy, rfl⟩)
  exact
    { toFun := inv, invFun := emb, source := emb '' B, target := B, map_source' := hmem
      map_target' := fun y hy => ⟨y, hy, rfl⟩
      left_inv' := fun q hq => by
        obtain ⟨y, hy, rfl⟩ := hq; rw [hright y hy]
      right_inv' := hright
      open_source := hemb_open B Set.Subset.rfl isOpen_ball
      open_target := isOpen_ball
      continuousOn_toFun := continuousOn_open_iff (hemb_open B Set.Subset.rfl isOpen_ball)
        |>.mpr fun V hV => by
          have hpeq : emb '' B ∩ inv ⁻¹' V = emb '' (B ∩ V) := by
            ext q; constructor
            · rintro ⟨hq, hqV⟩
              exact ⟨inv q, ⟨hmem q hq, hqV⟩, hleft q hq⟩
            · rintro ⟨y, ⟨hyB, hyV⟩, rfl⟩
              exact ⟨⟨y, hyB, rfl⟩, show inv (emb y) ∈ V by rwa [hright y hyB]⟩
          rw [hpeq]; exact hemb_open (B ∩ V) Set.inter_subset_left (isOpen_ball.inter hV)
      continuousOn_invFun := hemb_cont.continuousOn }

private lemma t8Ch_symm (p₀ : Fin 8 → ℝ) (y : EucSpace 4) :
    (t8Ch p₀).symm y = mkT (p₀ + euc8 y) := rfl

private lemma torus8Chart_target (p₀ : Fin 8 → ℝ) : (t8Ch p₀).target = ball 0 (1 / 3) := rfl

private lemma mem_torus8Chart_source (p₀ : Fin 8 → ℝ) : mkT p₀ ∈ (t8Ch p₀).source :=
  ⟨0, mem_ball_self (by norm_num), by simp⟩

private lemma torus8Chart_self (p₀ : Fin 8 → ℝ) :
    t8Ch p₀ (mkT p₀) = 0 := by
  simpa [t8Ch_symm] using (t8Ch p₀).right_inv (show (0 : EucSpace 4) ∈ ball 0 (1 / 3) by simp)

private lemma torus8Chart_apply_add (p₀ : Fin 8 → ℝ) {y : EucSpace 4}
    (hy : y ∈ ball (0 : EucSpace 4) (1 / 3)) :
    t8Ch p₀ (mkT (p₀ + euc8 y)) = y :=
  (t8Ch p₀).right_inv hy

private lemma torus8Chart_trans_eq_add (p₁ p₂ : Fin 8 → ℝ) {y₀ : EucSpace 4}
    (hy₀ : y₀ ∈ ((t8Ch p₁).symm ≫ₕ t8Ch p₂).source) :
    ∃ c : EucSpace 4, ∀ᶠ y in nhds y₀,
      ((t8Ch p₁).symm ≫ₕ t8Ch p₂) y = y + c := by
  let tr := (t8Ch p₁).symm ≫ₕ t8Ch p₂
  obtain ⟨hy0_open, hcont⟩ : IsOpen tr.source ∧ ContinuousOn tr tr.source :=
    ⟨tr.open_source, tr.continuousOn⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hy0_open y₀ hy₀
  have hint : ∀ y ∈ ball y₀ r, isIntVec (p₁ - p₂ + euc8 (y - tr y)) := fun y hy => by
    have hmem := hball hy
    have heq : mkT (p₂ + euc8 (tr y)) = mkT (p₁ + euc8 y) := (t8Ch p₂).left_inv hmem.2
    intro i; obtain ⟨z, hz⟩ := mkT_eq.mp heq.symm i
    refine ⟨z, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, map_sub] at hz ⊢; linarith
  let g : ball y₀ r → Fin 8 → ℝ := fun y => p₁ - p₂ + euc8 (y.1 - tr y.1)
  have hgc : Continuous g := continuous_const.add (euc8.continuous.comp
    (continuous_subtype_val.sub (hcont.comp_continuous continuous_subtype_val
      fun y => hball y.2)))
  have : PreconnectedSpace (ball y₀ r) :=
    Subtype.preconnectedSpace (convex_ball y₀ r).isPreconnected
  have hconst := isIntVec_const_of_continuous hgc (fun y => hint y.1 y.2)
    ⟨y₀, mem_ball_self hr_pos⟩
  refine ⟨tr y₀ - y₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y₀ hr_pos] with y hy
  have he := hconst ⟨y, hy⟩
  have hlin : euc8 (y - tr y) = euc8 (y₀ - tr y₀) := by
    ext i; have := congrFun he i; dsimp [g] at this; linarith
  have hveq : y - tr y = y₀ - tr y₀ := euc8.injective hlin
  exact eq_add_of_sub_eq' (by
    calc tr y - y = -(y - tr y) := (neg_sub y (tr y)).symm
      _ = -(y₀ - tr y₀) := by rw [hveq]
      _ = tr y₀ - y₀ := neg_sub y₀ (tr y₀))

private def t8Rep (p : Tor8) : Fin 8 → ℝ := Classical.choose (mkTorus_surjective 8 p)

private lemma mkTorus_torus8Rep (p : Tor8) : mkT (t8Rep p) = p :=
  Classical.choose_spec (mkTorus_surjective 8 p)

private instance t8CS : ChartedSpace (EucSpace 4) Tor8 where
  atlas := Set.range t8Ch
  chartAt p := t8Ch (t8Rep p)
  mem_chart_source p := by
    have := mem_torus8Chart_source (t8Rep p)
    rwa [mkTorus_torus8Rep] at this
  chart_mem_atlas p := ⟨t8Rep p, rfl⟩

private lemma torus8_chartAt (p : Tor8) : chartAt (EucSpace 4) p = t8Ch (t8Rep p) := rfl

private instance t8HG : HasGroupoid Tor8 (contDiffGroupoid (⊤ : ℕ∞) (eucModel 4)) where
  compatible := by
    rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid, eucModel,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
        range_id, inter_univ]
    refine ⟨?_, ?_⟩
    · intro y₀ hy₀
      obtain ⟨c, hc⟩ := torus8Chart_trans_eq_add p₁ p₂ hy₀
      exact (((contDiff_id.add contDiff_const).contDiffAt (x := y₀)).congr_of_eventuallyEq hc)
        |>.contDiffWithinAt
    · intro y₀ hy₀
      obtain ⟨c, hc⟩ := torus8Chart_trans_eq_add p₂ p₁ hy₀
      exact (((contDiff_id.add contDiff_const).contDiffAt (x := y₀)).congr_of_eventuallyEq hc)
        |>.contDiffWithinAt

private instance t8IM : IsManifold (eucModel 4) (⊤ : ℕ∞) Tor8 := ⟨⟩

private lemma mfd_t8Ch_symm (p₀ : Fin 8 → ℝ) {y : EucSpace 4}
    (hy : y ∈ ball (0 : EucSpace 4) (1 / 3)) :
    mfderiv (eucModel 4) (eucModel 4) (t8Ch p₀).symm y =
      ContinuousLinearMap.id ℝ (EucSpace 4) := by
  let p := (t8Ch p₀).symm y
  have hy_src : y ∈ ((t8Ch p₀).symm ≫ₕ t8Ch (t8Rep p)).source :=
    ⟨hy, by change p ∈ (chartAt (EucSpace 4) p).source; exact mem_chart_source _ p⟩
  obtain ⟨c, hc⟩ := torus8Chart_trans_eq_add p₀ (t8Rep p) hy_src
  have hhas0 : HasFDerivAt (fun z : EucSpace 4 => z + c)
      (ContinuousLinearMap.id ℝ (EucSpace 4)) y := by
    exact (hasFDerivAt_id y).add_const c
  have hhas : HasFDerivAt ((t8Ch p₀).symm ≫ₕ t8Ch (t8Rep p))
      (ContinuousLinearMap.id ℝ (EucSpace 4)) y := hhas0.congr_of_eventuallyEq hc
  have hmd : MDifferentiableAt (eucModel 4) (eucModel 4) (t8Ch p₀).symm y := by
    rw [mdifferentiableAt_iff_of_mem_source (mem_chart_source _ y) (mem_chart_source _ p)]
    exact ⟨(t8Ch p₀).continuousOn_invFun.continuousAt (isOpen_ball.mem_nhds hy),
      hhas.differentiableAt.differentiableWithinAt⟩
  rw [show mfderiv (eucModel 4) (eucModel 4) (t8Ch p₀).symm y =
    fderivWithin ℝ (writtenInExtChartAt (eucModel 4) (eucModel 4) y (t8Ch p₀).symm)
      (Set.range (eucModel 4)) (extChartAt (eucModel 4) y y) from if_pos hmd]
  rw [show Set.range (eucModel 4) = Set.univ from range_id, fderivWithin_univ]; exact hhas.fderiv

private lemma mfd_t8Ch (p₀ : Fin 8 → ℝ) {p : Tor8} (hp : p ∈ (t8Ch p₀).source) :
    mfderiv (eucModel 4) (eucModel 4) (t8Ch p₀) p =
      ContinuousLinearMap.id ℝ (EucSpace 4) := by
  have hp_src : t8Ch (t8Rep p) p ∈ ((t8Ch (t8Rep p)).symm ≫ₕ t8Ch p₀).source :=
    ⟨mem_chart_target (EucSpace 4) p, by
      show (chartAt (EucSpace 4) p).symm (chartAt (EucSpace 4) p p) ∈ (t8Ch p₀).source
      rwa [(chartAt (EucSpace 4) p).left_inv (mem_chart_source _ p)]⟩
  obtain ⟨c, hc⟩ := torus8Chart_trans_eq_add (t8Rep p) p₀ hp_src
  have hhas0 : HasFDerivAt (fun z : EucSpace 4 => z + c)
      (ContinuousLinearMap.id ℝ (EucSpace 4)) (t8Ch (t8Rep p) p) := by
    exact (hasFDerivAt_id (t8Ch (t8Rep p) p)).add_const c
  have hhas : HasFDerivAt ((t8Ch (t8Rep p)).symm ≫ₕ t8Ch p₀)
      (ContinuousLinearMap.id ℝ (EucSpace 4)) (t8Ch (t8Rep p) p) :=
    hhas0.congr_of_eventuallyEq hc
  have hmd : MDifferentiableAt (eucModel 4) (eucModel 4) (t8Ch p₀) p := by
    rw [mdifferentiableAt_iff_of_mem_source (mem_chart_source _ p) (mem_chart_source _ _)]
    exact ⟨(t8Ch p₀).continuousOn.continuousAt
      ((t8Ch p₀).open_source.mem_nhds hp), hhas.differentiableAt.differentiableWithinAt⟩
  rw [show mfderiv (eucModel 4) (eucModel 4) (t8Ch p₀) p =
    fderivWithin ℝ (writtenInExtChartAt (eucModel 4) (eucModel 4) p (t8Ch p₀))
      (Set.range (eucModel 4)) (extChartAt (eucModel 4) p p) from if_pos hmd]
  rw [show Set.range (eucModel 4) = Set.univ from range_id, fderivWithin_univ]; exact hhas.fderiv

private lemma torus8_covered_local {F : (Fin 8 → ℝ) → (Fin 8 → ℝ)} {f : Tor8 → Tor8}
    (hcov : ∀ x, f (mkT x) = mkT (F x)) (x₀ : Fin 8 → ℝ)
    (hFc : ContinuousAt F x₀) :
    ∀ᶠ y in nhds (chartAt (EucSpace 4) (mkT x₀) (mkT x₀)), chartAt (EucSpace 4) (f (mkT x₀))
        (f ((chartAt (EucSpace 4) (mkT x₀)).symm y)) =
      chartAt (EucSpace 4) (f (mkT x₀)) (mkT (F x₀)) +
        euc8.symm (F (x₀ + euc8 (y - chartAt (EucSpace 4) (mkT x₀) (mkT x₀))) -
          F x₀) := by
  let p := mkT x₀
  let q := f p
  let y₀ := chartAt (EucSpace 4) p p
  let z₀ := chartAt (EucSpace 4) q (mkT (F x₀))
  have hy₀ : y₀ ∈ ball (0 : EucSpace 4) (1 / 3) := mem_chart_target (EucSpace 4) p
  have hz₀ : z₀ ∈ ball (0 : EucSpace 4) (1 / 3) := by
    dsimp only [z₀]; rw [← hcov x₀]; exact mem_chart_target (EucSpace 4) q
  have hk_int : isIntVec (t8Rep p + euc8 y₀ - x₀) :=
    mkT_eq.mp ((chartAt (EucSpace 4) p).left_inv (mem_chart_source _ p))
  have hl_int : isIntVec (F x₀ - (t8Rep q + euc8 z₀)) := mkT_eq.mp (by
      have : (chartAt (EucSpace 4) q).symm z₀ = mkT (F x₀) := by
        dsimp only [z₀, q, p]; rw [← hcov x₀]
        exact (chartAt (EucSpace 4) q).left_inv (mem_chart_source _ q)
      exact this.symm)
  let δ : ℝ := (1 / 3 - ‖z₀‖) / 2
  have hδ : 0 < δ := by
    have : ‖z₀‖ < 1 / 3 := by simpa using hz₀
    dsimp [δ]; linarith
  let g : EucSpace 4 → EucSpace 4 := fun y => euc8.symm (F (x₀ + euc8 (y - y₀)) - F x₀)
  have hgc : ContinuousAt g y₀ := euc8.symm.continuous.continuousAt.comp
      ((ContinuousAt.comp (g := F) (f := fun y : EucSpace 4 => x₀ + euc8 (y - y₀))
        (by simpa using hFc)
        ((continuous_const.add (euc8.continuous.comp
          (continuous_id.sub continuous_const))).continuousAt)).sub continuousAt_const)
  have hgy0 : g y₀ = 0 := by simp [g]
  filter_upwards [isOpen_ball.mem_nhds hy₀,
    hgc.preimage_mem_nhds (hgy0 ▸ Metric.ball_mem_nhds 0 hδ)] with y hyB hyg
  have hz_ball : z₀ + g y ∈ ball (0 : EucSpace 4) (1 / 3) := by
    have hgn : ‖g y‖ < δ := by simpa [hgy0] using hyg
    have hzn : ‖z₀‖ < 1 / 3 := by simpa using hz₀
    rw [mem_ball, dist_zero_right]
    have hz0n : ‖z₀‖ < 1 / 3 := by simpa using hz₀
    change ‖z₀ + g y‖ < 1 / 3; dsimp only [δ] at hgn; linarith [norm_add_le z₀ (g y)]
  have harg : mkT (t8Rep p + euc8 y) = mkT (x₀ + euc8 (y - y₀)) :=
    mkT_eq.mpr (by
      convert hk_int using 1; ext i; simp [map_sub]; ring)
  have hres : mkT (F (x₀ + euc8 (y - y₀))) = mkT (t8Rep q + euc8 (z₀ + g y)) :=
    mkT_eq.mpr (by
      convert hl_int using 1; ext i; simp [g, map_add]; ring)
  change t8Ch (t8Rep q) (f (mkT (t8Rep p + euc8 y))) = z₀ + g y
  rw [harg, hcov, hres, torus8Chart_apply_add _ hz_ball]

private lemma cmd_cov {F : (Fin 8 → ℝ) → (Fin 8 → ℝ)} {f : Tor8 → Tor8}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcov : ∀ x, f (mkT x) = mkT (F x)) :
    ContMDiff (eucModel 4) (eucModel 4) (⊤ : ℕ∞) f := by
  intro p
  obtain ⟨x₀, rfl⟩ := mkTorus_surjective 8 p
  have hev := torus8_covered_local hcov x₀ hF.continuous.continuousAt
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]; intro q
    obtain ⟨x, rfl⟩ := mkTorus_surjective 8 q
    refine continuousAt_def.mpr fun V hV => ?_
    obtain ⟨W, hWV, hWo, hfqW⟩ := mem_nhds_iff.mp hV
    have hpre : mkT ⁻¹' (f ⁻¹' W) = F ⁻¹' (mkT ⁻¹' W) := by ext w; simp [hcov]
    have hopen : IsOpen (f ⁻¹' W) :=
      isOpen_coinduced.mpr (hpre ▸ (hWo.preimage (cont_mkT 8)).preimage hF.continuous)
    exact Filter.mem_of_superset (hopen.mem_nhds hfqW) (Set.preimage_mono hWV)
  rw [contMDiffAt_iff]
  refine ⟨hfc.continuousAt, ?_⟩
  let y₀ := chartAt (EucSpace 4) (mkT x₀) (mkT x₀)
  let rhs : EucSpace 4 → EucSpace 4 := fun y =>
    chartAt (EucSpace 4) (f (mkT x₀)) (mkT (F x₀)) + euc8.symm (F (x₀ + euc8 (y - y₀)) - F x₀)
  have hrhs : ContDiff ℝ (⊤ : ℕ∞) rhs := contDiff_const.add (euc8.symm.contDiff.comp
      ((hF.comp (contDiff_const.add
        (euc8.contDiff.comp (contDiff_id.sub contDiff_const)))).sub contDiff_const))
  exact ((hrhs.contDiffAt (x := y₀)).congr_of_eventuallyEq hev).contDiffWithinAt

private lemma mfd_cov {F : (Fin 8 → ℝ) → (Fin 8 → ℝ)} {f : Tor8 → Tor8}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcov : ∀ x, f (mkT x) = mkT (F x))
    (x₀ : Fin 8 → ℝ) :
    mfderiv (eucModel 4) (eucModel 4) f (mkT x₀) = euc8.symm.toContinuousLinearMap.comp
        ((fderiv ℝ F x₀).comp euc8.toContinuousLinearMap) := by
  have hmd : MDifferentiableAt (eucModel 4) (eucModel 4) f (mkT x₀) :=
    ((cmd_cov hF hcov) (mkT x₀)).mdifferentiableAt (by simp)
  have hev := torus8_covered_local hcov x₀ hF.continuous.continuousAt
  let y₀ := chartAt (EucSpace 4) (mkT x₀) (mkT x₀)
  have h1 : HasFDerivAt (fun y : EucSpace 4 => x₀ + euc8 (y - y₀))
      euc8.toContinuousLinearMap y₀ := by
    simpa using (hasFDerivAt_const x₀ y₀).add
      (euc8.hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).sub (hasFDerivAt_const y₀ y₀)))
  have h2 : HasFDerivAt F (fderiv ℝ F x₀) (x₀ + euc8 (y₀ - y₀)) := by
    simpa using (hF.differentiable (by simp) x₀).hasFDerivAt
  have h3 : HasFDerivAt (fun y : EucSpace 4 => chartAt (EucSpace 4) (f (mkT x₀)) (mkT (F x₀)) +
        euc8.symm (F (x₀ + euc8 (y - y₀)) - F x₀))
      (euc8.symm.toContinuousLinearMap.comp
        ((fderiv ℝ F x₀).comp euc8.toContinuousLinearMap)) y₀ := by
    have h21 : HasFDerivAt (fun y : EucSpace 4 => F (x₀ + euc8 (y - y₀)) - F x₀)
        ((fderiv ℝ F x₀).comp euc8.toContinuousLinearMap) y₀ := by
      simpa using (h2.comp y₀ h1).sub (hasFDerivAt_const (F x₀) y₀)
    exact (euc8.symm.hasFDerivAt.comp y₀ h21).const_add
      (chartAt (EucSpace 4) (f (mkT x₀)) (mkT (F x₀)))
  rw [show mfderiv (eucModel 4) (eucModel 4) f (mkT x₀) =
    fderivWithin ℝ (writtenInExtChartAt (eucModel 4) (eucModel 4) (mkT x₀) f)
      (Set.range (eucModel 4)) (extChartAt (eucModel 4) (mkT x₀) (mkT x₀)) from if_pos hmd]
  rw [show Set.range (eucModel 4) = Set.univ from range_id, fderivWithin_univ]
  exact (h3.congr_of_eventuallyEq hev).fderiv

private def pEuc : EucSpace 4 ≃L[ℝ] (Fin 4 → ℂ) := euc8.trans (phiEq.toContinuousLinearEquiv)

private def cpxMulICLM : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun w : Fin 4 → ℂ => Complex.I • w, map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun c w => by ext m; simp [Complex.real_smul]; ring }

private def cJ : EucSpace 4 →L[ℝ] EucSpace 4 := pEuc.symm.toContinuousLinearMap.comp
    (cpxMulICLM.comp pEuc.toContinuousLinearMap)

private lemma phiEuc_cJ (u : EucSpace 4) :
    pEuc (cJ u) = Complex.I • pEuc u := by
  simp [cJ, cpxMulICLM]

private def cOm (wgt : Fin 4 → ℝ) : EucSpace 4 →L[ℝ] EucSpace 4 →L[ℝ] ℝ := LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => omCpx wgt (pEuc u) (pEuc v)
          map_add' := fun v₁ v₂ => by
            simp only [map_add, omCpx, om0, Pi.add_apply, Complex.add_re, Complex.add_im,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          map_smul' := fun c v => by
            simp only [map_smul, omCpx, om0, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply, smul_eq_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, omCpx, om0,
          Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, omCpx, om0,
          Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
    ((∑ m : Fin 4, 2 * |wgt m|) * ‖pEuc.toContinuousLinearMap‖ * ‖pEuc.toContinuousLinearMap‖)
    (fun u v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, omCpx]
      have hbd : ∀ m : Fin 4, |wgt m * om0 (pEuc u m) (pEuc v m)| ≤
          2 * |wgt m| * ‖pEuc u‖ * ‖pEuc v‖ := fun m => by
        have hu : ‖pEuc u m‖ ≤ ‖pEuc u‖ := norm_le_pi_norm _ m
        have hv : ‖pEuc v m‖ ≤ ‖pEuc v‖ := norm_le_pi_norm _ m
        have hom : |om0 (pEuc u m) (pEuc v m)| ≤
            2 * ‖pEuc u‖ * ‖pEuc v‖ := by
          dsimp [om0]
          have h1 : |(pEuc u m).re * (pEuc v m).im| ≤
              ‖pEuc u‖ * ‖pEuc v‖ := by
            rw [abs_mul]; exact mul_le_mul ((Complex.abs_re_le_norm _).trans hu)
              ((Complex.abs_im_le_norm _).trans hv) (abs_nonneg _) (norm_nonneg _)
          have h2 : |(pEuc u m).im * (pEuc v m).re| ≤
              ‖pEuc u‖ * ‖pEuc v‖ := by
            rw [abs_mul]; exact mul_le_mul ((Complex.abs_im_le_norm _).trans hu)
              ((Complex.abs_re_le_norm _).trans hv) (abs_nonneg _) (norm_nonneg _)
          linarith [abs_sub ((pEuc u m).re * (pEuc v m).im) ((pEuc u m).im * (pEuc v m).re)]
        rw [abs_mul]
        calc |wgt m| * |om0 (pEuc u m) (pEuc v m)|
            ≤ |wgt m| * (2 * ‖pEuc u‖ * ‖pEuc v‖) :=
              mul_le_mul_of_nonneg_left hom (abs_nonneg _)
          _ = 2 * |wgt m| * ‖pEuc u‖ * ‖pEuc v‖ := by ring
      calc ‖∑ m : Fin 4, wgt m * om0 (pEuc u m) (pEuc v m)‖
          ≤ ∑ m : Fin 4, |wgt m * om0 (pEuc u m) (pEuc v m)| := norm_sum_le _ _
        _ ≤ ∑ m : Fin 4, 2 * |wgt m| * ‖pEuc u‖ * ‖pEuc v‖ :=
            Finset.sum_le_sum fun m _ => hbd m
        _ = (∑ m : Fin 4, 2 * |wgt m|) * ‖pEuc u‖ * ‖pEuc v‖ := by
            simp only [← Finset.sum_mul]
        _ ≤ (∑ m : Fin 4, 2 * |wgt m|) * (‖pEuc.toContinuousLinearMap‖ * ‖u‖) *
              (‖pEuc.toContinuousLinearMap‖ * ‖v‖) := by
            have hs : 0 ≤ ∑ m : Fin 4, 2 * |wgt m| :=
              Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _)
            have hle1 : ‖pEuc u‖ ≤ ‖pEuc.toContinuousLinearMap‖ * ‖u‖ :=
              pEuc.toContinuousLinearMap.le_opNorm u
            have hle2 : ‖pEuc v‖ ≤ ‖pEuc.toContinuousLinearMap‖ * ‖v‖ :=
              pEuc.toContinuousLinearMap.le_opNorm v
            exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 hs) hle2 (norm_nonneg _)
              (mul_nonneg hs (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = _ := by ring)

private lemma constOm_apply (wgt : Fin 4 → ℝ) (u v : EucSpace 4) :
    cOm wgt u v = omCpx wgt (pEuc u) (pEuc v) := rfl

private def mkKT (wgt : Fin 4 → ℝ) (hwgt : ∀ m, 0 < wgt m) : CompactKahlerManifold 4 Tor8 where
  isManifold := t8IM
  t2 := inferInstance
  secondCountable := inferInstance
  compact := inferInstance
  connected := inferInstance
  ω := fun _ => cOm wgt
  J := fun _ => cJ
  ω_smooth x₀ := by
    have heq : Set.EqOn (chartTwoForm 4 (fun _ : Tor8 => cOm wgt) x₀)
        (fun _ => cOm wgt) (chartAt (EucSpace 4) x₀).target := fun y hy => by
      ext u v
      simp only [chartTwoForm, torus8_chartAt, mfd_t8Ch_symm _ hy,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_id]
    exact contDiffOn_const.congr heq
  ω_skew _ (u : EucSpace 4) (v : EucSpace 4) := by
    change cOm wgt u v = -cOm wgt v u
    simp only [constOm_apply, omCpx, om0, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ω_closed x₀ y hy u v w := by
    have hev : chartTwoForm 4 (fun _ : Tor8 => cOm wgt) x₀ =ᶠ[nhds y]
        fun _ => cOm wgt := by
      filter_upwards [(chartAt (EucSpace 4) x₀).open_target.mem_nhds hy] with z hz
      ext a b
      simp only [chartTwoForm, torus8_chartAt, mfd_t8Ch_symm _ hz,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_id]
    have hfd : fderiv ℝ (chartTwoForm 4 (fun _ : Tor8 => cOm wgt) x₀) y = 0 :=
      ((hasFDerivAt_const (cOm wgt) y).congr_of_eventuallyEq hev).fderiv
    simp [hfd]
  J_smooth x₀ := by
    have heq : Set.EqOn (chartEndo 4 (fun _ : Tor8 => cJ) x₀)
        (fun _ => cJ) (chartAt (EucSpace 4) x₀).target := fun y hy => by
      have hsrc : (t8Ch (t8Rep x₀)).symm y ∈ (t8Ch (t8Rep x₀)).source :=
        (t8Ch (t8Rep x₀)).map_target hy
      ext u
      simp only [chartEndo, torus8_chartAt, mfd_t8Ch_symm _ hy, mfd_t8Ch _ hsrc]; rfl
    exact contDiffOn_const.congr heq
  J_sq _ (u : EucSpace 4) := pEuc.injective (by
    change pEuc (cJ (cJ u)) = pEuc (-u)
    rw [phiEuc_cJ, phiEuc_cJ, map_neg, smul_smul, Complex.I_mul_I, neg_one_smul])
  J_integrable x := by
    let c := chartAt (EucSpace 4) x
    let φ : OpenPartialHomeomorph Tor8 (Fin 4 → ℂ) := c.transHomeomorph pEuc.toHomeomorph
    have hφsrc : x ∈ φ.source := mem_chart_source (EucSpace 4) x
    refine ⟨φ, hφsrc, ?_, ?_, ?_⟩
    · have hc : ContMDiffOn (eucModel 4) (eucModel 4) (⊤ : ℕ∞) c c.source := contMDiffOn_chart
      exact (pEuc.contDiff.contMDiff.comp_contMDiffOn hc)
    · have hcs : ContMDiffOn (eucModel 4) (eucModel 4) (⊤ : ℕ∞) c.symm c.target :=
        contMDiffOn_chart_symm
      exact hcs.comp (pEuc.symm.contDiff.contMDiff.contMDiffOn)
        fun w hw => by simpa [φ] using hw
    · intro y hy v
      have hyc : y ∈ (t8Ch (t8Rep x)).source := hy
      have hmd1 : MDifferentiableAt (eucModel 4) (cpxModel 4)
          (pEuc : EucSpace 4 → Fin 4 → ℂ) (c y) :=
        ((pEuc.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).contMDiff).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt (eucModel 4) (eucModel 4) c y :=
        (contMDiffAt_of_mem_maximalAtlas (n :=
          (⊤ : ℕ∞)) (IsManifold.chart_mem_maximalAtlas x) hy).mdifferentiableAt
          (by simp)
      have hmf : mfderiv (eucModel 4) (cpxModel 4) φ y =
          pEuc.toContinuousLinearMap := by
        change mfderiv (eucModel 4) (cpxModel 4) ((pEuc : EucSpace 4 → Fin 4 → ℂ) ∘ c) y = _
        rw [mfderiv_comp y hmd1 hmd2,
          show mfderiv (eucModel 4) (cpxModel 4) (pEuc : EucSpace 4 → Fin 4 → ℂ) (c y) =
            pEuc.toContinuousLinearMap from by
              rw [show mfderiv (eucModel 4) (cpxModel 4) (pEuc : EucSpace 4 → Fin 4 → ℂ) (c y) =
                fderivWithin ℝ (writtenInExtChartAt (eucModel 4) (cpxModel 4) (c y)
                  (pEuc : EucSpace 4 → Fin 4 → ℂ)) (Set.range (eucModel 4))
                  (extChartAt (eucModel 4) (c y) (c y)) from if_pos hmd1,
                show Set.range (eucModel 4) = Set.univ from range_id, fderivWithin_univ]
              exact pEuc.hasFDerivAt.fderiv,
          show mfderiv (eucModel 4) (eucModel 4) c y = ContinuousLinearMap.id ℝ (EucSpace 4) from
            mfd_t8Ch _ hyc]; rfl
      have h1 : (mfderiv (eucModel 4) (cpxModel 4) φ y (cJ v) : Fin 4 → ℂ) =
          pEuc (cJ v) := DFunLike.congr_fun hmf (cJ v)
      have h2 : (mfderiv (eucModel 4) (cpxModel 4) φ y v : Fin 4 → ℂ) =
          pEuc v := DFunLike.congr_fun hmf v
      exact h1.trans ((phiEuc_cJ v).trans (congrArg (Complex.I • ·) h2.symm))
  ω_J_inv _ (u : EucSpace 4) (v : EucSpace 4) := by
    change cOm wgt (cJ u) (cJ v) = cOm wgt u v
    simp only [constOm_apply, phiEuc_cJ, omCpx]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; simp [om0]; ring
  g_pos _ (u : EucSpace 4) hu := by
    change 0 < cOm wgt u (cJ u)
    simp only [constOm_apply, phiEuc_cJ, omCpx, Pi.smul_apply, smul_eq_mul, om0_mul_I]
    have hne : pEuc u ≠ 0 := fun h => hu (pEuc.injective (h.trans (map_zero _).symm))
    obtain ⟨m₀, hm₀⟩ : ∃ m, pEuc u m ≠ 0 := Function.ne_iff.mp hne
    refine Finset.sum_pos'
      (fun m _ => mul_nonneg (hwgt m).le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
      ⟨m₀, Finset.mem_univ m₀, mul_pos (hwgt m₀) ?_⟩
    have : 0 < Complex.normSq (pEuc u m₀) := Complex.normSq_pos.mpr hm₀
    simpa [Complex.normSq_apply] using this

private def KM : CompactKahlerManifold 4 Tor8 := mkKT wgtM wgtM_pos
private def KN : CompactKahlerManifold 4 Tor8 := mkKT (fun _ => 1) (fun _ => one_pos)

private lemma linZ_isIntVec (M : Matrix (Fin 8) (Fin 8) ℤ) {v : Fin 8 → ℝ} (hv : isIntVec v) :
    isIntVec (linZ M v) := fun i =>
  ⟨∑ j : Fin 8, M i j * Classical.choose (hv j), by
    simp only [linZ, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← Classical.choose_spec (hv j)]⟩

private lemma linZ_comp (A B : Matrix (Fin 8) (Fin 8) ℤ) (u : Fin 8 → ℝ) :
    linZ A (linZ B u) = linZ (A * B) u := by
  ext i
  simp only [linZ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma linZ_one (u : Fin 8 → ℝ) : linZ 1 u = u := by
  ext i; simp [linZ, Matrix.one_apply]

private def mapT8 (M : Matrix (Fin 8) (Fin 8) ℤ) : Tor8 → Tor8 :=
  Quotient.lift (fun x => mkT (linZ M x)) fun x y hxy =>
    mkT_eq.mpr (by rw [← map_sub]; exact linZ_isIntVec M hxy)

private lemma mapTorus8_mk (M : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℝ) :
    mapT8 M (mkT x) = mkT (linZ M x) := rfl

private lemma contMDiff_mapTorus8 (M : Matrix (Fin 8) (Fin 8) ℤ) :
    ContMDiff (eucModel 4) (eucModel 4) (⊤ : ℕ∞) (mapT8 M) :=
  cmd_cov (linZ M).toContinuousLinearMap.contDiff (mapTorus8_mk M)

private lemma isSmoothDiffeo_mapTorus8 (M Minv : Matrix (Fin 8) (Fin 8) ℤ)
    (h1 : Minv * M = 1) (h2 : M * Minv = 1) :
    IsSmoothDiffeo 4 (mapT8 M) :=
  ⟨contMDiff_mapTorus8 M, mapT8 Minv, fun p => by
     obtain ⟨x, rfl⟩ := mkTorus_surjective 8 p
     simp [mapTorus8_mk, linZ_comp, h1, linZ_one],
   fun p => by
     obtain ⟨x, rfl⟩ := mkTorus_surjective 8 p
     simp [mapTorus8_mk, linZ_comp, h2, linZ_one],
   contMDiff_mapTorus8 Minv⟩

private lemma mfd_mapT8 (M : Matrix (Fin 8) (Fin 8) ℤ) (p : Tor8) :
    mfderiv (eucModel 4) (eucModel 4) (mapT8 M) p = euc8.symm.toContinuousLinearMap.comp
        ((linZ M).toContinuousLinearMap.comp euc8.toContinuousLinearMap) := by
  obtain ⟨x, rfl⟩ := mkTorus_surjective 8 p
  rw [mfd_cov (linZ M).toContinuousLinearMap.contDiff (mapTorus8_mk M) x,
    (linZ M).toContinuousLinearMap.fderiv]

private lemma ex_symp : ∃ ν : Tor8 → Tor8, IsSmoothDiffeo 4 ν ∧ PullsBackForm 4 KM KN ν :=
  ⟨mapT8 matC, isSmoothDiffeo_mapTorus8 matC matCInv matCInv_mul matC_mul_inv, fun p u v => by
     simp only [KM, KN, mkKT, mfd_mapT8]; exact matC_pulls_back_om (euc8 u) (euc8 v)⟩

private lemma ex_bihol : ∃ φ : Tor8 → Tor8, IsSmoothDiffeo 4 φ ∧ PullsBackComplex 4 KM KN φ :=
  ⟨id, ⟨contMDiff_id, id, fun _ => rfl, fun _ => rfl, contMDiff_id⟩, fun x v =>
    by simp [KM, KN, mkKT]⟩

private lemma det_pos_of_intertwine_I {f : (Fin 4 → ℂ) ≃ₗ[ℝ] (Fin 4 → ℂ)}
    (hf : ∀ v, f (Complex.I • v) = Complex.I • f v) :
    0 < LinearMap.det f.toLinearMap := by
  let fC : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := f, map_add' := f.map_add
      map_smul' := fun c v => by
        have hrs : ∀ (r : ℝ) (u : Fin 4 → ℂ), (r : ℂ) • u = r • u := fun _ _ => rfl
        calc _ = _ := by
              rw [← Complex.re_add_im c, add_smul, mul_smul, hrs, hrs, map_add, map_smul,
                map_smul, hf]
          _ = c • _ := by rw [← hrs, ← hrs, ← mul_smul, ← add_smul, Complex.re_add_im] }
  have hdet : LinearMap.det f.toLinearMap = Complex.normSq (LinearMap.det fC) := cpx_rdet fC
  have hne : LinearMap.det f.toLinearMap ≠ 0 := f.isUnit_det'.ne_zero
  rw [hdet] at hne ⊢; exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hne)

private lemma ex_oiso : ∃ χ : Tor8 → Tor8, IsSmoothDiffeo 4 χ ∧
      IsOrientationPreserving 4 KM KN χ ∧ PullsBackMetric 4 KM KN χ := by
  refine ⟨mapT8 matA, isSmoothDiffeo_mapTorus8 matA matAInv matAInv_mul matA_mul_inv, ?_, ?_⟩
  · intro x eM eN heM heN
    let gM : (Fin 4 → ℂ) ≃ₗ[ℝ] (Fin 4 → ℂ) := eM.trans pEuc.toLinearEquiv
    let gN : (Fin 4 → ℂ) ≃ₗ[ℝ] (Fin 4 → ℂ) := eN.trans pEuc.toLinearEquiv
    have hgM : 0 < LinearMap.det gM.toLinearMap := det_pos_of_intertwine_I fun v => by
      change pEuc (eM (Complex.I • v)) = Complex.I • pEuc (eM v)
      rw [heM v]; exact phiEuc_cJ (eM v)
    have hgN : 0 < LinearMap.det gN.symm.toLinearMap := det_pos_of_intertwine_I fun v => by
      apply gN.injective
      rw [gN.apply_symm_apply]
      have : gN (Complex.I • gN.symm v) = Complex.I • gN (gN.symm v) := by
        change pEuc (eN (Complex.I • gN.symm v)) = Complex.I • pEuc (eN (gN.symm v))
        rw [heN]; exact phiEuc_cJ _
      rw [this, gN.apply_symm_apply]
    let fA : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) :=
      phiEq.toLinearMap.comp ((linZ matA).comp phiEq.symm.toLinearMap)
    have hcomp : eN.symm.toLinearMap.comp
        ((mfderiv (eucModel 4) (eucModel 4) (mapT8 matA) x).toLinearMap.comp eM.toLinearMap) =
        gN.symm.toLinearMap.comp (fA.comp gM.toLinearMap) := by
      obtain ⟨x₀, rfl⟩ := mkTorus_surjective 8 x
      apply LinearMap.ext; intro v
      apply gN.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change gN (eN.symm (mfderiv (eucModel 4) (eucModel 4) (mapT8 matA) (mkT x₀) (eM v))) =
        phiEq (linZ matA (phiEq.symm (pEuc (eM v))))
      have hgn : ∀ u, gN (eN.symm u) = pEuc u :=
        fun u => by change pEuc (eN (eN.symm u)) = _; rw [eN.apply_symm_apply]
      rw [hgn, mfd_mapT8]
      have hpe : ∀ u, pEuc u = phiEq (euc8 u) := fun _ => rfl
      let w0 : EucSpace 4 := eM v
      change phiEq (euc8 (euc8.symm (linZ matA (euc8 w0)))) =
        phiEq (linZ matA (phiEq.symm (phiEq (euc8 w0))))
      rw [euc8.apply_symm_apply, phiEq.symm_apply_apply]
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, matA_cpx_det_one, one_mul]
    exact mul_pos hgN hgM
  · intro p u v
    obtain ⟨x₀, rfl⟩ := mkTorus_surjective 8 p
    have hpe : ∀ w, pEuc w = pLin (euc8 w) := fun _ => rfl
    change cOm (fun _ => 1) (mfderiv (eucModel 4) (eucModel 4) (mapT8 matA) (mkT x₀) u)
      (cJ (mfderiv (eucModel 4) (eucModel 4) (mapT8 matA) (mkT x₀) v)) =
      cOm wgtM u (cJ v)
    rw [mfd_mapT8]
    have h1 : ∀ w, pEuc (euc8.symm ((linZ matA).toContinuousLinearMap (euc8 w))) =
        pLin (linZ matA (euc8 w)) := fun w => by
      change pLin (euc8 (euc8.symm (linZ matA (euc8 w)))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    let u' : EucSpace 4 := euc8.symm ((linZ matA).toContinuousLinearMap (euc8 u))
    let v' : EucSpace 4 := euc8.symm ((linZ matA).toContinuousLinearMap (euc8 v))
    let u0 : EucSpace 4 := u
    let v0 : EucSpace 4 := v
    change omCpx (fun _ => 1) (pEuc u') (pEuc (cJ v')) = omCpx wgtM (pEuc u0) (pEuc (cJ v0))
    rw [phiEuc_cJ, phiEuc_cJ, h1 u0, h1 v0, hpe, hpe]; exact matA_pulls_back_g (euc8 u0) (euc8 v0)

/-! ### Section 4. Covering lift, Liouville rigidity, non-existence of a Kähler isomorphism
`ψ : KM → KN`, and non-existence of a self-conjugate submanifold of dimension `k = 4` -/

private lemma lift_t8 (f : Tor8 → Tor8) (hf : ContMDiff (eucModel 4) (eucModel 4) (⊤ : ℕ∞) f) :
    ∃ (F : (Fin 8 → ℝ) → (Fin 8 → ℝ)) (T : Matrix (Fin 8) (Fin 8) ℤ), ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ x, f (mkT x) = mkT (F x)) ∧
      (∀ (x : Fin 8 → ℝ) (z : Fin 8 → ℤ),
        F (x + fun i => (z i : ℝ)) = F x + linZ T (fun i => (z i : ℝ))) := by
  let D : (Fin 8 → ℝ) → (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) := fun x =>
    euc8.toContinuousLinearMap.comp ((mfderiv (eucModel 4) (eucModel 4) f (mkT x)).comp
        euc8.symm.toContinuousLinearMap)
  have hloc : ∀ x₀ : Fin 8 → ℝ, ∃ G : (Fin 8 → ℝ) → (Fin 8 → ℝ), ContDiffAt ℝ (⊤ : ℕ∞) G x₀ ∧
      (∀ᶠ x in nhds x₀, f (mkT x) = mkT (G x) ∧ fderiv ℝ G x = D x) := fun x₀ => by
    let p := mkT x₀
    let q := f p
    let cp := chartAt (EucSpace 4) p
    let cq := chartAt (EucSpace 4) q
    let y₀ := cp p
    let ψ : (Fin 8 → ℝ) → EucSpace 4 := fun x => cq (f (cp.symm (y₀ + euc8.symm (x - x₀))))
    let G : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x => t8Rep q + euc8 (ψ x)
    have hfc : ContDiffAt ℝ (⊤ : ℕ∞) (cq ∘ f ∘ cp.symm) y₀ := by
      have := (contMDiffAt_iff.mp (hf p)).2
      exact this.contDiffAt (by simp)
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 8 → ℝ => y₀ + euc8.symm (x - x₀)) :=
      contDiff_const.add (euc8.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    have hψc : ContDiffAt ℝ (⊤ : ℕ∞) ψ x₀ :=
      ContDiffAt.comp (g := cq ∘ f ∘ cp.symm) x₀ (by simpa [y₀] using hfc) haff.contDiffAt
    have hGc : ContDiffAt ℝ (⊤ : ℕ∞) G x₀ :=
      contDiffAt_const.add (euc8.contDiff.contDiffAt.comp x₀ hψc)
    have hk : isIntVec (t8Rep p + euc8 y₀ - x₀) := mkT_eq.mp (cp.left_inv (mem_chart_source _ p))
    have hcp_eq : ∀ x : Fin 8 → ℝ, cp.symm (y₀ + euc8.symm (x - x₀)) = mkT x := fun x =>
      mkT_eq.mpr (by convert hk using 1; ext i; simp [map_add]; ring)
    have hU : ∀ᶠ x in nhds x₀, y₀ + euc8.symm (x - x₀) ∈ cp.target ∧ f (mkT x) ∈ cq.source ∧
        ContDiffAt ℝ (2 : ℕ∞) G x := by
      have h1 : ∀ᶠ x in nhds x₀, y₀ + euc8.symm (x - x₀) ∈ cp.target :=
        haff.continuous.continuousAt.preimage_mem_nhds
          (by simpa using cp.open_target.mem_nhds (mem_chart_target _ p))
      have h2 : ∀ᶠ x in nhds x₀, f (mkT x) ∈ cq.source :=
        (hf.continuous.comp (cont_mkT 8)).continuousAt.preimage_mem_nhds
          (cq.open_source.mem_nhds (mem_chart_source _ q))
      have hGc2 : ContDiffAt ℝ (2 : ℕ∞) G x₀ := hGc.of_le (WithTop.coe_le_coe.mpr le_top)
      exact h1.and (h2.and (hGc2.eventually (by simp)))
    refine ⟨G, hGc, ?_⟩
    filter_upwards [hU] with x ⟨hxt, hxq, hGcx⟩
    have hcovx : f (mkT x) = mkT (G x) := by
      dsimp only [G, ψ]; rw [hcp_eq x]
      exact (cq.left_inv hxq).symm
    refine ⟨hcovx, ?_⟩
    have hmd_f : MDifferentiableAt (eucModel 4) (eucModel 4) f (mkT x) :=
      (hf (mkT x)).mdifferentiableAt (by simp)
    have hmd_cq : MDifferentiableAt (eucModel 4) (eucModel 4) cq (f (mkT x)) :=
      ((contMDiffOn_chart (I := eucModel 4) (n :=
        (⊤ : ℕ∞))).contMDiffAt (cq.open_source.mem_nhds hxq)).mdifferentiableAt (by simp)
    have hmd_cp : MDifferentiableAt (eucModel 4) (eucModel 4) cp.symm (y₀ + euc8.symm (x - x₀)) :=
      ((contMDiffOn_chart_symm (I := eucModel 4) (n :=
        (⊤ : ℕ∞))).contMDiffAt (cp.open_target.mem_nhds hxt)).mdifferentiableAt
        (by simp)
    have hmd_f' : MDifferentiableAt (eucModel 4) (eucModel 4) f
        (cp.symm (y₀ + euc8.symm (x - x₀))) := by rwa [hcp_eq x]
    have hmd_cq' : MDifferentiableAt (eucModel 4) (eucModel 4) cq
        (f (cp.symm (y₀ + euc8.symm (x - x₀)))) := by rwa [hcp_eq x]
    have hmf_comp : mfderiv (eucModel 4) (eucModel 4) (cq ∘ f ∘ cp.symm)
        (y₀ + euc8.symm (x - x₀)) =
        mfderiv (eucModel 4) (eucModel 4) f (mkT x) := by
      have hc1 := mfderiv_comp (y₀ + euc8.symm (x - x₀)) hmd_cq'
        (MDifferentiableAt.comp (y₀ + euc8.symm (x - x₀)) hmd_f' hmd_cp)
      have hc2 := mfderiv_comp (y₀ + euc8.symm (x - x₀)) hmd_f' hmd_cp
      have hfc_eq : (f ∘ cp.symm) (y₀ + euc8.symm (x - x₀)) = f (mkT x) := by
        dsimp; rw [hcp_eq x]
      rw [show (cq ∘ f ∘ cp.symm) = cq ∘ (f ∘ cp.symm) from rfl, hc1, hc2, hfc_eq, hcp_eq x,
        show mfderiv (eucModel 4) (eucModel 4) cq (f (mkT x)) =
          ContinuousLinearMap.id ℝ (EucSpace 4) from mfd_t8Ch _ hxq,
        show mfderiv (eucModel 4) (eucModel 4) cp.symm (y₀ + euc8.symm (x - x₀)) =
          ContinuousLinearMap.id ℝ (EucSpace 4) from mfd_t8Ch_symm _ hxt]; rfl
    have hfd_comp : HasFDerivAt (cq ∘ f ∘ cp.symm) (mfderiv (eucModel 4) (eucModel 4) f (mkT x))
        (y₀ + euc8.symm (x - x₀)) := by
      let z' := y₀ + euc8.symm (x - x₀)
      have hmc : MDifferentiableAt (eucModel 4) (eucModel 4) (cq ∘ (f ∘ cp.symm)) z' :=
        MDifferentiableAt.comp z' hmd_cq' (MDifferentiableAt.comp z' hmd_f' hmd_cp)
      have hcd : DifferentiableAt ℝ (cq ∘ f ∘ cp.symm) z' :=
        (((contMDiffOn_chart (I := eucModel 4) (n := (⊤ : ℕ∞))).contMDiffAt
          (cq.open_source.mem_nhds (show f (cp.symm z') ∈ cq.source by
            dsimp only [z']
            rwa [hcp_eq x]))).comp z'
          (((hf _).comp z' ((contMDiffOn_chart_symm (I := eucModel 4) (n := (⊤ : ℕ∞))).contMDiffAt
            (cp.open_target.mem_nhds hxt))))).contDiffAt.differentiableAt (by simp)
      have hfeq : mfderiv (eucModel 4) (eucModel 4) (cq ∘ f ∘ cp.symm) z' =
          fderiv ℝ (cq ∘ f ∘ cp.symm) z' := by
        rw [show mfderiv (eucModel 4) (eucModel 4) (cq ∘ f ∘ cp.symm) z' =
          fderivWithin ℝ (cq ∘ f ∘ cp.symm) (Set.range (eucModel 4)) z' from if_pos hmc,
          show Set.range (eucModel 4) = Set.univ from range_id, fderivWithin_univ]
      rw [← hmf_comp, hfeq]; exact hcd.hasFDerivAt
    have hfd_aff : HasFDerivAt (fun w : Fin 8 → ℝ => y₀ + euc8.symm (w - x₀))
        euc8.symm.toContinuousLinearMap x :=
      (euc8.symm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add y₀
    have hfd_G : HasFDerivAt G (D x) x :=
      ((euc8.hasFDerivAt.comp x (hfd_comp.comp x hfd_aff)).const_add (t8Rep q))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hfd_G.fderiv
  have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) D := contDiff_iff_contDiffAt.mpr fun x₀ => by
    obtain ⟨G, hGc, hev⟩ := hloc x₀
    have hfdG : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ G) x₀ :=
      hGc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact hfdG.congr_of_eventuallyEq (hev.mono fun _ h => h.2.symm)
  let y₀ : Fin 8 → ℝ := t8Rep (f (mkT 0))
  let F : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x i => y₀ i + ∫ t in (0 : ℝ)..1, D (t • x) x i
  have hF_cov : ∀ x : Fin 8 → ℝ, f (mkT x) = mkT (F x) := fun x => by
    let γ : ℝ → Fin 8 → ℝ := fun s i => y₀ i + ∫ t in (0 : ℝ)..s, D (t • x) x i
    have hγ_deriv : ∀ (s : ℝ) (i : Fin 8), HasDerivAt (fun r => γ r i) (D (s • x) x i) s :=
      fun s i => by
        have hci : Continuous (fun t : ℝ => D (t • x) x i) := (continuous_apply i).comp
            ((ContinuousLinearMap.apply ℝ (Fin 8 → ℝ) x).continuous.comp
              (hD_smooth.continuous.comp (continuous_id.smul continuous_const)))
        simpa [γ] using (intervalIntegral.integral_hasDerivAt_right
          (hci.intervalIntegrable 0 s) (hci.stronglyMeasurableAtFilter _ _)
          hci.continuousAt).const_add (y₀ i)
    have hγ_cont : Continuous γ :=
      continuous_pi fun i => (show Differentiable ℝ (fun r => γ r i) from
        fun s => (hγ_deriv s i).differentiableAt).continuous
    let S : Set ℝ := {s : ℝ | f (mkT (s • x)) = mkT (γ s)}
    have hS_closed : IsClosed S := isClosed_eq
      (hf.continuous.comp ((cont_mkT 8).comp (continuous_id.smul continuous_const)))
      ((cont_mkT 8).comp hγ_cont)
    have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun s₀ hs₀ => by
      obtain ⟨G, hGc0, hev⟩ := hloc (s₀ • x)
      have hpull : ∀ᶠ s in nhds s₀,
          (f (mkT (s • x)) = mkT (G (s • x)) ∧ fderiv ℝ G (s • x) = D (s • x)) ∧
          ContDiffAt ℝ (2 : ℕ∞) G (s • x) :=
        (continuous_id.smul continuous_const : Continuous fun s : ℝ => s • x).continuousAt
          |>.eventually (hev.and ((hGc0.of_le (WithTop.coe_le_coe.mpr le_top) :
            ContDiffAt ℝ (2 : ℕ∞) G (s₀ • x)).eventually (by simp)))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hpull
      have hconst : ∀ s ∈ ball s₀ ε, γ s - G (s • x) = γ s₀ - G (s₀ • x) := by
        intro s hs; ext i
        have hderiv0 : ∀ r ∈ ball s₀ ε,
            HasDerivAt (fun u => γ u i - G (u • x) i) 0 r := fun r hr => by
          obtain ⟨⟨_, hfd⟩, hGcr⟩ := hball (mem_ball.mp hr)
          have hG1 : HasFDerivAt G (D (r • x)) (r • x) :=
            hfd ▸ (hGcr.differentiableAt (by simp)).hasFDerivAt
          have hsm : HasDerivAt (fun u : ℝ => u • x) x r := by
            simpa using (hasDerivAt_id r).smul_const x
          have hG1' : HasDerivAt (fun u : ℝ => G (u • x)) (D (r • x) x) r :=
            hG1.comp_hasDerivAt r hsm
          have hGi : HasDerivAt (fun u : ℝ => G (u • x) i) (D (r • x) x i) r :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ :=
              fun _ : Fin 8 => ℝ) i).hasFDerivAt.comp_hasDerivAt r hG1')
          have hsub := (hγ_deriv r i).sub hGi
          rw [sub_self] at hsub; exact hsub
        exact (convex_ball s₀ ε).is_const_of_fderivWithin_eq_zero
          (fun r hr => (hderiv0 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => by
            rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hr)
              (hderiv0 r hr).differentiableAt]
            ext; simp [(hderiv0 r hr).deriv])
          hs (mem_ball_self hε)
      filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      obtain ⟨⟨hcovs, _⟩, _⟩ := hball (mem_ball.mp hs)
      obtain ⟨⟨hcov0, _⟩, _⟩ := hball (show dist s₀ s₀ < ε by simp [hε])
      have hint0 : isIntVec (G (s₀ • x) - γ s₀) := mkT_eq.mp (hcov0.symm.trans hs₀)
      show f (mkT (s • x)) = mkT (γ s)
      rw [hcovs, mkT_eq]
      convert hint0 using 1
      have hc := hconst s hs
      ext i; have := congrFun hc i; simp at this ⊢; linarith
    have h0S : (0 : ℝ) ∈ S := by
      change f (mkT ((0 : ℝ) • x)) = mkT (fun i => y₀ i + ∫ t in (0 : ℝ)..0, _)
      simp [y₀, mkTorus_torus8Rep]
    have h1S : (1 : ℝ) ∈ S :=
      Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0S⟩) 1
    simpa [S, γ, F] using h1S
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hFc : ∀ i : Fin 8, ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 8 → ℝ => F x i) := fun i => by
      refine contDiff_iff_contDiffAt.mpr fun x₀ => ?_
      have hFcont : Continuous F := continuous_pi fun j => by
        have hjoint : Continuous (fun p : (Fin 8 → ℝ) × ℝ => D (p.2 • p.1) p.1 j) :=
          (continuous_apply j).comp (isBoundedBilinearMap_apply.continuous.comp
              ((hD_smooth.continuous.comp (continuous_snd.smul continuous_fst)).prodMk
                continuous_fst))
        exact continuous_const.add
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1)
      obtain ⟨G, hGc, hev⟩ := hloc x₀
      have hGcont : ContinuousAt G x₀ := hGc.continuousAt
      have hdiff_ev : ∀ᶠ x in nhds x₀, isIntVec (F x - G x) ∧
          ContDiffAt ℝ (2 : ℕ∞) G x ∧ ContinuousAt G x := by
        have hGc2 : ContDiffAt ℝ (2 : ℕ∞) G x₀ := hGc.of_le (WithTop.coe_le_coe.mpr le_top)
        filter_upwards [hev, hGc2.eventually (by simp)] with x ⟨hcx, _⟩ hGx
        exact ⟨mkT_eq.mp ((hF_cov x).symm.trans hcx), hGx, hGx.continuousAt⟩
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hdiff_ev
      have : PreconnectedSpace (ball x₀ r) :=
        Subtype.preconnectedSpace (convex_ball x₀ r).isPreconnected
      have hsub_cont : Continuous (fun x : ball x₀ r => F x.1 - G x.1) :=
        (hFcont.comp continuous_subtype_val).sub (continuous_iff_continuousAt.mpr fun x =>
          (hball (mem_ball.mp x.2)).2.2.comp continuous_subtype_val.continuousAt)
      have hconst := isIntVec_const_of_continuous hsub_cont
        (fun x => (hball (mem_ball.mp x.2)).1) ⟨x₀, mem_ball_self hr⟩
      have hfeq : (fun x => F x i) =ᶠ[nhds x₀] fun x => G x i + (F x₀ i - G x₀ i) := by
        filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
        have := congrFun (hconst ⟨x, hx⟩) i; dsimp at this; linarith
      exact (((contDiffAt_pi.mp hGc i).add contDiffAt_const).congr_of_eventuallyEq hfeq)
    exact contDiff_pi.mpr hFc
  have hshift_int : ∀ (x : Fin 8 → ℝ) (z : Fin 8 → ℤ),
      isIntVec (F (x + fun i => (z i : ℝ)) - F x) := fun x z =>
    mkT_eq.mp (by rw [← hF_cov, ← hF_cov, mkTorus_add_int])
  have hshift_const : ∀ (x : Fin 8 → ℝ) (z : Fin 8 → ℤ),
      F (x + fun i => (z i : ℝ)) - F x = F (fun i => (z i : ℝ)) - F 0 := fun x z => by
    have := isIntVec_const_of_continuous
      ((hF_smooth.continuous.comp (continuous_id.add continuous_const)).sub hF_smooth.continuous)
      (fun w => hshift_int w z) 0 x
    simpa using this
  let cVec (z : Fin 8 → ℤ) (i : Fin 8) : ℤ := Classical.choose (hshift_int 0 z i)
  have hcVec : ∀ (z : Fin 8 → ℤ) (i : Fin 8),
      (cVec z i : ℝ) = F (fun j => (z j : ℝ)) i - F 0 i := fun z i => by
    have hspec : F (0 + fun j => (z j : ℝ)) i - F 0 i = (cVec z i : ℝ) :=
      Classical.choose_spec (hshift_int 0 z i)
    rw [zero_add] at hspec; exact hspec.symm
  have hcAdd : ∀ z₁ z₂ : Fin 8 → ℤ, cVec (z₁ + z₂) = cVec z₁ + cVec z₂ := fun z₁ z₂ => by
    ext i; apply Int.cast_injective (α := ℝ)
    simp only [Pi.add_apply, Int.cast_add, hcVec]
    have hs := congrFun (hshift_const (fun j => (z₁ j : ℝ)) z₂) i
    have hcast : ((fun j => (z₁ j : ℝ)) + fun j => (z₂ j : ℝ)) =
        fun j => ((z₁ + z₂) j : ℝ) := by ext j; simp
    have hs1 := congrFun (hshift_const (fun j => (z₁ j : ℝ)) z₂) i
    simp only [Pi.sub_apply] at hs1; rw [hcast] at hs1
    simp only [Pi.add_apply, Int.cast_add] at hs1 ⊢; linarith
  have hcSmul : ∀ (a : ℤ) (z : Fin 8 → ℤ), cVec (a • z) = a • cVec z := by
    let hom : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) :=
      { toFun := cVec
        map_zero' := by
          ext i; apply Int.cast_injective (α := ℝ);
            simp [hcVec, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl]
        map_add' := hcAdd }
    exact fun a z => map_zsmul hom a z
  let T : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => cVec (Pi.single j 1) i
  refine ⟨F, T, hF_smooth, hF_cov, fun x z => ?_⟩
  have hcz : cVec z = fun i => ∑ j : Fin 8, T i j * z j := by
    have hz : z = ∑ j : Fin 8, z j • Pi.single j (1 : ℤ) := by ext j; simp [Pi.single_apply]
    have hsum : ∀ (S : Finset (Fin 8)),
        cVec (∑ j ∈ S, z j • Pi.single j 1) = ∑ j ∈ S, z j • cVec (Pi.single j 1) := fun S =>
      Finset.induction_on S (by
          ext i; apply Int.cast_injective (α := ℝ)
          simp [hcVec, show (fun _ : Fin 8 => (0 : ℝ)) = 0 from rfl])
        fun j S hj ih => by rw [Finset.sum_insert hj, Finset.sum_insert hj, hcAdd, hcSmul, ih]
    conv_lhs => rw [hz]
    rw [hsum]; ext i; simp [T, mul_comm]
  ext i
  have hs := congrFun (hshift_const x z) i
  have hc := hcVec z i
  have hci := congrFun hcz i
  simp only [Pi.add_apply, Pi.sub_apply, linZ, LinearMap.coe_mk, AddHom.coe_mk] at hs hc hci ⊢
  have hcr : (cVec z i : ℝ) = ∑ j : Fin 8, (T i j : ℝ) * (z j : ℝ) := by exact_mod_cast hci
  linarith

private lemma cpx_aff_bdd (G : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hhol : ∀ (w v : Fin 4 → ℂ), fderiv ℝ G w (Complex.I • v) = Complex.I • fderiv ℝ G w v)
    (hbdd : ∃ C : ℝ, ∀ w : Fin 4 → ℂ, ‖fderiv ℝ G w‖ ≤ C) :
    ∃ L : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ), ∀ w : Fin 4 → ℂ, G w = G 0 + L w := by
  obtain ⟨C, hC⟩ := hbdd
  have hG_cdiff : Differentiable ℂ G := fun w => by
    have hd := (hG.differentiable (by simp) w).hasFDerivAt
    let Lw : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
      { toLinearMap :=
          { toFun := fderiv ℝ G w,
            map_add' := map_add _,
            map_smul' := fun c v => by
                have hrs : ∀ (r : ℝ) (u : Fin 4 → ℂ), (r : ℂ) • u = r • u := fun _ _ => rfl
                have h1 : fderiv ℝ G w (c • v) =
                    (c.re : ℂ) • fderiv ℝ G w v + (c.im : ℂ) • (Complex.I • fderiv ℝ G w v) := by
                  conv_lhs => rw [← Complex.re_add_im c]
                  rw [add_smul, mul_smul, hrs, hrs, map_add, map_smul, map_smul, hhol, ← hrs,
                    ← hrs]
                rw [h1, ← mul_smul, ← add_smul, Complex.re_add_im]; rfl }
        cont := (fderiv ℝ G w).continuous }
    have hdc : HasFDerivAt G Lw w := by
      have hLw : ∀ x, Lw x = fderiv ℝ G w x := fun _ => rfl
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simpa only [hLw] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hd
    exact hdc.differentiableAt
  have hfd_eq : ∀ w : Fin 4 → ℂ, fderiv ℝ G w = fderiv ℝ G 0 := fun w => by
    ext v m
    let h : (Fin 4 → ℂ) → ℂ := fun u => fderiv ℝ G u v m
    have hh_r : ContDiff ℝ (⊤ : ℕ∞) h :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) m).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) v).contDiff.comp
          (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)))
    have hh_c : Differentiable ℂ h := fun u => by
      have hsymm : ∀ a b : Fin 4 → ℂ, fderiv ℝ (fderiv ℝ G) u a b = fderiv ℝ (fderiv ℝ G) u b a :=
        ((hG.contDiffAt (x := u)).isSymmSndFDerivAt (n :=
          (⊤ : ℕ∞)) (by
            rw [minSmoothness_of_isRCLikeNormedField]
            exact WithTop.coe_le_coe.mpr le_top)).eq
      have hfd_h : ∀ a : Fin 4 → ℂ, fderiv ℝ h u a = fderiv ℝ (fderiv ℝ G) u a v m := fun a => by
        have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) u) u :=
          ((hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) u).hasFDerivAt
        have h2 : HasFDerivAt (fun x => fderiv ℝ G x v)
            ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) v).comp (fderiv ℝ (fderiv ℝ G) u)) u :=
          (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) v).hasFDerivAt.comp u h1
        have h3 : HasFDerivAt h
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) m).comp
              ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) v).comp (fderiv ℝ (fderiv ℝ G) u))) u :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) m).hasFDerivAt.comp u h2
        rw [h3.fderiv]; rfl
      have hfd_I : ∀ a : Fin 4 → ℂ, fderiv ℝ h u (Complex.I • a) = Complex.I * fderiv ℝ h u a :=
        fun a => by
          rw [hfd_h, hfd_h, hsymm (Complex.I • a) v, hsymm a v]
          have h1 : HasFDerivAt (fun x => fderiv ℝ G x (Complex.I • a))
              ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (Complex.I • a)).comp
                (fderiv ℝ (fderiv ℝ G) u)) u :=
            (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (Complex.I • a)).hasFDerivAt.comp u
              (((hG.fderiv_right (m :=
                (⊤ : ℕ∞)) (by simp)).differentiable (by simp) u).hasFDerivAt)
          have h2 : HasFDerivAt (fun x => fderiv ℝ G x a)
              ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) a).comp (fderiv ℝ (fderiv ℝ G) u)) u :=
            (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) a).hasFDerivAt.comp u
              (((hG.fderiv_right (m :=
                (⊤ : ℕ∞)) (by simp)).differentiable (by simp) u).hasFDerivAt)
          let mulI : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
            ({ toFun := fun z : Fin 4 → ℂ => Complex.I • z, map_add' := fun _ _ => smul_add _ _ _
               map_smul' := fun c z => by ext j; simp [Complex.real_smul]; ring } :
              (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ)).toContinuousLinearMap
          have h3 : HasFDerivAt (fun x => Complex.I • fderiv ℝ G x a)
              (mulI.comp ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) a).comp
                (fderiv ℝ (fderiv ℝ G) u))) u := mulI.hasFDerivAt.comp u h2
          have heq_f : (fun x => fderiv ℝ G x (Complex.I • a)) =
              fun x => Complex.I • fderiv ℝ G x a := funext fun x => hhol x a
          have hfeq := h1.unique (heq_f ▸ h3)
          exact congrFun (DFunLike.congr_fun hfeq v) m
      let Lu : (Fin 4 → ℂ) →L[ℂ] ℂ :=
        { toLinearMap :=
            { toFun := fderiv ℝ h u,
              map_add' := map_add _,
              map_smul' := fun c a => by
                  have hrs : ∀ (r : ℝ) (u : Fin 4 → ℂ), (r : ℂ) • u = r • u := fun _ _ => rfl
                  have h1 : fderiv ℝ h u (c • a) =
                      (c.re : ℂ) * fderiv ℝ h u a + (c.im : ℂ) * (Complex.I * fderiv ℝ h u a) := by
                    conv_lhs => rw [← Complex.re_add_im c]
                    rw [add_smul, mul_smul, hrs, hrs, map_add, map_smul, map_smul, hfd_I]
                    simp [Complex.real_smul]
                  rw [h1]; change _ = c * fderiv ℝ h u a
                  conv_rhs => rw [← Complex.re_add_im c]
                  ring }
          cont := (fderiv ℝ h u).continuous }
      have hhas0 : HasFDerivAt h (Lu.restrictScalars ℝ) u :=
        (hh_r.differentiable (by simp) u).hasFDerivAt
      have hhas : HasFDerivAt h Lu u := hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by
        simpa using hasFDerivAt_iff_isLittleO_nhds_zero.mp hhas0)
      exact hhas.differentiableAt
    have hbdd_h : Bornology.IsBounded (Set.range h) :=
      isBounded_iff_forall_norm_le.mpr ⟨max C 0 * ‖v‖, by
        rintro _ ⟨u, rfl⟩
        exact (norm_le_pi_norm _ m).trans (((fderiv ℝ G u).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right ((hC u).trans (le_max_left _ _)) (norm_nonneg _)))⟩
    exact hh_c.apply_eq_apply_of_bounded hbdd_h w 0
  let L : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fderiv ℝ G 0, map_add' := map_add _
      map_smul' := fun c v => by
        have hrs : ∀ (r : ℝ) (u : Fin 4 → ℂ), (r : ℂ) • u = r • u := fun _ _ => rfl
        calc _ = _ := by
              rw [← Complex.re_add_im c, add_smul, mul_smul, hrs, hrs, map_add, map_smul,
                map_smul, hhol]
          _ = c • _ := by rw [← hrs, ← hrs, ← mul_smul, ← add_smul, Complex.re_add_im] }
  refine ⟨L, fun w => ?_⟩
  have hzero : ∀ u : Fin 4 → ℂ, fderiv ℝ (fun x => G x - (G 0 + fderiv ℝ G 0 x)) u = 0 :=
    fun u => by
      have h1 : HasFDerivAt G (fderiv ℝ G u) u := (hG.differentiable (by simp) u).hasFDerivAt
      have h2 : HasFDerivAt (fun x => G 0 + fderiv ℝ G 0 x) (fderiv ℝ G 0) u := by
        simpa using (hasFDerivAt_const (G 0) u).add (fderiv ℝ G 0).hasFDerivAt
      exact (h1.sub h2).fderiv.trans (by rw [hfd_eq u, sub_self])
  have hc := is_const_of_fderiv_eq_zero (fun u => (hG.differentiable (by simp) u).sub
      ((differentiableAt_const _).add (fderiv ℝ G 0).differentiableAt))
    hzero w 0
  have hc' : G w - (G 0 + L w) = 0 := by simpa [L] using hc
  exact sub_eq_zero.mp hc'

private lemma oBas_rat0 {c : Fin 4 → ℚ}
    (h : ∑ j : Fin 4, (c j : ℝ) * oBasR rho1 j = 0) : c = 0 := by
  let q : ℚ[X] := C (c 0) + C (4 * c 1) * X + C (4 * c 2) * X ^ 2 + C (4 * c 3) * X ^ 3
  have hdeg : q.natDegree ≤ 3 := by
    dsimp only [q]
    refine le_trans (natDegree_add_le _ _) (max_le ?_
      (le_trans (natDegree_C_mul_le _ (X ^ 3)) (by simp)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_
      (le_trans (natDegree_C_mul_le _ (X ^ 2)) (by simp)))
    exact le_trans (natDegree_add_le _ _) (max_le (by simp)
      (le_trans (natDegree_C_mul_le _ X) (by simp)))
  have hmin : minpoly ℚ rho1 = p4 :=
    (minpoly.eq_of_irreducible_of_monic p4_irreducible (by simpa [p4] using rho1_eq) p4_monic).symm
  have hdvd : p4 ∣ q := hmin ▸ minpoly.dvd ℚ rho1 (by
    rw [Fin.sum_univ_four] at h; simp only [oBasR] at h
    simpa [q, aeval_def] using (show (c 0 : ℝ) + 4 * c 1 * rho1 + 4 * c 2 * rho1 ^ 2 +
      4 * c 3 * rho1 ^ 3 = 0 by linarith))
  have hq0 : q = 0 := by
    by_contra hne
    have := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [p4_natDegree] at this; omega
  ext j; change c j = 0; fin_cases j
  · simpa [q, coeff_X_pow] using congrArg (fun r => r.coeff 0) hq0
  · have hc := congrArg (fun r => r.coeff 1) hq0
    simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero, mul_ite,
      mul_one, mul_zero] at hc
    norm_num at hc; exact hc
  · have hc := congrArg (fun r => r.coeff 2) hq0
    simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero, mul_ite,
      mul_one, mul_zero] at hc
    norm_num at hc; exact hc
  · have hc := congrArg (fun r => r.coeff 3) hq0
    simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero, mul_ite,
      mul_one, mul_zero] at hc
    norm_num at hc; exact hc

private lemma order_mul_unique {t a d : Fin 4 → ℤ}
    (h : ∑ l : Fin 4, (d l : ℝ) * oBasR rho1 l = (∑ l : Fin 4, (t l : ℝ) * oBasR rho1 l) *
        (∑ l : Fin 4, (a l : ℝ) * oBasR rho1 l)) (i : Fin 4) :
    ∑ l : Fin 4, (d l : ℂ) * oBas (qRt i) l = (∑ l : Fin 4, (t l : ℂ) * oBas (qRt i) l) *
        (∑ l : Fin 4, (a l : ℂ) * oBas (qRt i) l) := by
  let polyOf (c : Fin 4 → ℤ) : ℚ[X] :=
    C (c 0 : ℚ) + C (4 * (c 1 : ℚ)) * X + C (4 * (c 2 : ℚ)) * X ^ 2 + C (4 * (c 3 : ℚ)) * X ^ 3
  have haevalR : ∀ c : Fin 4 → ℤ, Polynomial.aeval rho1 (polyOf c) =
      ∑ l : Fin 4, (c l : ℝ) * oBasR rho1 l := fun c => by
    rw [Fin.sum_univ_four]; simp [polyOf, oBasR]; ring
  have haevalC : ∀ c : Fin 4 → ℤ, Polynomial.aeval (qRt i) (polyOf c) =
      ∑ l : Fin 4, (c l : ℂ) * oBas (qRt i) l := fun c => by
    rw [Fin.sum_univ_four]; simp [polyOf, oBas]; ring
  have hmin : minpoly ℚ rho1 = p4 :=
    (minpoly.eq_of_irreducible_of_monic p4_irreducible (by simpa [p4] using rho1_eq) p4_monic).symm
  have hdvd : p4 ∣ polyOf d - polyOf t * polyOf a := hmin ▸ minpoly.dvd ℚ rho1 (by
    simp only [map_sub, map_mul, haevalR, h, sub_self])
  rcases hdvd with ⟨r, hr⟩
  have h0 : Polynomial.aeval (qRt i) (polyOf d - polyOf t * polyOf a) = 0 := by
    rw [hr, map_mul, qRoot_aeval i, zero_mul]
  rw [map_sub, map_mul, sub_eq_zero, haevalC, haevalC, haevalC] at h0; exact h0

private lemma bdd_fd_lat {F : (Fin 8 → ℝ) → (Fin 8 → ℝ)}
    {T : Matrix (Fin 8) (Fin 8) ℤ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (heq : ∀ (x : Fin 8 → ℝ) (z : Fin 8 → ℤ),
      F (x + fun i => (z i : ℝ)) = F x + linZ T (fun i => (z i : ℝ))) :
    ∃ C : ℝ, ∀ x : Fin 8 → ℝ, ‖fderiv ℝ F x‖ ≤ C := by
  have hper : ∀ (x : Fin 8 → ℝ) (z : Fin 8 → ℤ),
      fderiv ℝ F (x + fun i => (z i : ℝ)) = fderiv ℝ F x := fun x z => by
    have h1 : HasFDerivAt (fun w => F (w + fun i => (z i : ℝ)))
        (fderiv ℝ F (x + fun i => (z i : ℝ))) x := by
      simpa using (HasFDerivAt.comp x
        ((hF.differentiable (by simp) (x + fun i => (z i : ℝ))).hasFDerivAt)
        ((hasFDerivAt_id x).add (hasFDerivAt_const (fun i => (z i : ℝ)) x)))
    have h2 : HasFDerivAt (fun w => F w + linZ T (fun i => (z i : ℝ))) (fderiv ℝ F x) x := by
      simpa using ((hF.differentiable (by simp) x).hasFDerivAt).add
        (hasFDerivAt_const (linZ T (fun i => (z i : ℝ))) x)
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      (heq w z).symm)).unique h2
  let Q : Set (Fin 8 → ℝ) := Set.pi Set.univ fun _ => Icc (0 : ℝ) 1
  have hQc : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun x => ‖fderiv ℝ F x‖) :=
    continuous_norm.comp (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  obtain ⟨x_max, _, hmax⟩ := hQc.exists_isMaxOn ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    hcont.continuousOn
  refine ⟨‖fderiv ℝ F x_max‖, fun x => ?_⟩
  let xf : Fin 8 → ℝ := fun i => Int.fract (x i)
  have hx : x = xf + fun i => ((Int.floor (x i) : ℤ) : ℝ) := by
    ext i; simp only [xf, Pi.add_apply, Int.fract]; ring
  rw [hx, hper]; exact hmax (fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private lemma row0_tr (T : Matrix (Fin 8) (Fin 8) ℤ)
    (L : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (conjFlag : Bool)
    (hinter : ∀ u : Fin 8 → ℝ,
      L (fun m => if conjFlag then conj (pLin u m) else pLin u m) = pLin (linZ T u)) :
    ∃ c₁ : ℝ, ∀ u : Fin 8 → ℝ, (if conjFlag then
        evalAR rho1 (linZ T u) = (c₁ / lam1) * evalBR rho1 u ∧
        evalBR rho1 (linZ T u) = (c₁ * lam1) * evalAR rho1 u
       else
        evalAR rho1 (linZ T u) = c₁ * evalAR rho1 u ∧
        evalBR rho1 (linZ T u) = c₁ * evalBR rho1 u) := by
  let a : Fin 4 → ℂ := fun m => L (Pi.single m 1) 0
  have hL0 : ∀ w : Fin 4 → ℂ, L w 0 = ∑ m : Fin 4, a m * w m := fun w => by
    have hw : w = ∑ m : Fin 4, w m • Pi.single m (1 : ℂ) := by ext m; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, a, mul_comm]
  have hrow0 : ∀ j : Fin 8, ∑ m : Fin 4, a m *
        (if conjFlag then dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))
         else dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))) =
      dzForm 0 (pLin (linZ T (Pi.single j 1))) := fun j => by
    have h0 := congrFun (hinter (Pi.single j 1)) 0
    rw [hL0] at h0
    have hdz0 : dzForm 0 (pLin (linZ T (Pi.single j 1))) = pLin (linZ T (Pi.single j 1)) 0 :=
      by simp [dzForm]
    rw [hdz0, ← h0]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; cases conjFlag <;> fin_cases m <;> simp [dzForm]
  have hrhs : ∀ j : Fin 8, dzForm 0 (pLin (linZ T (Pi.single j 1))) =
      matP 0 0 * (∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k) +
      matP 0 1 * (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k) := fun j => by
    have hlin : linZ T (Pi.single j 1) = ∑ l : Fin 8, (T l j : ℝ) • Pi.single l (1 : ℝ) := by
      ext l; simp [linZ, Pi.single_apply]
    rw [hlin, map_sum, map_sum]
    simp only [map_smul, Complex.real_smul, dzForm_phiLin_single, Fin.sum_univ_eight]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue,
      matP_zero_of (l := 0) (r := 2) (by simp), matP_zero_of (l := 0) (r := 3) (by simp),
      matP_zero_of (l := 0) (r := 4) (by simp), matP_zero_of (l := 0) (r := 5) (by simp),
      matP_zero_of (l := 0) (r := 6) (by simp), matP_zero_of (l := 0) (r := 7) (by simp),
      zero_mul, add_zero, matG_val]
    norm_num [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
      show (⟨0, by omega⟩ : Fin 8) = 0 from rfl, show (⟨1, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, show (⟨3, by omega⟩ : Fin 8) = 3 from rfl,
      show (⟨4 - 4, by omega⟩ : Fin 4) = 0 from rfl, show (⟨5 - 4, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨6 - 4, by omega⟩ : Fin 4) = 2 from rfl, show (⟨7 - 4, by omega⟩ : Fin 4) = 3 from rfl,
      show (⟨0 + 4, by omega⟩ : Fin 8) = 4 from rfl, show (⟨1 + 4, by omega⟩ : Fin 8) = 5 from rfl,
      show (⟨2 + 4, by omega⟩ : Fin 8) = 6 from rfl, show (⟨3 + 4, by omega⟩ : Fin 8) = 7 from rfl]
    ring
  obtain ⟨UG, hUG⟩ := matG_isUnit
  let Ginv : Matrix (Fin 8) (Fin 8) ℂ := ↑UG⁻¹
  have hmulG : matG.map (algebraMap SpL ℂ) * Ginv = 1 := by rw [← hUG, Units.mul_inv]
  have hGinv_F1 : ∀ j r : Fin 8, Ginv j r ∈ FieldF1 := fun j r => by
    have hdet_ne : matG.det ≠ 0 := fun h => by
      have : (matG.map (algebraMap SpL ℂ)).det = 0 := by
        change ((algebraMap SpL ℂ).mapMatrix matG).det = 0
        rw [← RingHom.map_det (algebraMap SpL ℂ), h, map_zero]
      exact (Matrix.isUnit_iff_isUnit_det _).mp matG_isUnit |>.ne_zero this
    let GinvL : Matrix (Fin 8) (Fin 8) SpL := (matG.det)⁻¹ • matG.adjugate
    have hmulL : matG.map (algebraMap SpL ℂ) * GinvL.map (algebraMap SpL ℂ) = 1 := by
      rw [← Matrix.map_mul]
      have : matG * GinvL = 1 := by
        simp [GinvL, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne]
      rw [this]; ext a b; simp [Matrix.one_apply]
    have heq : Ginv = GinvL.map (algebraMap SpL ℂ) := by
      calc Ginv = 1 * Ginv := (Matrix.one_mul _).symm
        _ = (GinvL.map (algebraMap SpL ℂ) * matG.map (algebraMap SpL ℂ)) * Ginv := by
            have hL2 : GinvL * matG = 1 := by
              simp [GinvL, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne]
            have : GinvL.map (algebraMap SpL ℂ) * matG.map (algebraMap SpL ℂ) = 1 := by
              rw [← Matrix.map_mul, hL2]; ext a b; simp [Matrix.one_apply]
            rw [this]
        _ = GinvL.map (algebraMap SpL ℂ) := by rw [Matrix.mul_assoc, hmulG, Matrix.mul_one]
    rw [heq]; exact splitL_subset_F1 (GinvL j r).2
  let cA (r : Fin 8) : ℂ :=
    ∑ j : Fin 8, (∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k) * Ginv j r
  let cB (r : Fin 8) : ℂ :=
    ∑ j : Fin 8, (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k) * Ginv j r
  have hcA_F1 : ∀ r, cA r ∈ FieldF1 := fun r => FieldF1.sum_mem fun j _ => FieldF1.mul_mem
      (FieldF1.sum_mem fun k _ => FieldF1.mul_mem (FieldF1.intCast_mem _)
        (by fin_cases k <;> simp [oBas, FieldF1.one_mem, FieldF1.mul_mem, FieldF1.pow_mem,
          qRoot_mem_F1 0]))
      (hGinv_F1 j r)
  have hcB_F1 : ∀ r, cB r ∈ FieldF1 := fun r => FieldF1.sum_mem fun j _ => FieldF1.mul_mem
      (FieldF1.sum_mem fun k _ => FieldF1.mul_mem (FieldF1.intCast_mem _)
        (by fin_cases k <;> simp [oBas, FieldF1.one_mem, FieldF1.mul_mem, FieldF1.pow_mem,
          qRoot_mem_F1 0]))
      (hGinv_F1 j r)
  have hcoeff : ∀ r : Fin 8,
      (∑ m : Fin 4, a m * matP (if conjFlag then ⟨m.1 + 4, by omega⟩ else ⟨m.1, by omega⟩) r) =
      matP 0 0 * cA r + matP 0 1 * cB r := fun r => by
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) =
      Finset.univ) fun (j : Fin 8) _ =>
      congrArg (· * Ginv j r) (hrow0 j)
    have h1 : (∑ j : Fin 8, (∑ m : Fin 4, a m *
        (if conjFlag then dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))
         else dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1)))) * Ginv j r) =
        ∑ j : Fin 8, dzForm 0 (pLin (linZ T (Pi.single j 1))) * Ginv j r := hsum
    have hlhs : (∑ j : Fin 8, (∑ m : Fin 4, a m *
        (if conjFlag then dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))
         else dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1)))) * Ginv j r) =
        ∑ m : Fin 4, a m *
          matP (if conjFlag then ⟨m.1 + 4, by omega⟩ else ⟨m.1, by omega⟩) r := by
      have hif : ∀ (m : Fin 4) (j : Fin 8),
          (if conjFlag then dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))
           else dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))) =
          ∑ r' : Fin 8, matP (if conjFlag then ⟨m.1 + 4, by omega⟩ else ⟨m.1, by omega⟩) r' *
            (matG r' j : ℂ) := fun m j => by
        cases conjFlag <;> simp [dzForm_phiLin_single]
      simp_rw [hif, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hmr : ∀ r' : Fin 8,
          (∑ j : Fin 8, a m * (matP (if conjFlag then ⟨m.1 + 4, by omega⟩ else ⟨m.1,
            by omega⟩) r' *
            (matG r' j : ℂ)) * Ginv j r) =
          a m * matP (if conjFlag then ⟨m.1 + 4, by omega⟩ else ⟨m.1, by omega⟩) r' *
            if r' = r then 1 else 0 := fun r' => by
        have hg := congrFun (congrFun hmulG r') r
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hg
        rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          change _ = _ * ((matG r' j : ℂ) * Ginv j r); ring
      exact (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun r' _ =>
        hmr r').trans (by simp)
    have hrr : (∑ j : Fin 8, dzForm 0 (pLin (linZ T (Pi.single j 1))) * Ginv j r) =
        matP 0 0 * cA r + matP 0 1 * cB r := by
      simp_rw [hrhs, add_mul, Finset.sum_add_distrib, cA, cB, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_assoc]
    rw [← hlhs, h1, hrr]
  have hcoeff4 : ∀ r : Fin 8, (∑ m : Fin 4, conj (a m) *
        matP (if conjFlag then ⟨m.1, by omega⟩ else ⟨m.1 + 4, by omega⟩) r) =
      matP 4 0 * cA r + matP 4 1 * cB r := fun r => by
    have hrow4 : ∀ j : Fin 8, ∑ m : Fin 4, conj (a m) *
          (if conjFlag then dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))
           else dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))) =
        matP 4 0 * (∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k) +
        matP 4 1 * (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k) := fun j => by
      have hc := congrArg (starRingEnd ℂ) ((hrow0 j).trans (hrhs j))
      have hmp0 : conj (matP 0 0) = matP 4 0 := by dsimp [matP]; apply Complex.ext <;> simp
      have hmp1 : conj (matP 0 1) = matP 4 1 := by dsimp [matP]; apply Complex.ext <;> simp
      have hob0 : ∀ k : Fin 4, conj (oBas (qRt 0) k) = oBas (qRt 0) k := fun k => by
        simp [qRt, oBasis_ofReal, Complex.conj_ofReal]
      have hdzc : ∀ m : Fin 4,
          conj (if conjFlag then dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))
                else dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))) =
          if conjFlag then dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))
          else dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1)) := fun m => by
        cases conjFlag <;> fin_cases m <;> simp [dzForm]
      simp only [map_sum, map_mul, map_add, map_intCast, hmp0, hmp1, hob0, hdzc] at hc; exact hc
    have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) =
      Finset.univ) fun (j : Fin 8) _ => congrArg (· * Ginv j r) (hrow4 j)
    have hlhs : (∑ j : Fin 8, (∑ m : Fin 4, conj (a m) *
        (if conjFlag then dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))
         else dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1)))) * Ginv j r) =
        ∑ m : Fin 4, conj (a m) *
          matP (if conjFlag then ⟨m.1, by omega⟩ else ⟨m.1 + 4, by omega⟩) r := by
      have hif : ∀ (m : Fin 4) (j : Fin 8),
          (if conjFlag then dzForm ⟨m.1, by omega⟩ (pLin (Pi.single j 1))
           else dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1))) =
          ∑ r' : Fin 8, matP (if conjFlag then ⟨m.1, by omega⟩ else ⟨m.1 + 4, by omega⟩) r' *
            (matG r' j : ℂ) := fun m j => by cases conjFlag <;> simp [dzForm_phiLin_single]
      simp_rw [hif, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      have hmr : ∀ r' : Fin 8, (∑ j : Fin 8, conj (a m) *
            (matP (if conjFlag then ⟨m.1, by omega⟩ else ⟨m.1 + 4, by omega⟩) r' *
              (matG r' j : ℂ)) * Ginv j r) =
          conj (a m) * matP (if conjFlag then ⟨m.1, by omega⟩ else ⟨m.1 + 4, by omega⟩) r' *
            if r' = r then 1 else 0 := fun r' => by
        have hg := congrFun (congrFun hmulG r') r
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hg
        rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          change _ = _ * ((matG r' j : ℂ) * Ginv j r); ring
      exact (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun r' _ =>
        hmr r').trans (by simp)
    have hrr : (∑ j : Fin 8,
        (matP 4 0 * (∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k) +
         matP 4 1 * (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k)) *
        Ginv j r) = matP 4 0 * cA r + matP 4 1 * cB r := by
      simp_rw [add_mul, Finset.sum_add_distrib, cA, cB, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_assoc]
    rw [← hlhs, h1, hrr]
  have hvan_tail : ∀ r : Fin 8, 2 ≤ r.1 → cA r = 0 ∧ cB r = 0 := fun r hr => by
    have h23 : cA 2 = 0 ∧ cB 2 = 0 ∧ cA 3 = 0 ∧ cB 3 = 0 := by
      have e2 := hcoeff 2; have e3 := hcoeff 3
      rw [Fin.sum_univ_four] at e2 e3
      let s1 : Bool := !conjFlag
      have hrel : matP (if s1 then 1 else 5) 2 * (matP 0 0 * cA 3 + matP 0 1 * cB 3) +
          matP (if s1 then 1 else 5) 3 * (-(matP 0 0 * cA 2 + matP 0 1 * cB 2)) = 0 := by
        have hz2 : ∀ l : Fin 8, l ≠ 1 → l ≠ 5 → matP l 2 = 0 := fun l h1 h5 => by
          fin_cases l <;> first | rfl | contradiction
        have hz3 : ∀ l : Fin 8, l ≠ 1 → l ≠ 5 → matP l 3 = 0 := fun l h1 h5 => by
          fin_cases l <;> first | rfl | contradiction
        cases conjFlag <;>
          simp only [s1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show (⟨(0 : Fin 4).1, by omega⟩ : Fin 8) = 0 from rfl,
            show (⟨(1 : Fin 4).1, by omega⟩ : Fin 8) = 1 from rfl,
            show (⟨(2 : Fin 4).1, by omega⟩ : Fin 8) = 2 from rfl,
            show (⟨(3 : Fin 4).1, by omega⟩ : Fin 8) = 3 from rfl,
            show (⟨(0 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 4 from rfl,
            show (⟨(1 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 5 from rfl,
            show (⟨(2 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 6 from rfl,
            show (⟨(3 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 7 from rfl,
            hz2 0 (by simp) (by simp), hz2 2 (by simp) (by simp), hz2 3 (by simp) (by simp),
            hz2 4 (by simp) (by simp), hz2 6 (by simp) (by simp), hz2 7 (by simp) (by simp),
            hz3 0 (by simp) (by simp), hz3 2 (by simp) (by simp), hz3 3 (by simp) (by simp),
            hz3 4 (by simp) (by simp), hz3 6 (by simp) (by simp), hz3 7 (by simp) (by simp),
            matP_b12, matP_b13, matP_b52, matP_b53, mul_zero, add_zero, zero_add] at e2 e3 ⊢
        · linear_combination ((r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹) * e2 -
            (lam2 : ℂ) * ((r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹) * e3
        · linear_combination ((r2 : ℂ) + Complex.I * (r2 : ℂ)⁻¹) * e2 -
            (lam2 : ℂ) * ((r2 : ℂ) - Complex.I * (r2 : ℂ)⁻¹) * e3
      have hF2 : ∀ r' : Fin 8, matP 0 0 * cA r' + matP 0 1 * cB r' ∈ FieldF2 := fun r' =>
        FieldF2.add_mem
          (FieldF2.mul_mem (matP_0_mem_F2 true 0 (Or.inl rfl)) (F1_subset_F2 (hcA_F1 r')))
          (FieldF2.mul_mem (matP_0_mem_F2 true 1 (Or.inr rfl)) (F1_subset_F2 (hcB_F1 r')))
      obtain ⟨h3, h2neg⟩ := matP_block1_eq (hF2 3) (FieldF2.neg_mem (hF2 2)) s1 hrel
      obtain ⟨ha2, hb2⟩ := matP_block0_eq (hcA_F1 2) (hcB_F1 2) true (neg_eq_zero.mp h2neg)
      obtain ⟨ha3, hb3⟩ := matP_block0_eq (hcA_F1 3) (hcB_F1 3) true h3
      exact ⟨ha2, hb2, ha3, hb3⟩
    fin_cases r
    · simp at hr
    · simp at hr
    · exact ⟨h23.1, h23.2.1⟩
    · exact ⟨h23.2.2.1, h23.2.2.2⟩
    · cases conjFlag
      · exact matP_block0_eq (hcA_F1 4) (hcB_F1 4) false
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff4 4).symm)
      · exact matP_block0_eq (hcA_F1 4) (hcB_F1 4) true
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff 4).symm)
    · cases conjFlag
      · exact matP_block0_eq (hcA_F1 5) (hcB_F1 5) false
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff4 5).symm)
      · exact matP_block0_eq (hcA_F1 5) (hcB_F1 5) true
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff 5).symm)
    · cases conjFlag
      · exact matP_block0_eq (hcA_F1 6) (hcB_F1 6) true
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff 6).symm)
      · exact matP_block0_eq (hcA_F1 6) (hcB_F1 6) false
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff4 6).symm)
    · cases conjFlag
      · exact matP_block0_eq (hcA_F1 7) (hcB_F1 7) true
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff 7).symm)
      · exact matP_block0_eq (hcA_F1 7) (hcB_F1 7) false
          (by simpa [Fin.sum_univ_four, matP] using (hcoeff4 7).symm)
  have hrec : ∀ u : Fin 8 → ℝ,
      (evalAR rho1 (linZ T u) : ℂ) = cA 0 * (evalAR rho1 u : ℂ) + cA 1 * (evalBR rho1 u : ℂ) ∧
      (evalBR rho1 (linZ T u) : ℂ) = cB 0 * (evalAR rho1 u : ℂ) + cB 1 * (evalBR rho1 u : ℂ) := by
    have hmulG' : Ginv * matG.map (algebraMap SpL ℂ) = 1 := by rw [← hUG, Units.inv_mul]
    have hjA : ∀ j : Fin 8, ∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k =
          cA 0 * (matG 0 j : ℂ) + cA 1 * (matG 1 j : ℂ) := fun j => by
      have hid : ∑ r : Fin 8, cA r * (matG r j : ℂ) =
          ∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k := by
        simp only [cA]; rw [Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _, Finset.sum_comm]
        have he : ∀ l : Fin 8,
            (∑ r : Fin 8, (∑ k : Fin 4, (T ⟨k.1, by omega⟩ l : ℂ) * oBas (qRt 0) k) *
              Ginv l r * (matG r j : ℂ)) =
            (∑ k : Fin 4, (T ⟨k.1, by omega⟩ l : ℂ) * oBas (qRt 0) k) *
              if l = j then 1 else 0 := fun l => by
          have hg := congrFun (congrFun hmulG' l) j
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hg
          rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by
            change _ = _ * (Ginv l r * (matG r j : ℂ)); ring
        exact (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun l _ =>
          he l).trans (by simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte])
      rw [← hid, Fin.sum_univ_eight]
      simp [(hvan_tail 2 (by omega)).1, (hvan_tail 3 (by omega)).1,
        (hvan_tail 4 (by omega)).1, (hvan_tail 5 (by omega)).1,
        (hvan_tail 6 (by omega)).1, (hvan_tail 7 (by omega)).1]
    have hjB : ∀ j : Fin 8, ∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k =
          cB 0 * (matG 0 j : ℂ) + cB 1 * (matG 1 j : ℂ) := fun j => by
      have hid : ∑ r : Fin 8, cB r * (matG r j : ℂ) =
          ∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k := by
        simp only [cB]; rw [Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _, Finset.sum_comm]
        have he : ∀ l : Fin 8,
            (∑ r : Fin 8, (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ l : ℂ) * oBas (qRt 0) k) *
              Ginv l r * (matG r j : ℂ)) =
            (∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ l : ℂ) * oBas (qRt 0) k) *
              if l = j then 1 else 0 := fun l => by
          have hg := congrFun (congrFun hmulG' l) j
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hg
          rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by
            change _ = _ * (Ginv l r * (matG r j : ℂ)); ring
        exact (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun l _ =>
          he l).trans (by simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte])
      rw [← hid, Fin.sum_univ_eight]
      simp [(hvan_tail 2 (by omega)).2, (hvan_tail 3 (by omega)).2,
        (hvan_tail 4 (by omega)).2, (hvan_tail 5 (by omega)).2,
        (hvan_tail 6 (by omega)).2, (hvan_tail 7 (by omega)).2]
    have hsum0 : ∀ u : Fin 8 → ℝ,
        ∑ j : Fin 8, (u j : ℂ) * (matG 0 j : ℂ) = (evalAR rho1 u : ℂ) := fun u => by
      rw [Fin.sum_univ_eight]; simp [matG_val, evalAR, Fin.sum_univ_four, qRt, oBasis_ofReal]
    have hsum1 : ∀ u : Fin 8 → ℝ,
        ∑ j : Fin 8, (u j : ℂ) * (matG 1 j : ℂ) = (evalBR rho1 u : ℂ) := fun u => by
      rw [Fin.sum_univ_eight]; simp [matG_val, evalBR, Fin.sum_univ_four, qRt, oBasis_ofReal]
    intro u; constructor
    · calc (evalAR rho1 (linZ T u) : ℂ)
          = ∑ j : Fin 8, (u j : ℂ) *
              ∑ k : Fin 4, (T ⟨k.1, by omega⟩ j : ℂ) * oBas (qRt 0) k := by
              simp only [evalAR, linZ, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sum,
                Complex.ofReal_mul, Complex.ofReal_intCast, qRt, oBasis_ofReal,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = cA 0 * (evalAR rho1 u : ℂ) + cA 1 * (evalBR rho1 u : ℂ) := by
              simp_rw [hjA, mul_add, Finset.sum_add_distrib, ← hsum0, ← hsum1, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · calc (evalBR rho1 (linZ T u) : ℂ)
          = ∑ j : Fin 8, (u j : ℂ) *
              ∑ k : Fin 4, (T ⟨k.1 + 4, by omega⟩ j : ℂ) * oBas (qRt 0) k := by
              simp only [evalBR, linZ, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sum,
                Complex.ofReal_mul, Complex.ofReal_intCast, qRt, oBasis_ofReal,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = cB 0 * (evalAR rho1 u : ℂ) + cB 1 * (evalBR rho1 u : ℂ) := by
              simp_rw [hjB, mul_add, Finset.sum_add_distrib, ← hsum0, ← hsum1, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hhl1 : (lam1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lam1_pos.ne'
  have hri1 : (r1 : ℂ) * (r1 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr r1_pos.ne')
  have hcross : ∀ {p q s t : ℂ}, p ∈ FieldF1 → q ∈ FieldF1 → s ∈ FieldF1 → t ∈ FieldF1 →
      (p * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) + q * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹)) *
        ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹) =
      (s * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) + t * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹)) *
        ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) →
      q = 0 ∧ s = 0 ∧ p = t := fun {p q s t} hp hq hs ht he => by
    have hmul : (r1 : ℂ) ^ 2 *
        ((p * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) + q * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹)) *
          ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹) -
         (s * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) + t * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹)) *
          ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹)) = 0 := by rw [sub_eq_zero.mpr he, mul_zero]
    have hri2 : (r1 : ℂ) ^ 2 * ((r1 : ℂ)⁻¹) ^ 2 = 1 := by rw [← mul_pow, hri1, one_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hpoly : (p + q - s - t) * (r1 : ℂ) ^ 4 +
        (-2 * Complex.I * (q + s)) * (r1 : ℂ) ^ 2 + (p - q + s - t) = 0 := by
      linear_combination hmul + 2 * Complex.I * (q + s) * (r1 : ℂ) ^ 2 * hri1 +
        (p - q + s - t) * ((r1 : ℂ) ^ 2 * ((r1 : ℂ)⁻¹) ^ 2) * hI2 - (p - q + s - t) * hri2
    let P : FieldF1[X] :=
      C ⟨p + q - s - t, FieldF1.sub_mem (FieldF1.sub_mem (FieldF1.add_mem hp hq) hs) ht⟩ * X ^ 4 +
      C ⟨-2 * Complex.I * (q + s), FieldF1.mul_mem
        (FieldF1.mul_mem (FieldF1.neg_mem (show (2 : ℂ) ∈ FieldF1 by
          rw [show (2 : ℂ) = 1 + 1 by norm_num]
          exact FieldF1.add_mem FieldF1.one_mem FieldF1.one_mem)) I_mem_F1)
        (FieldF1.add_mem hq hs)⟩ * X ^ 2 +
      C ⟨p - q + s - t, FieldF1.sub_mem (FieldF1.add_mem (FieldF1.sub_mem hp hq) hs) ht⟩
    have hP0 : P = 0 := by
      by_contra hne; refine r1_trans ⟨P, hne, ?_⟩
      simp only [P, map_add, map_mul, aeval_C, aeval_X_pow]; exact hpoly
    have e4 : p + q - s - t = 0 := by
      simpa [P, coeff_X_pow] using congrArg (fun u => (u.coeff 4 : ℂ)) hP0
    have e2 : -2 * Complex.I * (q + s) = 0 := by
      simpa [P, coeff_X_pow] using congrArg (fun u => (u.coeff 2 : ℂ)) hP0
    have e0 : p - q + s - t = 0 := by
      simpa [P, coeff_X_pow] using congrArg (fun u => (u.coeff 0 : ℂ)) hP0
    have eqs : q + s = 0 := (mul_eq_zero.mp e2).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact ⟨by linear_combination (1 / 2 : ℂ) * eqs + (1 / 4 : ℂ) * (e4 - e0),
      by linear_combination (1 / 2 : ℂ) * eqs - (1 / 4 : ℂ) * (e4 - e0),
      sub_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * (e4 + e0))⟩
  have e0 := hcoeff 0; have e1 := hcoeff 1
  rw [Fin.sum_univ_four] at e0 e1
  have he0_1 : evalAR rho1 (Pi.single 0 1) = 1 ∧ evalBR rho1 (Pi.single 0 1) = 0 := by
    simp [evalAR_single, evalBR_single, oBasR]
  cases conjFlag
  · have hz0 : ∀ l : Fin 8, l ≠ 0 → l ≠ 4 → matP l 0 = 0 := fun l h0 h4 => by
      fin_cases l <;> first | rfl | contradiction
    have hz1 : ∀ l : Fin 8, l ≠ 0 → l ≠ 4 → matP l 1 = 0 := fun l h0 h4 => by
      fin_cases l <;> first | rfl | contradiction
    simp only [Bool.false_eq_true, ↓reduceIte,
      show (⟨(0 : Fin 4).1, by omega⟩ : Fin 8) = 0 from rfl,
      show (⟨(1 : Fin 4).1, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨(2 : Fin 4).1, by omega⟩ : Fin 8) = 2 from rfl,
      show (⟨(3 : Fin 4).1, by omega⟩ : Fin 8) = 3 from rfl,
      hz0 1 (by simp) (by simp), hz0 2 (by simp) (by simp), hz0 3 (by simp) (by simp),
      hz1 1 (by simp) (by simp), hz1 2 (by simp) (by simp), hz1 3 (by simp) (by simp),
      matP_b00, matP_b01, mul_zero, add_zero] at e0 e1 ⊢
    obtain ⟨hB0, hA1', hAB⟩ := hcross (FieldF1.mul_mem lam1_mem_F1 (hcA_F1 0)) (hcB_F1 0)
      (FieldF1.mul_mem (FieldF1.mul_mem lam1_mem_F1 lam1_mem_F1) (hcA_F1 1))
      (FieldF1.mul_mem lam1_mem_F1 (hcB_F1 1))
      (by linear_combination -((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹) * e0 +
            (lam1 : ℂ) * ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) * e1)
    have hA1 : cA 1 = 0 := (mul_eq_zero.mp hA1').resolve_left (mul_ne_zero hhl1 hhl1)
    have hB1 : cB 1 = cA 0 := (mul_left_cancel₀ hhl1 hAB).symm
    let c₁ : ℝ := evalAR rho1 (linZ T (Pi.single 0 1))
    have hcA0 : cA 0 = (c₁ : ℂ) := by
      have := (hrec (Pi.single 0 1)).1
      simpa [hA1, he0_1.1, he0_1.2, c₁] using this.symm
    refine ⟨c₁, fun u => ?_⟩
    obtain ⟨hrA, hrB⟩ := hrec u
    rw [hcA0, hA1, zero_mul, add_zero] at hrA; rw [hB0, hB1, hcA0, zero_mul, zero_add] at hrB
    exact ⟨by exact_mod_cast hrA, by exact_mod_cast hrB⟩
  · have hz0 : ∀ l : Fin 8, l ≠ 0 → l ≠ 4 → matP l 0 = 0 := fun l h0 h4 => by
      fin_cases l <;> first | rfl | contradiction
    have hz1 : ∀ l : Fin 8, l ≠ 0 → l ≠ 4 → matP l 1 = 0 := fun l h0 h4 => by
      fin_cases l <;> first | rfl | contradiction
    simp only [↓reduceIte, show (⟨(0 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 4 from rfl,
      show (⟨(1 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 5 from rfl,
      show (⟨(2 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 6 from rfl,
      show (⟨(3 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 7 from rfl,
      hz0 5 (by simp) (by simp), hz0 6 (by simp) (by simp), hz0 7 (by simp) (by simp),
      hz1 5 (by simp) (by simp), hz1 6 (by simp) (by simp), hz1 7 (by simp) (by simp),
      matP_b00, matP_b01, matP_b40, matP_b41, mul_zero, add_zero] at e0 e1 ⊢
    obtain ⟨hB1', hA0', hBA⟩ := hcross
      (FieldF1.mul_mem (FieldF1.mul_mem lam1_mem_F1 lam1_mem_F1) (hcA_F1 1))
      (FieldF1.mul_mem lam1_mem_F1 (hcB_F1 1))
      (FieldF1.mul_mem lam1_mem_F1 (hcA_F1 0))
      (hcB_F1 0)
      (by linear_combination ((r1 : ℂ) + Complex.I * (r1 : ℂ)⁻¹) * e0 -
            (lam1 : ℂ) * ((r1 : ℂ) - Complex.I * (r1 : ℂ)⁻¹) * e1)
    have hB1 : cB 1 = 0 := (mul_eq_zero.mp hB1').resolve_left hhl1
    have hA0 : cA 0 = 0 := (mul_eq_zero.mp hA0').resolve_left hhl1
    let c₁ : ℝ := evalBR rho1 (linZ T (Pi.single 0 1)) / lam1
    have hcB0 : cB 0 = ((c₁ * lam1 : ℝ) : ℂ) := by
      have := (hrec (Pi.single 0 1)).2
      rw [hB1, he0_1.1, he0_1.2] at this; simp only [c₁, div_mul_cancel₀ _ lam1_pos.ne']
      simpa using this.symm
    have hcA1 : cA 1 = ((c₁ / lam1 : ℝ) : ℂ) := by
      rw [hcB0] at hBA; push_cast at hBA ⊢
      exact (eq_div_iff hhl1).mpr (mul_left_cancel₀ hhl1 (by linear_combination hBA))
    refine ⟨c₁, fun u => ?_⟩
    obtain ⟨hrA, hrB⟩ := hrec u
    rw [hA0, hcA1, zero_mul, zero_add] at hrA; rw [hcB0, hB1, zero_mul, add_zero] at hrB
    exact ⟨by exact_mod_cast hrA, by exact_mod_cast hrB⟩

private lemma not_kiso : ¬ ∃ ψ : Tor8 → Tor8, IsSmoothDiffeo 4 ψ ∧
      PullsBackForm 4 KM KN ψ ∧ PullsBackComplex 4 KM KN ψ := by
  rintro ⟨ψ, ⟨hψ, _⟩, hω, hJ⟩
  obtain ⟨F, T, hF, hcov, heq⟩ := lift_t8 ψ hψ
  let G : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun w => pLin (F (phiEq.symm w))
  let pCLM : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℂ) := pLin.toContinuousLinearMap
  let pSym : (Fin 4 → ℂ) →L[ℝ] (Fin 8 → ℝ) := phiEq.symm.toContinuousLinearMap
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := pCLM.contDiff.comp (hF.comp pSym.contDiff)
  have hGfd : ∀ w : Fin 4 → ℂ,
      fderiv ℝ G w = pCLM.comp ((fderiv ℝ F (phiEq.symm w)).comp pSym) := fun w =>
    (pCLM.hasFDerivAt.comp w
      (((hF.differentiable (by simp) _).hasFDerivAt).comp w pSym.hasFDerivAt)).fderiv
  have hGhol : ∀ w v : Fin 4 → ℂ, fderiv ℝ G w (Complex.I • v) = Complex.I • fderiv ℝ G w v :=
    fun w v => by
      let x := phiEq.symm w
      let u : EucSpace 4 := pEuc.symm v
      have hJx := hJ (mkT x) u
      simp only [KM, KN, mkKT, mfd_cov hF hcov x] at hJx
      have hJu : pEuc (cJ u) = Complex.I • v := by
        rw [phiEuc_cJ, pEuc.apply_symm_apply]
      have h1 : pEuc (cJ (euc8.symm (fderiv ℝ F x (euc8 u)))) =
          pEuc (euc8.symm (fderiv ℝ F x (euc8 (cJ u)))) :=
        congrArg pEuc hJx
      rw [phiEuc_cJ] at h1
      have h2 : pEuc (euc8.symm (fderiv ℝ F x (euc8 (cJ u)))) =
          fderiv ℝ G w (Complex.I • v) := by
        rw [hGfd]; simp only [ContinuousLinearMap.comp_apply, pCLM, pSym, x]
        have : euc8 (cJ u) = phiEq.symm (Complex.I • v) :=
          phiEq.injective (by simpa [pEuc] using hJu)
        rw [this]; rfl
      have h3 : pEuc (euc8.symm (fderiv ℝ F x (euc8 u))) = fderiv ℝ G w v := by
        rw [hGfd]; simp only [ContinuousLinearMap.comp_apply, pCLM, pSym, x]
        have : euc8 u = phiEq.symm v := phiEq.injective (by simp [u, pEuc])
        rw [this]; rfl
      rw [← h2, ← h3, h1.symm]
  obtain ⟨CF, hCF⟩ := bdd_fd_lat hF heq
  obtain ⟨L, hL⟩ := cpx_aff_bdd G hGs hGhol
    ⟨‖pCLM‖ * (max CF 0 * ‖pSym‖), fun w => by
      rw [hGfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((hCF _).trans (le_max_left _ _)) (norm_nonneg _)))
          (norm_nonneg _))⟩
  have hinter : ∀ u : Fin 8 → ℝ, L (pLin u) = pLin (linZ T u) := fun u => by
    have hlinZ : ∀ z : Fin 8 → ℤ,
        L (pLin (fun i => (z i : ℝ))) = pLin (linZ T (fun i => (z i : ℝ))) := fun z => by
      have hg := hL (pLin (fun i => (z i : ℝ)))
      have he := congrArg pLin (heq 0 z)
      simp only [G, zero_add, map_add] at hg he
      have hsym : phiEq.symm (pLin (fun i => (z i : ℝ))) = fun i => (z i : ℝ) :=
        phiEq.symm_apply_apply _
      have hsym0 : phiEq.symm 0 = 0 := map_zero _
      rw [hsym, hsym0, he] at hg; exact add_left_cancel hg.symm
    have hu : u = ∑ j : Fin 8, u j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    have hzj : ∀ j : Fin 8, L (pLin (Pi.single j 1)) = pLin (linZ T (Pi.single j 1)) :=
      fun j => by
        convert hlinZ (Pi.single j 1) using 3 <;> (ext i; simp [Pi.single_apply])
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [map_sum, LinearMap.map_smul_of_tower, hzj]
  obtain ⟨c₁, hc1⟩ := row0_tr T L false (by simpa using hinter)
  let t : Fin 4 → ℤ := fun k => T ⟨k.1, by omega⟩ 0
  have hc1_eq : c₁ = ∑ k : Fin 4, (t k : ℝ) * oBasR rho1 k := by
    have h0 := (hc1 (Pi.single 0 1)).1
    have he0 : evalAR rho1 (Pi.single 0 1) = 1 := by simp [evalAR_single, oBasR]
    rw [he0, mul_one] at h0; rw [← h0]
    simp [evalAR, linZ, Pi.single_apply, t]
  have hT_all : ∀ (i : Fin 4) (u : Fin 8 → ℝ), evalA i (fun l => (linZ T u l : ℂ)) =
        (∑ k : Fin 4, (t k : ℂ) * oBas (qRt i) k) * evalA i (fun l => (u l : ℂ)) ∧
      evalB i (fun l => (linZ T u l : ℂ)) =
        (∑ k : Fin 4, (t k : ℂ) * oBas (qRt i) k) * evalB i (fun l => (u l : ℂ)) := by
    have hbasis : ∀ (i : Fin 4) (j : Fin 8), evalA i (fun l => (linZ T (Pi.single j 1) l : ℂ)) =
          (∑ k : Fin 4, (t k : ℂ) * oBas (qRt i) k) *
            evalA i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) ∧
        evalB i (fun l => (linZ T (Pi.single j 1) l : ℂ)) =
          (∑ k : Fin 4, (t k : ℂ) * oBas (qRt i) k) *
            evalB i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) := fun i j => by
      obtain ⟨hAj, hBj⟩ := hc1 (Pi.single j 1)
      have hlin_s : ∀ l : Fin 8, linZ T (Pi.single j 1) l = (T l j : ℝ) := fun l => by
        simp [linZ, Pi.single_apply]
      let aJ : Fin 4 → ℤ := fun k => if j.1 = k.1 then 1 else 0
      let bJ : Fin 4 → ℤ := fun k => if j.1 = k.1 + 4 then 1 else 0
      have haR : evalAR rho1 (Pi.single j 1) = ∑ k : Fin 4, (aJ k : ℝ) * oBasR rho1 k := by
        fin_cases j <;> simp [evalAR, Pi.single_apply, Fin.sum_univ_four, aJ]
      have hbR : evalBR rho1 (Pi.single j 1) = ∑ k : Fin 4, (bJ k : ℝ) * oBasR rho1 k := by
        fin_cases j <;> simp [evalBR, Pi.single_apply, Fin.sum_univ_four, bJ]
      have haC : evalA i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) =
          ∑ k : Fin 4, (aJ k : ℂ) * oBas (qRt i) k := by
        fin_cases j <;> simp [evalA, Pi.single_apply, Fin.sum_univ_four, aJ]
      have hbC : evalB i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) =
          ∑ k : Fin 4, (bJ k : ℂ) * oBas (qRt i) k := by
        fin_cases j <;> simp [evalB, Pi.single_apply, Fin.sum_univ_four, bJ]
      rw [hc1_eq, haR] at hAj; simp only [evalAR, hlin_s] at hAj
      rw [hc1_eq, hbR] at hBj; simp only [evalBR, hlin_s] at hBj
      rw [haC, hbC]; simp only [evalA, evalB, hlin_s, Complex.ofReal_intCast]
      exact ⟨order_mul_unique hAj i, order_mul_unique hBj i⟩
    intro i u
    have hu : u = ∑ j : Fin 8, u j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    have hexpA : ∀ v : Fin 8 → ℝ, evalA i (fun l => (v l : ℂ)) = ∑ j : Fin 8, (v j : ℂ) *
          evalA i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) := fun v => by
      simp only [evalA, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single ⟨k.1, by omega⟩
        (fun j _ hj => by
          rw [Pi.single_eq_of_ne (show (⟨k.1, by omega⟩ : Fin 8) ≠ j from hj.symm)]; simp)
        (fun g => absurd (Finset.mem_univ _) g)]; simp
    have hexpB : ∀ v : Fin 8 → ℝ, evalB i (fun l => (v l : ℂ)) = ∑ j : Fin 8, (v j : ℂ) *
          evalB i (fun l => ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) l : ℂ)) := fun v => by
      simp only [evalB, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single ⟨k.1 + 4, by omega⟩
        (fun j _ hj => by
          rw [Pi.single_eq_of_ne (show (⟨k.1 + 4, by omega⟩ : Fin 8) ≠ j from hj.symm)]; simp)
        (fun g => absurd (Finset.mem_univ _) g)]; simp
    have hlinA : evalA i (fun l => (linZ T u l : ℂ)) =
        ∑ j : Fin 8, (u j : ℂ) * evalA i (fun l => (linZ T (Pi.single j 1) l : ℂ)) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, evalA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hlinB : evalB i (fun l => (linZ T u l : ℂ)) =
        ∑ j : Fin 8, (u j : ℂ) * evalB i (fun l => (linZ T (Pi.single j 1) l : ℂ)) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, evalB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨?_, ?_⟩
    · rw [hlinA, hexpA u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(hbasis i j).1]; ring
    · rw [hlinB, hexpB u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(hbasis i j).2]; ring
  have hL_diag : ∀ w : Fin 4 → ℂ, L w = ![((c₁ : ℂ) * w 0),
              ((∑ k : Fin 4, (t k : ℝ) * oBasR rho2 k : ℝ) : ℂ) * w 1,
              (∑ k : Fin 4, (t k : ℂ) * oBas (qRt 2) k) * w 2,
              (∑ k : Fin 4, (t k : ℂ) * oBas (qRt 2) k) * w 3] := fun w => by
    let u := phiEq.symm w
    have hw : pLin u = w := phiEq.apply_symm_apply w
    rw [← hw, hinter u]
    have h1R : evalAR rho2 (linZ T u) = (∑ k : Fin 4, (t k : ℝ) * oBasR rho2 k) * evalAR rho2 u ∧
        evalBR rho2 (linZ T u) =
        (∑ k : Fin 4, (t k : ℝ) * oBasR rho2 k) * evalBR rho2 u := by
      obtain ⟨hA, hB⟩ := hT_all 1 u
      simp only [evalA, evalB, qRt, oBasis_ofReal] at hA hB
      exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
    ext m; fin_cases m
    · apply Complex.ext <;> simp [pLin, (hc1 u).1, (hc1 u).2] <;> ring
    · apply Complex.ext <;> simp [pLin, h1R.1, h1R.2] <;> ring
    · dsimp only [Fin.isValue, pLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [(hT_all 2 u).1]; simp; ring
    · simp [pLin, (hT_all 2 u).2]
  have hfdG0 : ∀ v : Fin 4 → ℂ, fderiv ℝ G 0 v = L v := fun v => by
    have hhas : HasFDerivAt G
        ({ toLinearMap := L.restrictScalars ℝ
           cont := (L.restrictScalars ℝ).continuous_of_finiteDimensional } :
          (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ)) 0 := by
      have : G = fun w => G 0 + L w := funext hL
      rw [this]
      simpa using (hasFDerivAt_const (G 0) (0 : Fin 4 → ℂ)).add
        ({ toLinearMap := L.restrictScalars ℝ
           cont := (L.restrictScalars ℝ).continuous_of_finiteDimensional } :
          (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ)).hasFDerivAt
    rw [hhas.fderiv]; rfl
  let v₀ : Fin 4 → ℂ := Pi.single 0 1
  have hpull := hω (mkT 0) (pEuc.symm v₀) (pEuc.symm (Complex.I • v₀))
  have hmv : ∀ v : Fin 4 → ℂ, pEuc (mfderiv (eucModel 4) (eucModel 4) ψ (mkT 0) (pEuc.symm v)) =
        L v := fun v => by
    rw [← hfdG0 v, hGfd 0, mfd_cov hF hcov 0]; simp only [ContinuousLinearMap.comp_apply]
    change pLin (euc8 (euc8.symm (fderiv ℝ F 0 (euc8 (pEuc.symm v))))) =
      pLin (fderiv ℝ F (phiEq.symm 0) (phiEq.symm v))
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl
  change cOm (fun _ =>
    1) (mfderiv (eucModel 4) (eucModel 4) ψ (mkT 0) (pEuc.symm v₀))
      (mfderiv (eucModel 4) (eucModel 4) ψ (mkT 0) (pEuc.symm (Complex.I • v₀))) =
    cOm wgtM (pEuc.symm v₀) (pEuc.symm (Complex.I • v₀)) at hpull
  change omCpx (fun _ => 1)
      (pEuc (mfderiv (eucModel 4) (eucModel 4) ψ (mkT 0) (pEuc.symm v₀)))
      (pEuc (mfderiv (eucModel 4) (eucModel 4) ψ (mkT 0) (pEuc.symm (Complex.I • v₀)))) =
    omCpx wgtM (pEuc (pEuc.symm v₀)) (pEuc (pEuc.symm (Complex.I • v₀))) at hpull
  rw [hmv, hmv, pEuc.apply_symm_apply, pEuc.apply_symm_apply] at hpull
  have hLv0 : L v₀ = Pi.single 0 (c₁ : ℂ) := by
    ext m; fin_cases m <;> simp [hL_diag, v₀]
  have hLIv0 : L (Complex.I • v₀) = Pi.single 0 (Complex.I * (c₁ : ℂ)) := by
    rw [map_smul, hLv0]; ext m; simp [Pi.single_apply]
  rw [hLv0, hLIv0] at hpull
  have h01 : (1 : Fin 4) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have h02 : (2 : Fin 4) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have h03 : (3 : Fin 4) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  simp only [omCpx, Fin.sum_univ_four, Fin.isValue, v₀, Pi.single_apply, Pi.smul_apply, wgtM, om0,
    ↓reduceIte, h01, h02, h03, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
        Complex.zero_im, smul_eq_mul] at hpull
  have hsq : c₁ ^ 2 = mu1 := by linarith
  exact no_sqrt_mu_in_order t (by rw [← hc1_eq]; exact hsq)

private lemma not_sc4 (W : Set Tor8) (hW : IsCompactComplexSubmanifold 4 KM 4 W) :
    ¬ IsBiholomorphicToConjugate 4 KM 4 W := by
  obtain ⟨_, hWcomp, hWne, hWchart⟩ := hW
  have hWopen : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨φ, hxφ, _, hcut⟩ := hWchart x hx
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
    exact (hcut y hy).mpr fun i hi => absurd hi (not_le_of_gt i.2)
  have hWuniv : W = Set.univ := IsClopen.eq_univ ⟨hWcomp.isClosed, hWopen⟩ hWne
  have hmem : ∀ p : Tor8, p ∈ W := fun p => hWuniv ▸ Set.mem_univ p
  have hall_tan : ∀ (p : Tor8) (v : TangentSpace (eucModel 4) p),
      IsSubmanifoldTangent 4 KM.J 4 W p v := fun p v => by
    obtain ⟨φ, hpφ, had⟩ := hWchart p (hmem p)
    exact ⟨φ, hpφ, had, fun i hi => absurd hi (not_le_of_gt i.2)⟩
  rintro ⟨f, g, hgf, _, hf, hg⟩
  let fM : Tor8 → Tor8 := fun p => (f ⟨p, hmem p⟩).1
  let gM : Tor8 → Tor8 := fun p => (g ⟨p, hmem p⟩).1
  have hgfM : ∀ p, gM (fM p) = p := fun p => congrArg Subtype.val (hgf ⟨p, hmem p⟩)
  have hanti_global : ∀ (h : W → W), IsAntiHolomorphicMap 4 KM 4 W h →
      let hM : Tor8 → Tor8 := fun p => (h ⟨p, hmem p⟩).1
      ContMDiff (eucModel 4) (eucModel 4) (⊤ : ℕ∞) hM ∧
      ∀ (p : Tor8) (v : TangentSpace (eucModel 4) p),
        cJ (mfderiv (eucModel 4) (eucModel 4) hM p v) =
          -mfderiv (eucModel 4) (eucModel 4) hM p (cJ v) := fun h hh => by
    refine ⟨fun p => ?_, fun p v => ?_⟩
    · obtain ⟨U, F, hUo, hpU, hFc, hFeq, _⟩ := hh ⟨p, hmem p⟩
      have hev : F =ᶠ[nhds p] fun q => (h ⟨q, hmem q⟩).1 := by
        filter_upwards [hUo.mem_nhds hpU] with q hq; exact hFeq ⟨q, hmem q⟩ hq
      exact (hFc.contMDiffAt (hUo.mem_nhds hpU)).congr_of_eventuallyEq hev.symm
    · obtain ⟨U, F, hUo, hpU, hFc, hFeq, hFJ⟩ := hh ⟨p, hmem p⟩
      have hev : (fun q => (h ⟨q, hmem q⟩).1) =ᶠ[nhds p] F := by
        filter_upwards [hUo.mem_nhds hpU] with q hq; exact (hFeq ⟨q, hmem q⟩ hq).symm
      have hmf : mfderiv (eucModel 4) (eucModel 4) (fun q => (h ⟨q, hmem q⟩).1) p =
          mfderiv (eucModel 4) (eucModel 4) F p := by
        have hFmd := (hFc.contMDiffAt (hUo.mem_nhds hpU)).mdifferentiableAt (by simp)
        exact (hFmd.hasMFDerivAt.congr_of_eventuallyEq hev).mfderiv
      rw [hmf]; exact hFJ v (hall_tan p v)
  obtain ⟨hfM_s, hfM_J⟩ := hanti_global f hf
  obtain ⟨hgM_s, _⟩ := hanti_global g hg
  obtain ⟨F, T, hF, hcovF, heqF⟩ := lift_t8 fM hfM_s
  obtain ⟨Gf, Tg, hGf, hcovG, heqG⟩ := lift_t8 gM hgM_s
  have hTgT : Tg * T = 1 := by
    have hint : ∀ x : Fin 8 → ℝ, isIntVec (Gf (F x) - x) := fun x =>
      mkT_eq.mp (by rw [← hcovG, ← hcovF, hgfM])
    have hconst := isIntVec_const_of_continuous
      ((hGf.continuous.comp hF.continuous).sub continuous_id) hint 0
    ext i j
    let ej : Fin 8 → ℤ := Pi.single j 1
    have h1 := hconst (fun l => (ej l : ℝ))
    have hF1 : F (fun l => (ej l : ℝ)) = F 0 + fun l => ((T l j : ℤ) : ℝ) := by
      simpa [zero_add, linZ, ej, Pi.single_apply] using heqF 0 ej
    simp only [Function.comp_apply, Pi.sub_apply, id_eq] at h1
    rw [hF1, heqG (F 0) (fun l => T l j)] at h1
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, linZ, LinearMap.coe_mk, AddHom.coe_mk,
      ej, Pi.single_apply] at hi
    have hsum : ∑ l : Fin 8, (Tg i l : ℝ) * (T l j : ℝ) = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> (simp [hij] at hi ⊢; linarith)
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> (simp only [hij, ↓reduceIte] at hsum ⊢; exact_mod_cast hsum)
  let cjV : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    ({ toFun := fun w m => conj (w m)
       map_add' := fun _ _ => by ext; simp
       map_smul' := fun _ _ => by ext; simp [Complex.real_smul] } :
      (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ)).toContinuousLinearMap
  let pCLM : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℂ) := pLin.toContinuousLinearMap
  let pSym : (Fin 4 → ℂ) →L[ℝ] (Fin 8 → ℝ) := phiEq.symm.toContinuousLinearMap
  let G : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun w => cjV (pCLM (F (pSym w)))
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G :=
    cjV.contDiff.comp (pCLM.contDiff.comp (hF.comp pSym.contDiff))
  have hGfd : ∀ w : Fin 4 → ℂ, fderiv ℝ G w =
      cjV.comp (pCLM.comp ((fderiv ℝ F (pSym w)).comp pSym)) := fun w =>
    (cjV.hasFDerivAt.comp w (pCLM.hasFDerivAt.comp w
      (((hF.differentiable (by simp) _).hasFDerivAt).comp w pSym.hasFDerivAt))).fderiv
  have hGhol : ∀ w v : Fin 4 → ℂ, fderiv ℝ G w (Complex.I • v) = Complex.I • fderiv ℝ G w v :=
    fun w v => by
      let x := phiEq.symm w
      let u : EucSpace 4 := pEuc.symm v
      have h1 := congrArg pEuc (hfM_J (mkT x) u)
      rw [mfd_cov hF hcovF x] at h1
      have hpe : ∀ y, pEuc y = pLin (euc8 y) := fun _ => rfl
      have hcu : euc8 (cJ u) = pSym (Complex.I • v) := phiEq.injective (by
        change pEuc (cJ u) = phiEq (phiEq.symm (Complex.I • v))
        rw [phiEuc_cJ, pEuc.apply_symm_apply, phiEq.apply_symm_apply])
      have hu0 : euc8 u = pSym v := rfl
      have h2 : pCLM (fderiv ℝ F x (pSym (Complex.I • v))) =
          -(Complex.I • pCLM (fderiv ℝ F x (pSym v))) := by
        have : Complex.I • pCLM (fderiv ℝ F x (pSym v)) =
            -pCLM (fderiv ℝ F x (pSym (Complex.I • v))) := by
          let w1 : EucSpace 4 := euc8.symm (fderiv ℝ F x (euc8 u))
          let w2 : EucSpace 4 := euc8.symm (fderiv ℝ F x (euc8 (cJ u)))
          have h1' : pEuc (cJ w1) = pEuc (-w2) := h1
          rw [phiEuc_cJ, map_neg] at h1'
          have h1 : Complex.I • pLin (euc8 (euc8.symm (fderiv ℝ F x (euc8 u)))) =
            -pLin (euc8 (euc8.symm (fderiv ℝ F x (euc8 (cJ u))))) := h1'
          rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hcu,
            hu0] at h1
          exact h1
        rw [this, neg_neg]
      rw [hGfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, show pSym w = x from rfl, h2]
      ext m
      simp [cjV]
  obtain ⟨CF, hCF⟩ := bdd_fd_lat hF heqF
  obtain ⟨L0, hL0⟩ := cpx_aff_bdd G hGs hGhol
    ⟨‖cjV‖ * (‖pCLM‖ * (max CF 0 * ‖pSym‖)), fun w => by
      rw [hGfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            ((hCF _).trans (le_max_left _ _)) (norm_nonneg _)))
          (norm_nonneg _))) (norm_nonneg _))⟩
  let L : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun w => cjV (L0 (cjV w))
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun c w => by
        have hc : cjV (c • w) = conj c • cjV w := by ext m; simp [cjV]
        rw [hc, L0.map_smul]; ext m; simp [cjV] }
  have hinter : ∀ u : Fin 8 → ℝ, L (fun m => conj (pLin u m)) = pLin (linZ T u) := fun u => by
    have hzj : ∀ j : Fin 8,
        L (fun m => conj (pLin (Pi.single j 1) m)) = pLin (linZ T (Pi.single j 1)) :=
          fun j => by
      let ej : Fin 8 → ℤ := Pi.single j 1
      have hcast : (fun i => (ej i : ℝ)) = Pi.single j (1 : ℝ) := by
        ext i
        simp [ej, Pi.single_apply]
      have hg := hL0 (pLin (Pi.single j 1))
      have he := congrArg (fun v => cjV (pCLM v)) (heqF 0 ej)
      simp only [G, pSym, map_zero, zero_add, hcast, map_add] at hg he
      have hL0j : L0 (pLin (Pi.single j 1)) = cjV (pCLM (linZ T (Pi.single j 1))) :=
        add_left_cancel (a := cjV (pCLM (F 0))) (by
          have hg' : cjV (pCLM (F (Pi.single j 1))) =
              cjV (pCLM (F 0)) + L0 (pLin (Pi.single j 1)) := by
            have hps : phiEq.symm (pLin (Pi.single j 1)) = Pi.single j 1 :=
              phiEq.symm_apply_apply _
            have hg0 := hL0 (pLin (Pi.single j 1))
            dsimp only [G, pSym] at hg0
            change cjV (pCLM (F (phiEq.symm (pLin (Pi.single j 1))))) =
              cjV (pCLM (F (phiEq.symm 0))) + L0 (pLin (Pi.single j 1)) at hg0
            rwa [hps, map_zero] at hg0
          exact hg'.symm.trans he)
      have hcc : ∀ w : Fin 4 → ℂ, cjV (cjV w) = w := fun w => by ext m; simp [cjV]
      change cjV (L0 (cjV (cjV (pLin (Pi.single j 1))))) = _
      rw [hcc, hL0j, hcc]; rfl
    have hu : u = ∑ j : Fin 8, u j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    have hcs : ∀ v : Fin 8 → ℝ, (fun m => conj (pLin v m)) = cjV (pLin v) := fun _ => rfl
    have hLsmul : ∀ (r : ℝ) (w : Fin 4 → ℂ), L (r • w) = r • L w := fun r w => by
      change L ((r : ℂ) • w) = (r : ℂ) • L w; exact L.map_smul (r : ℂ) w
    have hcv_sum : ∀ s : Fin 8 → (Fin 4 → ℂ),
        (fun m => conj ((∑ j : Fin 8, s j) m)) = ∑ j : Fin 8, cjV (s j) := fun s => by
      ext m; simp [cjV]
    simp only [map_sum, map_smul, hcv_sum]; simp only [hLsmul]
    exact Finset.sum_congr rfl fun j _ => congrArg (u j • ·) (hzj j)
  obtain ⟨c₁, hc1⟩ := row0_tr T L true (by simpa using hinter)
  let s : Fin 4 → ℤ := fun k => T ⟨k.1, by omega⟩ 4
  have hc1_eq : c₁ / lam1 = ∑ k : Fin 4, (s k : ℝ) * oBasR rho1 k := by
    have h4 := (hc1 (Pi.single 4 1)).1
    have he4 : evalBR rho1 (Pi.single 4 1) = 1 := by simp [evalBR_single, oBasR]
    rw [he4, mul_one] at h4; rw [← h4]
    simp [evalAR, linZ, Pi.single_apply, s]
  have hs_ne : s ≠ 0 := fun hs0 => by
    have hc10 : c₁ = 0 := by
      have : c₁ / lam1 = 0 := by rw [hc1_eq, hs0]; simp
      exact (div_eq_zero_iff.mp this).resolve_right lam1_pos.ne'
    have hB4 := (hc1 (Pi.single 4 1)).2
    rw [hc10, zero_mul, zero_mul] at hB4
    have hlo : ∀ k : Fin 4, T ⟨k.1, by omega⟩ 4 = 0 := fun k => congrFun hs0 k
    have hhi_rat : (fun k : Fin 4 => (T ⟨k.1 + 4, by omega⟩ 4 : ℚ)) = 0 :=
      oBas_rat0 (by simpa [evalBR, linZ, Pi.single_apply] using hB4)
    have hcol4 : ∀ l : Fin 8, T l 4 = 0 := fun l => by
      by_cases hl : l.1 < 4
      · exact hlo ⟨l.1, hl⟩
      · have : (T ⟨l.1 - 4 + 4, by omega⟩ 4 : ℚ) = 0 := congrFun hhi_rat ⟨l.1 - 4, by omega⟩
        have he : (⟨l.1 - 4 + 4, by omega⟩ : Fin 8) = l := Fin.ext (by dsimp; omega)
        rw [he] at this; exact_mod_cast this
    have h14 := congrFun (congrFun hTgT 4) 4
    simp [Matrix.mul_apply, hcol4] at h14
  have hupper2 : ∀ j : Fin 8, evalA 2 (fun l => (linZ T (Pi.single j 1) l : ℂ)) =
        (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) * (matG 5 j : ℂ) := fun j => by
    have hAj := (hc1 (Pi.single j 1)).1
    let bJ : Fin 4 → ℤ := fun k => if j.1 = k.1 + 4 then 1 else 0
    have hbR : evalBR rho1 (Pi.single j 1) = ∑ k : Fin 4, (bJ k : ℝ) * oBasR rho1 k := by
      fin_cases j <;> simp [evalBR, Pi.single_apply, Fin.sum_univ_four, bJ]
    have hlin_s : ∀ l : Fin 8, linZ T (Pi.single j 1) l = (T l j : ℝ) := fun l => by
      simp [linZ, Pi.single_apply]
    rw [hc1_eq, hbR] at hAj; simp only [evalAR, hlin_s] at hAj
    have h2 := order_mul_unique hAj 2
    have hbG : ∑ k : Fin 4, (bJ k : ℂ) * oBas (qRt 2) k = (matG 5 j : ℂ) := by
      rw [matG_val]; fin_cases j <;> simp [bJ, Fin.sum_univ_four]
    rw [← hbG]; simpa [evalA, hlin_s] using h2
  obtain ⟨UG, hUG⟩ := matG_isUnit
  let Ginv : Matrix (Fin 8) (Fin 8) ℂ := ↑UG⁻¹
  have hmulG : matG.map (algebraMap SpL ℂ) * Ginv = 1 := by rw [← hUG, Units.mul_inv]
  have hrow2 : ∀ j : Fin 8, (∑ m : Fin 4, L (Pi.single m 1) 2 *
        ∑ r : Fin 8, matP ⟨m.1 + 4, by omega⟩ r * (matG r j : ℂ)) =
      (az : ℂ) * (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) * (matG 5 j : ℂ) := fun j => by
    have h2 := congrFun (hinter (Pi.single j 1)) 2
    have hw : (fun m : Fin 4 => conj (pLin (Pi.single j 1) m)) =
        ∑ m : Fin 4, dzForm ⟨m.1 + 4, by omega⟩ (pLin (Pi.single j 1)) • Pi.single m 1 := by
      ext m; simp [dzForm, Pi.single_apply]
    rw [hw] at h2
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dzForm_phiLin_single] at h2
    have hr : pLin (linZ T (Pi.single j 1)) 2 =
        (az : ℂ) * (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) * (matG 5 j : ℂ) := by
      simp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, hupper2 j, mul_assoc]
    rw [← hr, ← h2]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum5 :=
    Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun (j : Fin 8) _ =>
      congrArg (· * Ginv j 5) (hrow2 j)
  have hlhs0 : (∑ j : Fin 8, (∑ m : Fin 4, L (Pi.single m 1) 2 *
      ∑ r : Fin 8, matP ⟨m.1 + 4, by omega⟩ r * (matG r j : ℂ)) * Ginv j 5) = 0 := by
    have hmp5 : ∀ m : Fin 4, matP ⟨m.1 + 4, by omega⟩ 5 = 0 := fun m => by
      fin_cases m <;> rfl
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hg := congrFun (congrFun hmulG r) 5
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hg
    have he : (∑ j : Fin 8, L (Pi.single m 1) 2 *
        (matP ⟨m.1 + 4, by omega⟩ r * (matG r j : ℂ)) * Ginv j 5) =
        L (Pi.single m 1) 2 * matP ⟨m.1 + 4, by omega⟩ r * (if r = 5 then 1 else 0) := by
      rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        change _ = _ * ((matG r j : ℂ) * Ginv j 5); ring
    rw [he]; by_cases hr5 : r = 5 <;> simp [hr5, hmp5 m]
  have hrhs5 : (∑ j : Fin 8,
      (az : ℂ) * (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) * (matG 5 j : ℂ) * Ginv j 5) =
      (az : ℂ) * ∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k := by
    have hg := congrFun (congrFun hmulG 5) 5
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, ↓reduceIte] at hg
    have : (∑ j : Fin 8, (az : ℂ) * (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) *
        (matG 5 j : ℂ) * Ginv j 5) =
        (az : ℂ) * (∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k) *
          ∑ j : Fin 8, (matG 5 j : ℂ) * Ginv j 5 := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [this]; change _ * (∑ j : Fin 8, (algebraMap SpL ℂ) (matG 5 j) * Ginv j 5) = _
    rw [hg, mul_one]
  have heval2_zero : ∑ k : Fin 4, (s k : ℂ) * oBas (qRt 2) k = 0 :=
    (mul_eq_zero.mp (hrhs5 ▸ hlhs0 ▸ hsum5).symm).resolve_left
      (Complex.ofReal_ne_zero.mpr az_pos.ne')
  let qs : ℚ[X] := C (s 0 : ℚ) + C (4 * (s 1 : ℚ)) * X +
    C (4 * (s 2 : ℚ)) * X ^ 2 + C (4 * (s 3 : ℚ)) * X ^ 3
  have hdeg : qs.natDegree ≤ 3 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_
      (le_trans (natDegree_C_mul_le _ (X ^ 3)) (by simp)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_
      (le_trans (natDegree_C_mul_le _ (X ^ 2)) (by simp)))
    exact le_trans (natDegree_add_le _ _) (max_le (by simp)
      (le_trans (natDegree_C_mul_le _ X) (by simp)))
  have hmin2 : minpoly ℚ (qRt 2) = p4 :=
    (minpoly.eq_of_irreducible_of_monic p4_irreducible (qRoot_aeval 2) p4_monic).symm
  have hdvd : p4 ∣ qs := hmin2 ▸ minpoly.dvd ℚ (qRt 2) (by
    rw [Fin.sum_univ_four] at heval2_zero; simp only [oBas, Fin.isValue] at heval2_zero
    simp only [qs, aeval_def, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eq_ratCast,
      Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
    linear_combination heval2_zero)
  have hqs0 : qs = 0 := by
    by_contra hne
    have := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [p4_natDegree] at this; omega
  refine hs_ne (funext fun k => ?_)
  fin_cases k
  · have hc : (s 0 : ℚ) = 0 := by simpa [qs, coeff_X_pow] using congrArg (fun r => r.coeff 0) hqs0
    exact_mod_cast hc
  · have hc := congrArg (fun r => r.coeff 1) hqs0
    simp only [qs, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
      mul_ite, mul_one, mul_zero] at hc
    norm_num at hc; exact_mod_cast hc
  · have hc := congrArg (fun r => r.coeff 2) hqs0
    simp only [qs, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
      mul_ite, mul_one, mul_zero] at hc
    norm_num at hc; exact_mod_cast hc
  · have hc := congrArg (fun r => r.coeff 3) hqs0
    simp only [qs, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero,
      mul_ite, mul_one, mul_zero] at hc
    norm_num at hc; exact_mod_cast hc

/-! ### Section 5. Non-existence of compact complex submanifolds `W ⊆ Tor8` of complex dimension
`k ∈ {1, 2, 3}` (via holomorphic ball charts, smooth partition of unity, Piola–Stokes exactness,
telescoping periodic de Rham lemma, Sard + IFT degree integrality, and `hdg_van`) -/

private def r2cLin (k : ℕ) : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin k → ℂ) :=
  ({ toFun := fun x => ∑ a : Fin (2 * k), x a • cpxRBas k a, invFun := fun w a =>
       if a.1 % 2 = 0 then (w ⟨a.1 / 2, by omega⟩).re else (w ⟨a.1 / 2, by omega⟩).im
     left_inv := fun x => by
       ext a
       have hli : LinearIndependent ℝ (cpxRBas k) := by
         simpa [stdCpxRealModuleBasis] using (stdCpxRealModuleBasis k).linearIndependent
       have heq := (stdCpxRealBasis_sum_eq (∑ b : Fin (2 * k), x b • cpxRBas k b)).symm
       let y : Fin (2 * k) → ℝ := fun b =>
         if b.1 % 2 = 0 then ((∑ c, x c • cpxRBas k c) ⟨b.1 / 2, by omega⟩).re
         else ((∑ c, x c • cpxRBas k c) ⟨b.1 / 2, by omega⟩).im
       have hsub0 : ∑ b : Fin (2 * k), (x b - y b) • cpxRBas k b = 0 := by
         simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq.symm
       have h0 := Fintype.linearIndependent_iff.mp hli (fun b => x b - y b) hsub0 a
       exact (sub_eq_zero.mp h0).symm
     right_inv := fun w => (stdCpxRealBasis_sum_eq w).symm
     map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
     map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] } :
    (Fin (2 * k) → ℝ) ≃ₗ[ℝ] (Fin k → ℂ)).toContinuousLinearEquiv

private lemma realToCpxLin_single (k : ℕ) (a : Fin (2 * k)) :
    r2cLin k (Pi.single a 1) = cpxRBas k a := by
  change ∑ b : Fin (2 * k), (Pi.single a (1 : ℝ) : Fin (2 * k) → ℝ) b • cpxRBas k b = _
  simp [Pi.single_apply]

private lemma realToCpxLin_norm_le {k : ℕ} {x : Fin (2 * k) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) : ‖r2cLin k x‖ ≤ 2 * R := by
  refine pi_norm_le_iff_of_nonneg (by linarith) |>.mpr fun j => ?_
  have hre : |(r2cLin k x j).re| ≤ R := by
    have : (r2cLin k x j).re = x ⟨2 * j.1, by omega⟩ := by
      have hc := congrFun ((r2cLin k).left_inv x) ⟨2 * j.1, by omega⟩
      have hm : (2 * j.1) % 2 = 0 := by omega
      have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simpa [r2cLin, hm, hj] using hc
    rw [this]; exact (norm_le_pi_norm x _).trans hx
  have him : |(r2cLin k x j).im| ≤ R := by
    have : (r2cLin k x j).im = x ⟨2 * j.1 + 1, by omega⟩ := by
      have hc := congrFun ((r2cLin k).left_inv x) ⟨2 * j.1 + 1, by omega⟩
      have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hj : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simpa [r2cLin, hm, hj] using hc
    rw [this]; exact (norm_le_pi_norm x _).trans hx
  linarith [Complex.norm_le_abs_re_add_abs_im (r2cLin k x j)]

private structure SubCh (k : ℕ) (W : Set Tor8) where
  Φ : (Fin (2 * k) → ℝ) → (Fin 8 → ℝ)
  U : Set Tor8
  U1 : Set Tor8
  inv : Tor8 → (Fin (2 * k) → ℝ)
  open_U : IsOpen U
  open_U1 : IsOpen U1
  U1_sub_U : U1 ⊆ U
  smooth_Φ : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) (9 / 4), ContDiffAt ℝ (⊤ : ℕ∞) Φ x
  smooth_inv : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2,
    ∀ (G : (Fin (2 * k) → ℝ) → (Fin 8 → ℝ)) (y : Fin (2 * k) → ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) G y → mkT (G y) = mkT (Φ x) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => inv (mkT (G z))) y
  mem_W : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2, mkT (Φ x) ∈ W
  mem_U : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2, mkT (Φ x) ∈ U
  zero_mem_U1 : mkT (Φ 0) ∈ U1
  left_inv : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2, inv (mkT (Φ x)) = x
  right_inv : ∀ q ∈ W ∩ U, inv q ∈ ball (0 : Fin (2 * k) → ℝ) 2 ∧ mkT (Φ (inv q)) = q
  inv_U1 : ∀ q ∈ W ∩ U1, inv q ∈ ball (0 : Fin (2 * k) → ℝ) 1
  hol_Φ : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2,
    ∃ L : (Fin k → ℂ) →ₗ[ℂ] (Fin 4 → ℂ), Function.Injective L ∧
      ∀ v : Fin (2 * k) → ℝ, pLin (fderiv ℝ Φ x v) = L (r2cLin k v)

private lemma ex_subCh {k : ℕ} (hk : k ≤ 4) {W : Set Tor8} {q₀ : Tor8} (hq₀ : q₀ ∈ W)
    {φ : OpenPartialHomeomorph Tor8 (Fin 4 → ℂ)} (hqφ : q₀ ∈ φ.source)
    (had : IsAdaptedHolomorphicChart 4 KM.J k W φ) :
    ∃ c : SubCh k W, mkT (c.Φ 0) = q₀ := by
  obtain ⟨⟨hφs, hφsymm, hφJ⟩, hcut⟩ := had
  let z₀ : Fin 4 → ℂ := φ q₀
  have hz0_hi : ∀ i : Fin 4, k ≤ i.1 → z₀ i = 0 := (hcut q₀ hqφ).mp hq₀
  let tc := t8Ch (t8Rep q₀)
  have hopen_tgt : IsOpen (φ.target ∩ φ.symm ⁻¹' tc.source) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target tc.open_source
  have hz0_mem : z₀ ∈ φ.target ∩ φ.symm ⁻¹' tc.source := ⟨φ.map_source hqφ, by
      change φ.symm (φ q₀) ∈ tc.source
      rw [φ.left_inv hqφ]; exact mem_chart_source (EucSpace 4) q₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_tgt z₀ hz0_mem
  let r : ℝ := ε / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let slice : (Fin k → ℂ) → (Fin 4 → ℂ) := fun w i =>
    if h : i.1 < k then z₀ i + (r : ℂ) * w ⟨i.1, h⟩ else 0
  have hslice_mem : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) (5 / 2),
      slice (r2cLin k x) ∈ φ.target ∩ φ.symm ⁻¹' tc.source := fun x hx => by
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hxn : ‖x‖ ≤ 5 / 2 := (by simpa using hx : ‖x‖ < 5 / 2).le
    have hwn : ‖r2cLin k x‖ ≤ 5 := by linarith [realToCpxLin_norm_le (by norm_num) hxn]
    refine (pi_norm_lt_iff hε).mpr fun i => ?_
    by_cases hi : i.1 < k
    · simp only [Pi.sub_apply, slice, dif_pos hi, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      have : ‖r2cLin k x ⟨i.1, hi⟩‖ ≤ 5 := (norm_le_pi_norm _ _).trans hwn
      calc r * ‖r2cLin k x ⟨i.1, hi⟩‖ ≤ (ε / 6) * 5 :=
            mul_le_mul_of_nonneg_left this hr.le
        _ < ε := by linarith
    · simp [slice, hi, hz0_hi i (by omega), hε]
  let Φ : (Fin (2 * k) → ℝ) → (Fin 8 → ℝ) := fun x =>
    t8Rep q₀ + euc8 (tc (φ.symm (slice (r2cLin k x))))
  let projCpx : (Fin 4 → ℂ) → (Fin (2 * k) → ℝ) := fun z =>
    (r2cLin k).symm (fun j => (z ⟨j.1, by omega⟩ - z₀ ⟨j.1, by omega⟩) / (r : ℂ))
  have hproj_cont : Continuous projCpx := (r2cLin k).symm.continuous.comp (continuous_pi fun j =>
      ((continuous_apply _).sub continuous_const).div_const _)
  have hproj_smooth : ContDiff ℝ (⊤ : ℕ∞) projCpx :=
    (r2cLin k).symm.contDiff.comp (contDiff_pi.mpr fun j =>
      ((contDiff_apply ℝ ℂ _).sub contDiff_const).mul contDiff_const |> fun h => by
        simpa [div_eq_mul_inv] using h)
  let inv : Tor8 → (Fin (2 * k) → ℝ) := fun q => projCpx (φ q)
  let U : Set Tor8 := φ.source ∩ φ ⁻¹' (projCpx ⁻¹' ball 0 2)
  let U1 : Set Tor8 := φ.source ∩ φ ⁻¹' (projCpx ⁻¹' ball 0 1)
  have hopen_U : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source
    (isOpen_ball.preimage hproj_cont)
  have hopen_U1 : IsOpen U1 := φ.continuousOn.isOpen_inter_preimage φ.open_source
    (isOpen_ball.preimage hproj_cont)
  have hmk_Φ : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) (5 / 2),
      mkT (Φ x) = φ.symm (slice (r2cLin k x)) := fun x hx =>
    tc.left_inv (hslice_mem x hx).2
  have hproj_slice : ∀ x : Fin (2 * k) → ℝ, projCpx (slice (r2cLin k x)) = x := fun x => by
    dsimp only [projCpx, slice]
    have : (fun j : Fin k => ((if h : j.1 < k then z₀ ⟨j.1, by omega⟩ +
        (r : ℂ) * r2cLin k x ⟨j.1, h⟩ else 0) - z₀ ⟨j.1, by omega⟩) / (r : ℂ)) =
        r2cLin k x := by
      ext j; simp [j.2, mul_div_cancel_left₀ _ hr_ne]
    rw [this]; exact (r2cLin k).left_inv x
  have hslice_smooth : ContDiff ℝ (⊤ : ℕ∞) slice := contDiff_pi.mpr fun i => by
    by_cases hi : i.1 < k
    · simp only [slice, dif_pos hi]
      exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℂ (⟨i.1, hi⟩ : Fin k)))
    · simp only [slice, dif_neg hi]; exact contDiff_const
  have hΦ_smooth : ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) (9 / 4),
      ContDiffAt ℝ (⊤ : ℕ∞) Φ x := fun x hx => by
    have hx5 : x ∈ ball (0 : Fin (2 * k) → ℝ) (5 / 2) := ball_subset_ball (by norm_num) hx
    obtain ⟨hzt, hzs⟩ := hslice_mem x hx5
    have h1 : ContMDiffAt (cpxModel 4) (eucModel 4) (⊤ : ℕ∞) φ.symm
        (slice (r2cLin k x)) := hφsymm.contMDiffAt (φ.open_target.mem_nhds hzt)
    have h2 : ContMDiffAt (eucModel 4) (eucModel 4) (⊤ : ℕ∞) tc (φ.symm (slice (r2cLin k x))) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q₀) hzs
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (tc ∘ φ.symm) (slice (r2cLin k x)) :=
      (h2.comp _ h1).contDiffAt
    have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (slice ∘ r2cLin k) x :=
      hslice_smooth.contDiffAt.comp x (r2cLin k).contDiff.contDiffAt
    have h5 : ContDiffAt ℝ (⊤ : ℕ∞) ((tc ∘ φ.symm) ∘ (slice ∘ r2cLin k)) x :=
      ContDiffAt.comp (g := tc ∘ φ.symm) x h3 h4
    exact contDiffAt_const.add (euc8.contDiff.contDiffAt.comp x h5)
  have hmk_smooth : ContMDiff (modelWithCornersSelf ℝ (Fin 8 → ℝ)) (eucModel 4) (⊤ : ℕ∞)
      (@mkT 8) := fun p => by
    rw [contMDiffAt_iff]
    refine ⟨(cont_mkT 8).continuousAt, ?_⟩
    let c := chartAt (EucSpace 4) (mkT p)
    let y₀ := c (mkT p)
    have hk : isIntVec (p - (t8Rep (mkT p) + euc8 y₀)) :=
      mkT_eq.mp (c.left_inv (mem_chart_source _ (mkT p))).symm
    have hδ : 0 < (1 / 3 - ‖y₀‖) / 2 := by
      have : ‖y₀‖ < 1 / 3 := by
        have hm : y₀ ∈ ball (0 : EucSpace 4) (1 / 3) := mem_chart_target (EucSpace 4) (mkT p)
        simpa [one_div] using hm
      linarith
    have hev : (fun w : Fin 8 → ℝ => c (mkT w)) =ᶠ[nhds p]
        fun w => y₀ + euc8.symm (w - p) := by
      have hca : ContinuousAt (fun w : Fin 8 → ℝ => euc8.symm (w - p)) p :=
        euc8.symm.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
      filter_upwards [hca.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : EucSpace 4) hδ)] with w hw
      have hwb : y₀ + euc8.symm (w - p) ∈ ball (0 : EucSpace 4) (1 / 3) := by
        have h1 : ‖euc8.symm (w - p)‖ < (1 / 3 - ‖y₀‖) / 2 := by simpa using hw
        have h2 : ‖y₀‖ < 1 / 3 := by
          have hm : y₀ ∈ ball (0 : EucSpace 4) (1 / 3) := mem_chart_target (EucSpace 4) (mkT p)
          simpa [one_div] using hm
        rw [mem_ball, dist_zero_right]; linarith [norm_add_le y₀ (euc8.symm (w - p))]
      have heq : mkT w = mkT (t8Rep (mkT p) + euc8 (y₀ + euc8.symm (w - p))) :=
        mkT_eq.mpr (by convert hk using 1; ext i; simp [map_add]; ring)
      change t8Ch _ (mkT w) = _
      rw [heq, torus8Chart_apply_add _ hwb]
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 8 → ℝ => y₀ + euc8.symm (w - p)) :=
      contDiff_const.add (euc8.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    exact ((haff.contDiffAt (x := p)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hΦ0 : mkT (Φ 0) = q₀ := by
    rw [hmk_Φ 0 (mem_ball_self (by norm_num))]
    have hs0 : slice (r2cLin k 0) = z₀ := by
      ext i; by_cases hi : i.1 < k
      · simp [slice, hi]
      · simp [slice, hi, hz0_hi i (by omega)]
    rw [hs0]; exact φ.left_inv hqφ
  refine ⟨{
    Φ := Φ, U := U, U1 := U1, inv := inv, open_U := hopen_U, open_U1 := hopen_U1,
    U1_sub_U := fun q hq => ⟨hq.1, ball_subset_ball (by norm_num) hq.2⟩,
    smooth_Φ := hΦ_smooth,
    smooth_inv := fun x hx G y hGy hGeq => by
      have hx5 : x ∈ ball (0 : Fin (2 * k) → ℝ) (5 / 2) := ball_subset_ball (by norm_num) hx
      have hsrc : mkT (G y) ∈ φ.source := by
        rw [hGeq, hmk_Φ x hx5]; exact φ.map_target (hslice_mem x hx5).1
      have h1 : ContMDiffAt (eucModel 4) (cpxModel 4) (⊤ : ℕ∞) φ (mkT (G y)) :=
        hφs.contMDiffAt (φ.open_source.mem_nhds hsrc)
      have h2 : ContMDiffAt (modelWithCornersSelf ℝ (Fin (2 * k) → ℝ)) (eucModel 4) (⊤ : ℕ∞)
          (fun z => mkT (G z)) y :=
        (hmk_smooth (G y)).comp y hGy.contMDiffAt
      exact hproj_smooth.contDiffAt.comp y (h1.comp y h2).contDiffAt,
    mem_W := fun x hx => by
      have hx5 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) hx
      rw [hmk_Φ x hx5]
      refine (hcut _ (φ.map_target (hslice_mem x hx5).1)).mpr fun i hi => ?_
      rw [φ.right_inv (hslice_mem x hx5).1]
      simp [slice, show ¬ i.1 < k by omega],
    mem_U := fun x hx => by
      have hx5 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) hx
      rw [hmk_Φ x hx5]
      refine ⟨φ.map_target (hslice_mem x hx5).1, ?_⟩
      have hmem1 : projCpx (φ (φ.symm (slice (r2cLin k x)))) ∈ ball (0 : Fin (2 * k) →
        ℝ) 2 := by
        rwa [φ.right_inv (hslice_mem x hx5).1, hproj_slice]
      exact hmem1,
    zero_mem_U1 := by
      rw [hΦ0]; refine ⟨hqφ, ?_⟩
      have : projCpx z₀ = 0 := by
        dsimp only [projCpx]; simp only [sub_self, zero_div]; exact (r2cLin k).symm.map_zero
      show projCpx z₀ ∈ ball (0 : Fin (2 * k) → ℝ) 1
      rw [this]; exact mem_ball_self one_pos,
    left_inv := fun x hx => by
      have hx5 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) hx
      dsimp only [inv]
      rw [hmk_Φ x hx5, φ.right_inv (hslice_mem x hx5).1, hproj_slice],
    right_inv := fun q ⟨hqW, hqφs, hqb⟩ => by
      refine ⟨hqb, ?_⟩
      have hb5 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) hqb
      rw [hmk_Φ _ hb5]
      have hseq : slice (r2cLin k (inv q)) = φ q := by
        ext i; dsimp only [slice, inv, projCpx]
        rw [(r2cLin k).apply_symm_apply]
        by_cases hi : i.1 < k
        · simp [hi, mul_div_cancel₀ _ hr_ne]
        · simp [hi, ((hcut q hqφs).mp hqW i (by omega)).symm]
      rw [hseq, φ.left_inv hqφs],
    inv_U1 := fun _ ⟨_, _, hqb⟩ => hqb,
    hol_Φ := fun x hx => by
      have hx9 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 9 / 4) hx
      have hx5 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) hx
      let z := slice (r2cLin k x)
      obtain ⟨hzt, hzs⟩ := hslice_mem x hx5
      let q := φ.symm z
      have hqs : q ∈ φ.source := φ.map_target hzt
      have hmdφ : MDifferentiableAt (eucModel 4) (cpxModel 4) φ q :=
        (hφs.contMDiffAt (φ.open_source.mem_nhds hqs)).mdifferentiableAt (by simp)
      have hmdψ : MDifferentiableAt (cpxModel 4) (eucModel 4) φ.symm z :=
        (hφsymm.contMDiffAt (φ.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
      have hmdtc : MDifferentiableAt (eucModel 4) (eucModel 4) tc q :=
        (contMDiffAt_of_mem_maximalAtlas (n :=
          (⊤ : ℕ∞)) (IsManifold.chart_mem_maximalAtlas q₀) hzs)
          |>.mdifferentiableAt (by simp)
      have hcomp_id : (mfderiv (eucModel 4) (cpxModel 4) φ q).comp
          (mfderiv (cpxModel 4) (eucModel 4) φ.symm z) =
          ContinuousLinearMap.id ℝ (Fin 4 → ℂ) := by
        have hev : φ ∘ φ.symm =ᶠ[nhds z] id := by
          filter_upwards [φ.open_target.mem_nhds hzt] with w hw; exact φ.right_inv hw
        have hidm : mfderiv (cpxModel 4) (cpxModel 4) (φ ∘ φ.symm) z =
            ContinuousLinearMap.id ℝ (TangentSpace (cpxModel 4) z) :=
          ((hasMFDerivAt_id (I := cpxModel 4) z).congr_of_eventuallyEq hev).mfderiv
        exact (mfderiv_comp z hmdφ hmdψ).symm.trans hidm
      have hcomp_id2 : (mfderiv (cpxModel 4) (eucModel 4) φ.symm z).comp
          (mfderiv (eucModel 4) (cpxModel 4) φ q) =
          ContinuousLinearMap.id ℝ (TangentSpace (eucModel 4) q) := by
        have hev : φ.symm ∘ φ =ᶠ[nhds q] id := by
          filter_upwards [φ.open_source.mem_nhds hqs] with p hp; exact φ.left_inv hp
        have hidm : mfderiv (eucModel 4) (eucModel 4) (φ.symm ∘ φ) q =
            ContinuousLinearMap.id ℝ (TangentSpace (eucModel 4) q) :=
          ((hasMFDerivAt_id (I := eucModel 4) q).congr_of_eventuallyEq hev).mfderiv
        have hz_eq : φ q = z := φ.right_inv hzt
        have hmdψ' : MDifferentiableAt (cpxModel 4) (eucModel 4) φ.symm (φ q) := hz_eq ▸ hmdψ
        have htr := (mfderiv_comp q hmdψ' hmdφ).symm.trans hidm
        rw [hz_eq] at htr; exact htr
      have hψ_inj : Function.Injective (mfderiv (cpxModel 4) (eucModel 4) φ.symm z) :=
        fun w₁ w₂ he => by
          have c1 : mfderiv (eucModel 4) (cpxModel 4) φ q
              (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w₁) = w₁ :=
            DFunLike.congr_fun hcomp_id w₁
          have c2 : mfderiv (eucModel 4) (cpxModel 4) φ q
              (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w₂) = w₂ :=
            DFunLike.congr_fun hcomp_id w₂
          rw [← c1, ← c2, he]
      have hψ_J : ∀ w : Fin 4 → ℂ, mfderiv (cpxModel 4) (eucModel 4) φ.symm z (Complex.I • w) =
            cJ (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w) := fun w => by
        have h1 : mfderiv (cpxModel 4) (eucModel 4) φ.symm z
            (mfderiv (eucModel 4) (cpxModel 4) φ q
              (cJ (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w))) =
            cJ (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w) :=
          DFunLike.congr_fun hcomp_id2 (cJ (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w))
        rw [← h1]; congr 1
        have hJ := hφJ q hqs (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w)
        change mfderiv (eucModel 4) (cpxModel 4) φ q (cJ _) = _ at hJ
        rw [hJ]
        have h2 : mfderiv (eucModel 4) (cpxModel 4) φ q
            (mfderiv (cpxModel 4) (eucModel 4) φ.symm z w) = w := DFunLike.congr_fun hcomp_id w
        rw [h2]
      let dSlice : (Fin k → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
        ({ toFun := fun w i => if h : i.1 < k then (r : ℂ) * w ⟨i.1, h⟩ else 0
           map_add' := fun _ _ => by ext i; by_cases h : i.1 < k <;> simp [h, mul_add]
           map_smul' := fun c w => by
             ext i; by_cases h : i.1 < k <;> simp [h, Complex.real_smul, mul_left_comm] } :
          (Fin k → ℂ) →ₗ[ℝ] (Fin 4 → ℂ)).toContinuousLinearMap
      have hfd_slice : HasFDerivAt slice dSlice (r2cLin k x) :=
        hasFDerivAt_pi.mpr fun (i : Fin 4) => by
        change HasFDerivAt (fun w : Fin k → ℂ => slice w i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).comp dSlice)
          (r2cLin k x)
        by_cases hi : i.1 < k
        · have hfn : (fun w : Fin k → ℂ => slice w i) = fun w => z₀ i + (r : ℂ) * w ⟨i.1, hi⟩ :=
            funext fun _ => dif_pos hi
          rw [hfn]
          have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) ⟨i.1, hi⟩)
            |>.hasFDerivAt (x := r2cLin k x)
          let mulR : ℂ →L[ℝ] ℂ :=
            ({ toFun := fun u => (r : ℂ) * u
               map_add' := fun _ _ => mul_add _ _ _
               map_smul' := fun c u => by simp [Complex.real_smul, mul_left_comm] } :
              ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
          exact ((hasFDerivAt_const (z₀ i) _).add (mulR.hasFDerivAt.comp _ hp)).congr_fderiv
            (by ext w; simp [dSlice, hi, mulR])
        · have hfn : (fun w : Fin k → ℂ => slice w i) = fun _ => (0 : ℂ) :=
            funext fun _ => dif_neg hi
          rw [hfn]; exact (hasFDerivAt_const (0 : ℂ) (r2cLin k x)).congr_fderiv
            (by ext w; simp [dSlice, hi])
      have hfd_tcψ : HasFDerivAt (tc ∘ φ.symm)
          (mfderiv (cpxModel 4) (eucModel 4) φ.symm z) z := by
        have hmc : MDifferentiableAt (cpxModel 4) (eucModel 4) (tc ∘ φ.symm) z :=
          MDifferentiableAt.comp z hmdtc hmdψ
        have hmf : mfderiv (cpxModel 4) (eucModel 4) (tc ∘ φ.symm) z =
            mfderiv (cpxModel 4) (eucModel 4) φ.symm z := by
          have htc_id : mfderiv (eucModel 4) (eucModel 4) tc (φ.symm z) =
              ContinuousLinearMap.id ℝ (EucSpace 4) := mfd_t8Ch (t8Rep q₀) hzs
          have hcomp := mfderiv_comp z hmdtc hmdψ
          exact hcomp.trans (by ext w; exact DFunLike.congr_fun htc_id _)
        have hcd : DifferentiableAt ℝ (tc ∘ φ.symm) z :=
          (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q₀) hzs).comp z
            (hφsymm.contMDiffAt (φ.open_target.mem_nhds hzt)))).contDiffAt.differentiableAt (by
              simp)
        have hfeq : fderiv ℝ (tc ∘ φ.symm) z = mfderiv (cpxModel 4) (eucModel 4) (tc ∘ φ.symm) z :=
          by
          rw [show mfderiv (cpxModel 4) (eucModel 4) (tc ∘ φ.symm) z =
            fderivWithin ℝ (tc ∘ φ.symm) (Set.range (cpxModel 4)) z from if_pos hmc,
            show Set.range (cpxModel 4) = Set.univ from range_id, fderivWithin_univ]
        rw [← hmf, ← hfeq]; exact hcd.hasFDerivAt
      have hfd_Φ : fderiv ℝ Φ x = euc8.toContinuousLinearMap.comp
          ((mfderiv (cpxModel 4) (eucModel 4) φ.symm z).comp
            (dSlice.comp (r2cLin k).toContinuousLinearMap)) := by
        exact ((euc8.hasFDerivAt.comp x (hfd_tcψ.comp x
          (hfd_slice.comp x (r2cLin k).hasFDerivAt))).const_add (t8Rep q₀)).fderiv
      let L : (Fin k → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
        let dψ : (Fin 4 → ℂ) →L[ℝ] EucSpace 4 := mfderiv (cpxModel 4) (eucModel 4) φ.symm z
        { toFun := fun w => pEuc (dψ (dSlice w))
          map_add' := fun u v => by rw [dSlice.map_add, dψ.map_add, pEuc.map_add]
          map_smul' := fun c w => by
            have hdI : dSlice (Complex.I • w) = Complex.I • dSlice w := by
              ext i; by_cases hi : i.1 < k <;> simp [dSlice, hi, mul_left_comm]
            have hc1 : c • w = c.re • w + c.im • (Complex.I • w) := by
              ext j; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
              conv_lhs => rw [← Complex.re_add_im c]
              ring
            have hdψJ : ∀ u, pEuc (dψ (Complex.I • u)) = Complex.I • pEuc (dψ u) :=
              fun u => by
                have hj : dψ (Complex.I • u) = cJ (dψ u) := hψ_J u
                rw [hj]; exact phiEuc_cJ (dψ u)
            rw [hc1, dSlice.map_add, dSlice.map_smul, dSlice.map_smul, hdI,
              dψ.map_add, dψ.map_smul, dψ.map_smul,
              pEuc.map_add, pEuc.map_smul, pEuc.map_smul, hdψJ]
            ext j; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul,
              RingHom.id_apply]
            conv_rhs => rw [← Complex.re_add_im c]
            ring }
      have hLinj : Function.Injective L := fun w₁ w₂ he => by
        have hds := hψ_inj (pEuc.injective he)
        ext j
        have hj := congrFun hds ⟨j.1, by omega⟩
        simp only [dSlice] at hj; exact mul_left_cancel₀ hr_ne (by simpa [mul_comm] using hj)
      refine ⟨L, hLinj, fun v => ?_⟩
      rw [hfd_Φ]; rfl }, hΦ0⟩

private lemma subCh_tr {k : ℕ} {W : Set Tor8} (c₁ c₂ : SubCh k W)
    {x : Fin (2 * k) → ℝ} (hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
    (hU : mkT (c₁.Φ x) ∈ c₂.U) :
    let τ : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun z => c₂.inv (mkT (c₁.Φ z))
    τ x ∈ ball (0 : Fin (2 * k) → ℝ) 2 ∧
    ContDiffAt ℝ (⊤ : ℕ∞) τ x ∧
    fderiv ℝ c₁.Φ x = (fderiv ℝ c₂.Φ (τ x)).comp (fderiv ℝ τ x) ∧
    0 < LinearMap.det (fderiv ℝ τ x).toLinearMap := by
  intro τ
  have hmem : mkT (c₁.Φ x) ∈ W ∩ c₂.U := ⟨c₁.mem_W x hx, hU⟩
  obtain ⟨hτx, hτeq⟩ := c₂.right_inv _ hmem
  have hΦ1 : ContDiffAt ℝ (⊤ : ℕ∞) c₁.Φ x := c₁.smooth_Φ x (ball_subset_ball (by norm_num) hx)
  have hΦ2 : ContDiffAt ℝ (⊤ : ℕ∞) c₂.Φ (τ x) :=
    c₂.smooth_Φ (τ x) (ball_subset_ball (by norm_num) hτx)
  have hτs : ContDiffAt ℝ (⊤ : ℕ∞) τ x := c₂.smooth_inv (τ x) hτx c₁.Φ x hΦ1 hτeq.symm
  have hmk_cont : ContinuousAt (fun z => mkT (c₁.Φ z)) x :=
    (cont_mkT 8).continuousAt.comp hΦ1.continuousAt
  have hev_int : ∀ᶠ z in nhds x, isIntVec (c₂.Φ (τ z) - c₁.Φ z) ∧
      ContinuousAt (fun w => c₂.Φ (τ w) - c₁.Φ w) z := by
    have h1 : ∀ᶠ z in nhds x, z ∈ ball (0 : Fin (2 * k) → ℝ) 2 := isOpen_ball.mem_nhds hx
    have h2 : ∀ᶠ z in nhds x, mkT (c₁.Φ z) ∈ c₂.U :=
      hmk_cont.preimage_mem_nhds (c₂.open_U.mem_nhds hU)
    have h3 : ∀ᶠ z in nhds x, ContDiffAt ℝ (2 : ℕ∞) (fun w => c₂.Φ (τ w) - c₁.Φ w) z :=
      (((hΦ2.comp x hτs).sub hΦ1).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ (2 : ℕ∞) _
        x).eventually (by simp)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨mkT_eq.mp (c₂.right_inv _ ⟨c₁.mem_W z hz1, hz2⟩).2, hz3.continuousAt⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_int
  have : PreconnectedSpace (ball x δ) :=
    Subtype.preconnectedSpace (convex_ball x δ).isPreconnected
  have hconst := isIntVec_const_of_continuous (g := fun z : ball x δ => c₂.Φ (τ z.1) - c₁.Φ z.1)
    (continuous_iff_continuousAt.mpr fun z =>
      (hball (mem_ball.mp z.2)).2.comp continuous_subtype_val.continuousAt)
    (fun z => (hball (mem_ball.mp z.2)).1) ⟨x, mem_ball_self hδ⟩
  have hev_eq : c₁.Φ =ᶠ[nhds x] fun z => c₂.Φ (τ z) - (c₂.Φ (τ x) - c₁.Φ x) := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
    ext i; have hci : c₂.Φ (τ z) i - c₁.Φ z i = c₂.Φ (τ x) i - c₁.Φ x i :=
      congrFun (hconst ⟨z, hz⟩) i
    simp only [Pi.sub_apply] at hci ⊢; linarith
  have hchain : fderiv ℝ c₁.Φ x = (fderiv ℝ c₂.Φ (τ x)).comp (fderiv ℝ τ x) := by
    have hd0 : HasFDerivAt (fun z => c₂.Φ (τ z) - (c₂.Φ (τ x) - c₁.Φ x))
        ((fderiv ℝ c₂.Φ (τ x)).comp (fderiv ℝ τ x) - 0) x :=
      ((hΦ2.differentiableAt (by simp)).hasFDerivAt.comp x
        (hτs.differentiableAt (by simp)).hasFDerivAt).sub
        (hasFDerivAt_const (c₂.Φ (τ x) - c₁.Φ x) x)
    have hd := hd0.congr_of_eventuallyEq hev_eq
    simpa using hd.fderiv
  have hτ_inv : (fderiv ℝ (fun z => c₁.inv (mkT (c₂.Φ z))) (τ x)).comp (fderiv ℝ τ x) =
      ContinuousLinearMap.id ℝ (Fin (2 * k) → ℝ) := by
    have hτ's : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => c₁.inv (mkT (c₂.Φ z))) (τ x) :=
      c₁.smooth_inv x hx c₂.Φ (τ x) hΦ2 hτeq
    have hev_id : (fun z => c₁.inv (mkT (c₂.Φ (τ z)))) =ᶠ[nhds x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx,
        hmk_cont.preimage_mem_nhds (c₂.open_U.mem_nhds hU)] with z hz1 hz2
      rw [(c₂.right_inv _ ⟨c₁.mem_W z hz1, hz2⟩).2, c₁.left_inv z hz1]; rfl
    have hd := ((hτ's.differentiableAt (by simp)).hasFDerivAt.comp x
      (hτs.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_id.symm
    exact hd.unique (hasFDerivAt_id x)
  obtain ⟨L₁, _, hL₁⟩ := c₁.hol_Φ x hx
  obtain ⟨L₂, hL₂inj, hL₂⟩ := c₂.hol_Φ (τ x) hτx
  let fR : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := (r2cLin k).toLinearMap.comp
      ((fderiv ℝ τ x).toLinearMap.comp (r2cLin k).symm.toLinearMap)
  have hfR_I : ∀ w : Fin k → ℂ, fR (Complex.I • w) = Complex.I • fR w := fun w => by
    apply hL₂inj
    have hcomm : ∀ u : Fin k → ℂ, L₂ (fR u) = L₁ u := fun u => by
      dsimp only [fR, LinearMap.comp_apply]
      have h1 := hL₁ ((r2cLin k).symm u)
      have h2 := hL₂ (fderiv ℝ τ x ((r2cLin k).symm u))
      rw [ContinuousLinearEquiv.apply_symm_apply, hchain, ContinuousLinearMap.comp_apply] at h1
      exact h2.symm.trans h1
    rw [hcomm, L₁.map_smul, L₂.map_smul, hcomm]
  let fC : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fR, map_add' := fR.map_add
      map_smul' := fun c w => by
        have hc1 : c • w = c.re • w + c.im • (Complex.I • w) := by
          ext j; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
          conv_lhs => rw [← Complex.re_add_im c]
          ring
        rw [hc1, fR.map_add, fR.map_smul, fR.map_smul, hfR_I]
        ext j; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul,
          RingHom.id_apply]
        conv_rhs => rw [← Complex.re_add_im c]
        ring }
  have hdet_eq : LinearMap.det (fderiv ℝ τ x).toLinearMap = Complex.normSq (LinearMap.det fC) := by
    rw [← cpx_rdet fC]
    exact (LinearMap.det_conj (fderiv ℝ τ x).toLinearMap (r2cLin k).toLinearEquiv).symm
  have hdet_ne : LinearMap.det (fderiv ℝ τ x).toLinearMap ≠ 0 := fun h0 => by
    have := congrArg (fun A : (Fin (2 * k) → ℝ) →L[ℝ] (Fin (2 * k) → ℝ) =>
      LinearMap.det A.toLinearMap) hτ_inv
    simp [LinearMap.det_comp, h0] at this
  exact ⟨hτx, hτs, hchain,
    hdet_eq ▸ lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (hdet_eq ▸ hdet_ne))⟩

private def pDeriv {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single a 1)

private def jacMat {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => pDeriv a (fun z => F z b) x

private lemma jacMat_eq_det_fderiv {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    (jacMat F x).det = LinearMap.det (fderiv ℝ F x).toLinearMap := by
  rw [← Matrix.det_transpose, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  congr 1; ext b a
  have hpa : pDeriv a (fun z => F z b) x = fderiv ℝ F x (Pi.single a 1) b := by
    have hp := ((ContinuousLinearMap.proj (R := ℝ) b).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hp (Pi.single a 1)
  simp [jacMat, hpa]

private lemma piola_id {n : ℕ} (b₀ : Fin (n + 1))
    (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) :
    let vec (a : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : ℝ :=
      (-1 : ℝ) ^ b₀.1 * ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
        (Equiv.Perm.sign π : ℝ) * (φ z * ∏ c : Fin n, jacMat F z (π c.succ) (b₀.succAbove c))
    (∀ a, DifferentiableAt ℝ (vec a) x) ∧
    (∑ a : Fin (n + 1), pDeriv a (vec a) x) =
      ((jacMat F x).updateCol b₀ (fun a => pDeriv a φ x)).det := by
  intro vec
  have hJ_smooth : ∀ (a b : Fin (n + 1)), ContDiffAt ℝ (⊤ : ℕ∞) (fun z => jacMat F z a b) x :=
    fun a b => by
      have hFb : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F z b) x := (contDiffAt_pi.mp hF) b
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).contDiff.contDiffAt.comp x
        (hFb.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hJ_diff : ∀ a b, DifferentiableAt ℝ (fun z => jacMat F z a b) x :=
    fun a b => (hJ_smooth a b).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hprod_diff : ∀ π : Equiv.Perm (Fin (n + 1)),
      HasFDerivAt (fun z => ∏ c : Fin n, jacMat F z (π c.succ) (b₀.succAbove c))
        (∑ c : Fin n, (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) •
          fderiv ℝ (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x) x :=
    fun π => by
      have hp : ∀ S : Finset (Fin n), HasFDerivAt
          (fun y => ∏ c ∈ S, jacMat F y (π c.succ) (b₀.succAbove c))
          (∑ c ∈ S, (∏ c' ∈ S.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) •
            fderiv ℝ (fun y => jacMat F y (π c.succ) (b₀.succAbove c)) x) x := fun S =>
        Finset.induction_on S (by simpa using hasFDerivAt_const (1 : ℝ) x) fun c₀ S hc₀ ih => by
          simp_rw [Finset.prod_insert hc₀]
          refine (((hJ_diff _ _).hasFDerivAt.mul ih).congr_fderiv ?_)
          ext v
          simp only [Finset.sum_insert hc₀, Finset.erase_insert hc₀, _root_.add_apply,
            _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [add_comm]
          refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun c hc => ?_)
          have hne : c₀ ≠ c := fun h => hc₀ (h ▸ hc)
          rw [Finset.erase_insert_of_ne hne,
            Finset.prod_insert (fun h => hc₀ (Finset.erase_subset c S h))]
          ring
      exact hp Finset.univ
  have hterm_deriv : ∀ π : Equiv.Perm (Fin (n + 1)),
      HasFDerivAt (fun z => (Equiv.Perm.sign π : ℝ) *
          (φ z * ∏ c : Fin n, jacMat F z (π c.succ) (b₀.succAbove c)))
        ((Equiv.Perm.sign π : ℝ) •
          ((∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) • fderiv ℝ φ x +
           φ x • ∑ c : Fin n,
            (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) •
              fderiv ℝ (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) x := fun π => by
    have hm := hφ_diff.hasFDerivAt.mul (hprod_diff π)
    refine (hm.const_mul (Equiv.Perm.sign π : ℝ)).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]; ring
  have hvec_fd : ∀ a : Fin (n + 1), HasFDerivAt (vec a)
      ((-1 : ℝ) ^ b₀.1 • ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
        (Equiv.Perm.sign π : ℝ) •
          ((∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) • fderiv ℝ φ x +
           φ x • ∑ c : Fin n,
            (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) •
              fderiv ℝ (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) x := fun a => by
    simpa [vec] using (HasFDerivAt.sum fun π (_ : π ∈ Finset.univ.filter
      (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a)) => hterm_deriv π).const_mul ((-1 : ℝ) ^ b₀.1)
  refine ⟨fun a => (hvec_fd a).differentiableAt, ?_⟩
  have hpa : ∀ a : Fin (n + 1), pDeriv a (vec a) x =
      (-1 : ℝ) ^ b₀.1 * ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
        (Equiv.Perm.sign π : ℝ) *
          (pDeriv a φ x * (∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) +
           φ x * ∑ c : Fin n,
            (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
              pDeriv a (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x) := fun a => by
    change fderiv ℝ (vec a) x (Pi.single a 1) = _; rw [(hvec_fd a).fderiv]
    simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      _root_.add_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun π _ => ?_
    congr 1; exact congrArg₂ (· + ·) (mul_comm _ _) rfl
  simp_rw [hpa, ← Finset.mul_sum]
  have hcollapse : ∀ g : Equiv.Perm (Fin (n + 1)) → ℝ, (∑ a : Fin (n + 1),
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a), g π) =
      ∑ π : Equiv.Perm (Fin (n + 1)), g π := fun g =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g
  have hrepl : (∑ a : Fin (n + 1),
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
        (Equiv.Perm.sign π : ℝ) *
          (pDeriv a φ x * (∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) +
           φ x * ∑ c : Fin n,
            (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
              pDeriv a (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) =
      (∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℝ) *
        (pDeriv (π 0) φ x * ∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c))) +
      φ x * ∑ c : Fin n, ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℝ) *
        ((∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
          pDeriv (π 0) (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x) := by
    have h1 : ∀ a : Fin (n + 1),
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
          (Equiv.Perm.sign π : ℝ) *
            (pDeriv a φ x * (∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) +
             φ x * ∑ c : Fin n,
              (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
                pDeriv a (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
          (Equiv.Perm.sign π : ℝ) *
            (pDeriv (π 0) φ x * (∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)) +
             φ x * ∑ c : Fin n,
              (∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
                pDeriv (π 0) (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x) :=
      fun a => Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    simp_rw [h1]; rw [hcollapse]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrepl]
  have hpiola : ∀ c : Fin n, (∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℝ) *
        ((∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
          pDeriv (π 0) (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) = 0 := fun c => by
    have hschwarz : ∀ u v b : Fin (n + 1),
        pDeriv u (fun z => jacMat F z v b) x = pDeriv v (fun z => jacMat F z u b) x :=
      fun u v b => by
        have hFb : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F z b) x := (contDiffAt_pi.mp hF) b
        have hsym := (hFb.isSymmSndFDerivAt (n :=
          (⊤ : ℕ∞)) (by
            rw [minSmoothness_of_isRCLikeNormedField]
            exact WithTop.coe_le_coe.mpr le_top)).eq (Pi.single u 1) (Pi.single v 1)
        have hev : ∀ w₁ w₂ : Fin (n + 1), pDeriv w₁ (fun z => jacMat F z w₂ b) x =
              fderiv ℝ (fderiv ℝ (fun z => F z b)) x (Pi.single w₁ 1) (Pi.single w₂ 1) :=
          fun w₁ w₂ => by
            have hd := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single w₂ 1)).hasFDerivAt.comp x
              ((hFb.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt
                (by simp)).hasFDerivAt).fderiv
            exact DFunLike.congr_fun hd (Pi.single w₁ 1)
        rw [hev, hev, hsym]
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 c.succ
    have hanti : ∀ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign (π * sw) : ℝ) *
          ((∏ c' ∈ Finset.univ.erase c, jacMat F x ((π * sw) c'.succ) (b₀.succAbove c')) *
            pDeriv ((π * sw) 0) (fun z => jacMat F z ((π * sw) c.succ) (b₀.succAbove c)) x) =
        -((Equiv.Perm.sign π : ℝ) *
          ((∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
            pDeriv (π 0) (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) := fun π => by
      have hsign : (Equiv.Perm.sign (π * sw) : ℝ) = -(Equiv.Perm.sign π : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero c).symm]; simp
      have hpeq : (∏ c' ∈ Finset.univ.erase c, jacMat F x ((π * sw) c'.succ) (b₀.succAbove c')) =
          ∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c') :=
        Finset.prod_congr rfl fun c' hc' => by
          have hne : c'.succ ≠ c.succ := Fin.succ_injective _ |>.ne (Finset.mem_erase.mp hc').1
          simp [sw, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c') hne]
      have h0 : (π * sw) 0 = π c.succ := by simp [sw]
      have hc1 : (π * sw) c.succ = π 0 := by simp [sw]
      rw [hsign, hpeq, h0, hc1, hschwarz]; ring
    have h2 : 2 * (∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℝ) *
        ((∏ c' ∈ Finset.univ.erase c, jacMat F x (π c'.succ) (b₀.succAbove c')) *
          pDeriv (π 0) (fun z => jacMat F z (π c.succ) (b₀.succAbove c)) x)) = 0 := by
      rw [two_mul]
      conv_lhs => arg 1; rw [← Equiv.sum_comp (Equiv.mulRight sw)]
      simp only [Equiv.coe_mulRight, hanti, Finset.sum_neg_distrib, neg_add_cancel]
    linarith
  simp_rw [hpiola, Finset.sum_const_zero, mul_zero, add_zero]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (jacMat F x).updateCol b₀ (fun a => pDeriv a φ x)
  rw [show ((jacMat F x).updateCol b₀ fun a => pDeriv a φ x) = M from rfl, M.det_succ_column b₀]
  simp_rw [hcollapse (fun π => (Equiv.Perm.sign π : ℝ) *
      (pDeriv (π 0) φ x * ∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c))) |>.symm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hMa : M a b₀ = pDeriv a φ x := by simp [M]
  rw [hMa, Matrix.det_apply]
  let liftσ (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange a).trans (
      { toFun := Fin.cases 0 (fun c => (σ c).succ)
        invFun := Fin.cases 0 (fun c => (σ.symm c).succ)
        left_inv := fun i => by refine Fin.cases rfl (fun c => by simp) i
        right_inv := fun i => by refine Fin.cases rfl (fun c => by simp) i }) |>
    fun _ => (Equiv.Perm.decomposeFin.symm (a, σ))
  have hbij : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
      (-1 : ℝ) ^ b₀.1 * ((Equiv.Perm.sign π : ℝ) *
        (pDeriv a φ x * ∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)))) =
      (-1 : ℝ) ^ (a.1 + b₀.1) * pDeriv a φ x * ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
          ∏ c : Fin n, M (a.succAbove (σ c)) (b₀.succAbove c) := by
    rw [Finset.mul_sum]
    symm
    have hcyc_ex : ∀ m (hm : m < n + 1), ∃ γ : Equiv.Perm (Fin (n + 1)),
        γ 0 = ⟨m, hm⟩ ∧ (∀ c : Fin n, γ c.succ = (⟨m, hm⟩ : Fin (n + 1)).succAbove c) ∧
        (Equiv.Perm.sign γ : ℝ) = (-1 : ℝ) ^ m := by
      intro m; induction m with
      | zero =>
        intro hm; refine ⟨1, rfl, fun c => rfl, by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨γ₀, h0, hsuc, hsgn⟩ := ih (by omega)
        let u : Fin (n + 1) := ⟨m, by omega⟩
        let v : Fin (n + 1) := ⟨m + 1, hm⟩
        have huv : u ≠ v := fun h => by have hv : m = m + 1 := congrArg Fin.val h; omega
        refine ⟨Equiv.swap u v * γ₀, ?_, fun c => ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, h0, u, v]
        · simp only [Equiv.Perm.mul_apply, hsuc]
          by_cases h1 : c.1 < m
          · have hlt1 : c.castSucc < u := h1
            have hlt2 : c.castSucc < v := by change c.1 < m + 1; omega
            rw [Fin.succAbove_of_castSucc_lt u c hlt1, Fin.succAbove_of_castSucc_lt v c hlt2]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h => by have := congrArg Fin.val h; change c.1 = m at this; omega)
              (fun h => by have := congrArg Fin.val h; change c.1 = m + 1 at this; omega)
          · by_cases h2 : c.1 = m
            · have hle1 : u ≤ c.castSucc := by change m ≤ c.1; omega
              have hlt2 : c.castSucc < v := by change c.1 < m + 1; omega
              rw [Fin.succAbove_of_le_castSucc u c hle1, Fin.succAbove_of_castSucc_lt v c hlt2,
                show c.succ = v from Fin.ext (by change c.1 + 1 = m + 1; omega),
                Equiv.swap_apply_right]
              exact Fin.ext (by change m = c.1; omega)
            · have hle1 : u ≤ c.castSucc := by change m ≤ c.1; omega
              have hle2 : v ≤ c.castSucc := by change m + 1 ≤ c.1; omega
              rw [Fin.succAbove_of_le_castSucc u c hle1, Fin.succAbove_of_le_castSucc v c hle2]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; change c.1 + 1 = m at this; omega)
                (fun h => by have := congrArg Fin.val h; change c.1 + 1 = m + 1 at this; omega)
        · rw [map_mul, Equiv.Perm.sign_swap huv, Units.val_mul, Int.cast_mul, hsgn, pow_succ]
          simp [mul_comm]
    obtain ⟨γ, hγ0, hγs, hγsgn⟩ := hcyc_ex a.1 a.2
    let emb (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
      γ * Equiv.Perm.decomposeFin.symm (0, σ)
    have hemb0 : ∀ σ, emb σ 0 = a := fun σ => by
      simp [emb, Equiv.Perm.mul_apply, hγ0]
    have hembs : ∀ σ (c : Fin n), emb σ c.succ = a.succAbove (σ c) := fun σ c => by
      simp [emb, Equiv.Perm.mul_apply, hγs]
    refine Finset.sum_bij (fun σ _ => emb σ)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb0 σ⟩)
      (fun σ₁ _ σ₂ _ h => by
        have := congrArg Equiv.Perm.decomposeFin (mul_left_cancel h); simpa using this)
      (fun π hπ => by
        obtain ⟨⟨a', σ⟩, hπeq⟩ := Equiv.Perm.decomposeFin.symm.surjective (γ⁻¹ * π)
        have ha' : a' = 0 := by
          have := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ 0) hπeq
          simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply,
            (Finset.mem_filter.mp hπ).2] at this
          rw [this, show a = γ 0 from hγ0.symm]; exact γ.symm_apply_apply 0
        subst ha'
        exact ⟨σ, Finset.mem_univ _, by dsimp only [emb]; rw [hπeq, mul_inv_cancel_left]⟩)
      (fun σ _ => by
        have hs : (Equiv.Perm.sign (emb σ) : ℝ) = (-1 : ℝ) ^ a.1 * (Equiv.Perm.sign σ : ℝ) := by
          dsimp only [emb]
          rw [map_mul, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul,
            Units.val_mul, Int.cast_mul, hγsgn]
        have hMsub : ∀ c : Fin n, M (a.succAbove (σ c)) (b₀.succAbove c) =
            jacMat F x (emb σ c.succ) (b₀.succAbove c) := fun c => by
          rw [hembs]; simp only [M, Matrix.updateCol_apply, Fin.succAbove_ne b₀ c, ↓reduceIte]
        simp_rw [hMsub]
        rw [hs, pow_add, Units.smul_def, zsmul_eq_mul]; ring)
  have hpa_congr : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
      (-1 : ℝ) ^ b₀.1 * ((Equiv.Perm.sign π : ℝ) *
        (pDeriv (π 0) φ x * ∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c)))) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
        (-1 : ℝ) ^ b₀.1 * ((Equiv.Perm.sign π : ℝ) *
          (pDeriv a φ x * ∏ c : Fin n, jacMat F x (π c.succ) (b₀.succAbove c))) :=
    Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
  rw [hpa_congr, hbij]; rfl

private lemma int_pDeriv_zero {n : ℕ} (a : Fin (n + 1))
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_cont : Continuous (pDeriv a g))
    (hg_supp : ∀ x : Fin (n + 1) → ℝ, (7 / 4 : ℝ) ≤ ‖x‖ → g x = 0) :
    ∫ x : Fin (n + 1) → ℝ, pDeriv a g x = 0 := by
  have hpsupp : HasCompactSupport (pDeriv a g) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin (n + 1) →
      ℝ) 2)
      fun x hx => ?_
    by_contra hnb
    have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
    have hev : g =ᶠ[nhds x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
      apply hg_supp
      have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
      linarith [norm_sub_norm_le x z]
    exact hx (by
      unfold pDeriv
      rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]; simp)
  have hint : Integrable (pDeriv a g) := hg_cont.integrable_of_hasCompactSupport hpsupp
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a).symm
  have hmp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a).symm
  have hint_e : Integrable (fun p : ℝ × (Fin n → ℝ) => pDeriv a g (e p)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← hmp.integral_comp e.measurableEmbedding (pDeriv a g)]
  change (∫ z : ℝ × (Fin n → ℝ), pDeriv a g (e z) ∂(volume.prod volume)) = 0
  rw [MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => pDeriv a g (e p)) hint_e]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  let ins (t : ℝ) : Fin (n + 1) → ℝ := @Fin.insertNth n (fun _ => ℝ) a t y
  let sliceFn : ℝ → ℝ := fun t => g (ins t)
  have hins_def : ∀ s : ℝ, ins s = @Fin.insertNth n (fun _ => ℝ) a s y := fun _ => rfl
  have hins_at : ∀ s : ℝ, ins s a = s := fun s => by simp [hins_def]
  have hderiv : ∀ t : ℝ, HasDerivAt sliceFn (pDeriv a g (ins t)) t := fun t => by
    have hins : HasDerivAt ins (Pi.single a 1) t :=
      hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.mpr fun b => by
        change HasFDerivAt (fun s : ℝ => ins s b)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) b).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single a (1 : ℝ)))) t
        by_cases hb : b = a
        · subst hb
          have hfn : (fun s : ℝ => ins s b) = id := funext fun s => hins_at s
          rw [hfn]; exact (hasDerivAt_id t).hasFDerivAt.congr_fderiv (by ext; simp)
        · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
          have hfn : (fun s : ℝ => ins s (a.succAbove c)) = fun _ => y c :=
            funext fun s => by simp [hins_def, Fin.insertNth_apply_succAbove]
          rw [hfn]; exact (hasDerivAt_const t (y c)).hasFDerivAt.congr_fderiv (by ext; simp [hb]))
    exact (hg_diff (ins t)).hasFDerivAt.comp_hasDerivAt t hins
  have hsupp1 : ∀ t : ℝ, 2 ≤ |t| → pDeriv a g (ins t) = 0 := fun t ht => by
    have hle : (2 : ℝ) ≤ ‖ins t‖ :=
      ht.trans (by simpa only [Real.norm_eq_abs, hins_at t] using norm_le_pi_norm (ins t) a)
    have hev : g =ᶠ[nhds (ins t)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (ins t) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
      apply hg_supp
      have : ‖ins t - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
      linarith [norm_sub_norm_le (ins t) z]
    unfold pDeriv
    rw [((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).fderiv]; simp
  have hins_cont : Continuous ins := continuous_pi fun b => by
    by_cases hb : b = a
    · subst hb
      have hfn : (fun s : ℝ => ins s b) = id := funext fun s => hins_at s
      rw [hfn]; exact continuous_id
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
      have hfn : (fun s : ℝ => ins s (a.succAbove c)) = fun _ => y c :=
        funext fun s => by simp [hins_def, Fin.insertNth_apply_succAbove]
      rw [hfn]; exact continuous_const
  have he_eq : ∀ t : ℝ, pDeriv a g (e (t, y)) = pDeriv a g (ins t) := fun _ => rfl
  simp_rw [he_eq]
  have hIoc : (∫ t : ℝ, pDeriv a g (ins t)) =
      ∫ t in (-3 : ℝ)..3, pDeriv a g (ins t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc (-3 : ℝ) 3
    · simp [ht]
    · simp only [indicator_of_notMem ht]
      apply hsupp1; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rw [le_abs]; rcases ht with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [hIoc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((hg_cont.comp hins_cont).intervalIntegrable _ _)]
  have h2p : sliceFn 3 = 0 := hg_supp (ins 3) (by
    have : (3 : ℝ) ≤ ‖ins 3‖ := by
      have h0 := norm_le_pi_norm (ins 3) a
      rw [Real.norm_eq_abs, hins_at 3] at h0; linarith [le_abs_self (3 : ℝ)]
    linarith)
  have h2m : sliceFn (-3) = 0 := hg_supp (ins (-3)) (by
    have : (3 : ℝ) ≤ ‖ins (-3)‖ := by
      have h0 := norm_le_pi_norm (ins (-3)) a
      rw [Real.norm_eq_abs, hins_at (-3)] at h0; linarith [neg_le_abs (-3 : ℝ)]
    linarith)
  change _ = (0 : ℝ); rw [h2p, h2m, sub_self]

private lemma det_uc_ch {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (b₀ : Fin d)
    (r : ℝ) (dr dg : Fin d → ℝ) (gval : ℝ) :
    (J.updateCol b₀ (fun a => gval * dr a + r * ∑ b : Fin d, dg b * J a b)).det =
      gval * (J.updateCol b₀ dr).det + r * dg b₀ * J.det := by
  have h1 : (J.updateCol b₀ (fun a => gval * dr a + r * ∑ b : Fin d, dg b * J a b)).det =
      gval * (J.updateCol b₀ dr).det +
      r * ∑ b : Fin d, dg b * (J.updateCol b₀ (fun a => J a b)).det := by
    have hsplit : (fun a => gval * dr a + r * ∑ b, dg b * J a b) =
        gval • dr + r • (fun a => ∑ b, dg b * J a b) := by ext a; simp [smul_eq_mul]
    rw [hsplit, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.det_updateCol_smul (u := fun a => ∑ b, dg b * J a b)]
    congr 1; congr 1
    have hfn : (fun a : Fin d => ∑ b : Fin d, dg b * J a b) =
        ∑ b : Fin d, dg b • fun a => J a b := by ext a; simp
    rw [hfn]
    have hds : ∀ S : Finset (Fin d), (J.updateCol b₀ (∑ b ∈ S, dg b • fun a => J a b)).det =
        ∑ b ∈ S, dg b * (J.updateCol b₀ fun a => J a b).det := fun S =>
      Finset.induction_on S (by
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_column_eq_zero b₀ fun a => by simp) fun b S hb ih => by
        rw [Finset.sum_insert hb, Finset.sum_insert hb, Matrix.det_updateCol_add,
          Matrix.det_updateCol_smul, ih]
    exact hds Finset.univ
  rw [h1, Finset.sum_eq_single b₀
    (fun b _ hb => by
      rw [Matrix.det_zero_of_column_eq hb.symm (fun a => by simp [hb]), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hself : J.updateCol b₀ (fun a => J a b₀) = J := by
    ext a b; by_cases h : b = b₀ <;> simp [h]
  rw [hself]; ring

private lemma det_uc_mul {d : ℕ} (T J : Matrix (Fin d) (Fin d) ℝ) (b₀ : Fin d) (v : Fin d → ℝ) :
    (T * J).updateCol b₀ (T.mulVec v) = T * J.updateCol b₀ v := by
  ext a b; by_cases h : b = b₀ <;> simp [h, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma ex_bump1d (y₀ δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : ∃ (b₁ w₁ G₁ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) b₁ ∧ ContDiff ℝ (⊤ : ℕ∞) w₁ ∧ ContDiff ℝ (⊤ : ℕ∞) G₁ ∧
      (∀ s, 0 ≤ b₁ s) ∧
      (∀ s, |s - y₀| ≥ δ → b₁ s = 0) ∧
      (∫ s in Ioo (y₀ - δ) (y₀ + δ), b₁ s) = 1 ∧
      (∀ s (z : ℤ), w₁ (s + (z : ℝ)) = w₁ s) ∧
      (∀ s (z : ℤ), G₁ (s + (z : ℝ)) = G₁ s) ∧
      (∀ s, w₁ s ≠ 0 → ∃ z : ℤ, |s - (z : ℝ) - y₀| < δ) ∧
      (∀ (z : ℤ) s, |s - (z : ℝ) - y₀| < δ → w₁ s = b₁ (s - (z : ℝ))) ∧
      (∀ s, HasDerivAt G₁ (1 - w₁ s) s) := by
  let bmp : ContDiffBump y₀ :=
    { rIn := δ / 2, rOut := δ, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let I : ℝ := ∫ s : ℝ, bmp s
  have hI_pos : 0 < I := by
    have hint : Integrable bmp :=
      bmp.continuous.integrable_of_hasCompactSupport bmp.hasCompactSupport
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg (fun s => bmp.nonneg) hint).mpr (by
      rw [bmp.support_eq]; exact isOpen_ball.measure_pos _ ⟨y₀, mem_ball_self hδ0⟩)
  let b₁ : ℝ → ℝ := fun s => bmp s / I
  have hb₁_smooth : ContDiff ℝ (⊤ : ℕ∞) b₁ := bmp.contDiff.div_const I
  have hb₁_zero : ∀ s, δ ≤ |s - y₀| → b₁ s = 0 := fun s hs => by
    have : bmp s = 0 := bmp.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
    simp [b₁, this]
  have hb₁_int : (∫ s in Ioo (y₀ - δ) (y₀ + δ), b₁ s) = 1 := by
    have heq : (∫ s in Ioo (y₀ - δ) (y₀ + δ), b₁ s) = ∫ s : ℝ, b₁ s := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo (y₀ - δ) (y₀ + δ)
      · simp [hs]
      · rw [indicator_of_notMem hs]; symm; apply hb₁_zero
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
        rw [le_abs]; rcases hs with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    rw [heq]; dsimp only [b₁]; rw [MeasureTheory.integral_div, div_self hI_pos.ne']
  let sh : ℝ := y₀ - 1 / 2
  let w₁ : ℝ → ℝ := fun s => b₁ (sh + Int.fract (s - sh))
  have hw₁_per : ∀ s (z : ℤ), w₁ (s + (z : ℝ)) = w₁ s := fun s z => by
    dsimp only [w₁]
    rw [show s + (z : ℝ) - sh = (s - sh) + (z : ℝ) by ring, Int.fract_add_intCast]
  have hw₁_eq_near : ∀ (z : ℤ) s, |s - (z : ℝ) - sh - 1 / 2| < 3 / 8 →
      w₁ s = b₁ (s - (z : ℝ)) := fun z s hs => by
    rw [abs_lt] at hs
    have h01 : 0 ≤ s - (z : ℝ) - sh ∧ s - (z : ℝ) - sh < 1 := ⟨by linarith, by linarith⟩
    have hfr : Int.fract (s - sh) = s - (z : ℝ) - sh := by
      rw [show s - sh = (s - (z : ℝ) - sh) + (z : ℝ) by ring, Int.fract_add_intCast,
        Int.fract_eq_iff.mpr ⟨h01.1, h01.2, ⟨0, by simp⟩⟩]
    dsimp only [w₁]; rw [hfr]; congr 1; ring
  have hw₁_smooth : ContDiff ℝ (⊤ : ℕ∞) w₁ := contDiff_iff_contDiffAt.mpr fun s₀ => by
    let z₀ : ℤ := Int.floor (s₀ - sh)
    have hfr0 : s₀ - (z₀ : ℝ) - sh = Int.fract (s₀ - sh) := by simp only [z₀, Int.fract]; ring
    by_cases hmid : |Int.fract (s₀ - sh) - 1 / 2| < 3 / 8
    · have hev : w₁ =ᶠ[nhds s₀] fun s => b₁ (s - (z₀ : ℝ)) := by
        have hca : ContinuousAt (fun s : ℝ => s - (z₀ : ℝ) - sh - 1 / 2) s₀ :=
          ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).sub continuousAt_const
        filter_upwards [hca.preimage_mem_nhds
          (Metric.ball_mem_nhds _ (sub_pos.mpr hmid))] with s hs
        apply hw₁_eq_near z₀ s
        have hd : |(s - (z₀ : ℝ) - sh - 1 / 2) - (Int.fract (s₀ - sh) - 1 / 2)| <
            3 / 8 - |Int.fract (s₀ - sh) - 1 / 2| := by
          have hs' : |s - (Int.fract (s₀ - sh) + sh +
            (z₀ : ℝ))| < 3 / 8 - |Int.fract (s₀ - sh) - 1 / 2| :=
              by simpa [Real.dist_eq, hfr0] using hs
          convert hs' using 2; ring
        linarith [abs_sub_abs_le_abs_sub (s - (z₀ : ℝ) - sh - 1 / 2)
          (Int.fract (s₀ - sh) - 1 / 2)]
      exact (hb₁_smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
    · -- Near the seam Int.fract ≈ 0 or 1, w₁ is identically 0 (since δ < 1/4 < 5/16)!
      have hev0 : w₁ =ᶠ[nhds s₀] 0 := by
        filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 16)] with s hs
        have hds : |s - s₀| < 1 / 16 := by simpa [Real.dist_eq] using hs
        dsimp only [w₁]; apply hb₁_zero
        have hsub : sh + Int.fract (s - sh) - y₀ = Int.fract (s - sh) - 1 / 2 := by
          dsimp [sh]; ring
        rw [hsub]
        have hge : 3 / 8 ≤ |Int.fract (s₀ - sh) - 1 / 2| := not_lt.mp hmid
        obtain ⟨k, hk⟩ : ∃ k : ℤ, Int.fract (s - sh) - Int.fract (s₀ - sh) = s - s₀ + (k : ℝ) :=
          ⟨Int.floor (s₀ - sh) - Int.floor (s - sh), by simp only [Int.fract, Int.cast_sub]; ring⟩
        have hf1 := Int.fract_nonneg (s - sh); have hf2 := Int.fract_lt_one (s - sh)
        have hg1 := Int.fract_nonneg (s₀ - sh); have hg2 := Int.fract_lt_one (s₀ - sh)
        rw [abs_lt] at hds
        have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
          have hkl : (-2 : ℝ) < (k : ℝ) := by linarith
          have hku : (k : ℝ) < 2 := by linarith
          have l1 : (-2 : ℤ) < k := by exact_mod_cast hkl
          have l2 : k < 2 := by exact_mod_cast hku
          omega
        rcases le_abs.mp hge with hp | hm <;> rcases hk_cases with rfl | rfl | rfl <;>
          (
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hk
            rw [le_abs]; first | (left; linarith) | (right; linarith))
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hw₁_int1 : (∫ s in (0 : ℝ)..1, w₁ s) = 1 := by
    have hper : Function.Periodic w₁ 1 := fun s => by simpa using hw₁_per s 1
    have hsh := hper.intervalIntegral_add_eq 0 sh
    simp only [zero_add] at hsh; rw [hsh]
    have hcongr : ∫ s in sh..(sh + 1), w₁ s = ∫ s in sh..(sh + 1), b₁ s :=
      intervalIntegral.integral_congr_ae (by
        have hne : ({sh + 1} : Set ℝ)ᶜ ∈ MeasureTheory.ae volume := compl_mem_ae_iff.mpr (by simp)
        filter_upwards [hne] with s hs hmem
        rw [Set.uIoc_of_le (by linarith : sh ≤ sh + 1)] at hmem
        have hlt : s < sh + 1 := lt_of_le_of_ne hmem.2 hs
        have hfr : Int.fract (s - sh) = s - sh :=
          Int.fract_eq_iff.mpr ⟨by linarith [hmem.1], by linarith, ⟨0, by simp⟩⟩
        simp [w₁, hfr])
    rw [hcongr, intervalIntegral.integral_of_le (by linarith : sh ≤ sh + 1)]
    have hsub : Ioo (y₀ - δ) (y₀ + δ) ⊆ Set.Ioc sh (sh + 1) := fun s hs =>
      ⟨by dsimp [sh]; linarith [hs.1], by dsimp [sh]; linarith [hs.2]⟩
    have h1eq : (∫ s in Set.Ioc sh (sh + 1), b₁ s) =
        ∫ s in Ioo (y₀ - δ) (y₀ + δ), b₁ s := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo (y₀ - δ) (y₀ + δ)
      · rw [indicator_of_mem hs, indicator_of_mem (hsub hs)]
      · rw [indicator_of_notMem hs]
        by_cases hs2 : s ∈ Set.Ioc sh (sh + 1)
        · rw [indicator_of_mem hs2]; apply hb₁_zero
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
          rw [le_abs]; rcases hs with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        · rw [indicator_of_notMem hs2]
    exact h1eq.trans hb₁_int
  let G₁ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, (1 - w₁ t)
  have h1w : ContDiff ℝ (⊤ : ℕ∞) (fun t => 1 - w₁ t) := contDiff_const.sub hw₁_smooth
  have hG₁_deriv : ∀ s, HasDerivAt G₁ (1 - w₁ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (h1w.continuous.intervalIntegrable 0 s)
      (h1w.continuous.stronglyMeasurableAtFilter _ _) h1w.continuous.continuousAt
  have hG₁_smooth : ContDiff ℝ (⊤ : ℕ∞) G₁ := by
      have hall : ∀ m : ℕ, ContDiff ℝ m G₁ := fun m => by
        induction m with
        | zero => exact contDiff_zero.mpr (show Differentiable ℝ G₁ from fun s =>
            (hG₁_deriv s).differentiableAt).continuous
        | succ m _ =>
          have hcs : ContDiff ℝ ((m : ℕ∞) + 1) G₁ := contDiff_succ_iff_deriv.mpr
            ⟨fun s => (hG₁_deriv s).differentiableAt, fun h => by simp at h,
             (show deriv G₁ = fun s => 1 - w₁ s from funext fun s => (hG₁_deriv s).deriv).symm ▸
               h1w.of_le (WithTop.coe_le_coe.mpr le_top)⟩
          exact_mod_cast hcs
      exact contDiff_infty.mpr hall
  have hG₁_per1 : ∀ s, G₁ (s + 1) = G₁ s := fun s => by
    have hper : Function.Periodic (fun t => 1 - w₁ t) 1 := fun t => by
      dsimp; rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, hw₁_per]
    have h01 : (∫ t in (0 : ℝ)..1, (1 - w₁ t)) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hw₁_smooth.continuous.intervalIntegrable 0 1), hw₁_int1]; simp
    dsimp only [G₁]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h1w.continuous.intervalIntegrable 0 1) (h1w.continuous.intervalIntegrable 1 (s + 1)),
      h01, zero_add]
    have hcomp := intervalIntegral.integral_comp_add_right (fun t => 1 - w₁ t) (1 : ℝ) (a :=
      0) (b := s)
    simp only [zero_add] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ => hper t
  have hG₁_per : ∀ s (z : ℤ), G₁ (s + (z : ℝ)) = G₁ s := fun s z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hG₁_per1]; exact_mod_cast ih
    | pred n ih =>
      have : G₁ (s - ↑n - 1) = G₁ (s - ↑n - 1 + 1) := (hG₁_per1 _).symm
      push_cast; rw [show s + (-(n : ℝ) - 1) = s - ↑n - 1 by ring, this]
      simpa [sub_eq_add_neg] using ih
  refine ⟨b₁, w₁, G₁, hb₁_smooth, hw₁_smooth, hG₁_smooth,
    fun s => div_nonneg bmp.nonneg hI_pos.le,
    fun s hs => hb₁_zero s hs, hb₁_int, hw₁_per, hG₁_per,
    fun s hne => ⟨Int.floor (s - sh), by
      by_contra hge
      exact hne (hb₁_zero _ (by
        have : sh + Int.fract (s - sh) - y₀ = s - (Int.floor (s - sh) : ℝ) - y₀ := by
          simp only [Int.fract, sh]; ring
        rw [this]; exact not_lt.mp hge))⟩,
    fun z s hs => hw₁_eq_near z s (by
      have : s - (z : ℝ) - sh - 1 / 2 = s - (z : ℝ) - y₀ := by dsimp [sh]; ring
      rw [this]; linarith),
    hG₁_deriv⟩

private lemma intW_stokes {k N : ℕ} (hk1 : 1 ≤ k)
    (W : Set Tor8) (ch : Fin N → SubCh k W) (ρ : Fin N → Tor8 → ℝ)
    (hρ_smooth : ∀ (i j : Fin N) (x : Fin (2 * k) → ℝ), x ∈ ball (0 : Fin (2 * k) → ℝ) 2 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ρ i (mkT ((ch j).Φ z))) x)
    (hρ_sum_one : ∀ q ∈ W, ∑ i : Fin N, ρ i q = 1)
    (hρ_zero_not_U : ∀ i q, q ∉ (ch i).U → ρ i q = 0)
    (hρ_supp_K : ∀ i q, q ∈ W → ρ i q ≠ 0 →
      q ∈ (fun z => mkT ((ch i).Φ z)) '' closedBall (0 : Fin (2 * k) → ℝ) (3 / 2))
    (hρ_self_zero : ∀ i {x : Fin (2 * k) → ℝ},
      x ∈ ball (0 : Fin (2 * k) → ℝ) 2 → (3 / 2 : ℝ) ≤ ‖x‖ →
      ρ i (mkT ((ch i).Φ x)) = 0)
    (pullCh : Fin N → ((Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))) →
      (Fin (2 * k) → ℝ) → ℝ)
    (hpull_def : ∀ i η x, pullCh i η x =
      let _ := Classical.propDecidable (x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
      if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
        ρ i (mkT ((ch i).Φ x)) * η ((ch i).Φ x) (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1))
      else 0)
    (hpull_zero : ∀ i η x, (3 / 2 : ℝ) ≤ ‖x‖ → pullCh i η x = 0)
    (hpull_cont_const : ∀ i (η₀ : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))),
      Continuous (pullCh i (fun _ => η₀)) ∧
      Integrable (pullCh i (fun _ => η₀)))
    (t : Fin (2 * k) → Fin 8) (b₀ : Fin (2 * k)) (g : (Fin (2 * k) → ℝ) → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgper : ∀ (y : Fin (2 * k) → ℝ) (z : Fin (2 * k) → ℤ), g (y + fun b => (z b : ℝ)) = g y) :
    (∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ,
      pullCh i (fun p => pDeriv b₀ g (fun b => p (t b)) • cAlt t) x) = 0 := by
  let projT (t : Fin (2 * k) → Fin 8) (p : Fin 8 → ℝ) : Fin (2 * k) → ℝ := fun b => p (t b)
  let intW (η : (Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))) : ℝ :=
    ∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ, pullCh i η x
  let hρ_pull_smooth := hρ_smooth
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * k = n + 1 := ⟨2 * k - 1, by omega⟩
  have hcoord_jac : ∀ i x, x ∈ ball (0 : Fin (2 * k) → ℝ) 2 →
      cAlt t (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1)) =
        (jacMat (fun z => projT t ((ch i).Φ z)) x).det := fun i x hx => by
    have hΦd := ((ch i).smooth_Φ x (ball_subset_ball (by norm_num) hx)).differentiableAt (by simp)
    change (Matrix.of fun a b => fderiv ℝ (ch i).Φ x (Pi.single a 1) (t b)).det = _
    congr 1; ext a b
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (t b)).hasFDerivAt.comp x
      hΦd.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hp (Pi.single a 1)).symm
  let F (i : Fin N) (z : Fin (2 * k) → ℝ) : Fin (2 * k) → ℝ := projT t ((ch i).Φ z)
  let rFn (i j : Fin N) (z : Fin (2 * k) → ℝ) : ℝ := ρ i (mkT ((ch j).Φ z))
  let rem (i : Fin N) (x : Fin (2 * k) → ℝ) : ℝ :=
    let _ := Classical.propDecidable (x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
    if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
      g (F i x) * ((jacMat (F i) x).updateCol b₀ (fun a => pDeriv a (rFn i i) x)).det
    else 0
  have hF_smooth : ∀ i x, x ∈ ball (0 : Fin (2 * k) → ℝ) (9 / 4) →
      ContDiffAt ℝ (⊤ : ℕ∞) (F i) x := fun i x hx =>
    contDiffAt_pi.mpr fun b => (contDiffAt_pi.mp ((ch i).smooth_Φ x hx)) (t b)
  have hrem_zero : ∀ i x, (13 / 8 : ℝ) ≤ ‖x‖ → rem i x = 0 := fun i x hge => by
    dsimp only [rem]; split_ifs with hx
    · have hgrad0 : ∀ a, pDeriv a (rFn i i) x = 0 := fun a => by
        have hev : rFn i i =ᶠ[nhds x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx,
            Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with z hz1 hz2
          apply hρ_self_zero i hz1
          have : ‖x - z‖ < 1 / 8 := by simpa [dist_eq_norm, norm_sub_rev] using hz2
          linarith [norm_sub_norm_le x z]
        unfold pDeriv
        rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv]; simp
      simp_rw [hgrad0]
      rw [Matrix.det_eq_zero_of_column_eq_zero b₀ (fun a => by simp), mul_zero]
    · rfl
  have hrem_cont : ∀ i, Continuous (rem i) ∧ Integrable (rem i) := fun i => by
    have hc : Continuous (rem i) := continuous_iff_continuousAt.mpr fun x => by
      by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
      · have hev : rem i =ᶠ[nhds x] fun z =>
            g (F i z) * ((jacMat (F i) z).updateCol b₀ (fun a => pDeriv a (rFn i i) z)).det :=
          by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            dsimp only [rem]; rw [if_pos hz]
        have hFx := hF_smooth i x (ball_subset_ball (by norm_num) hx)
        have hrx := hρ_pull_smooth i i x hx
        have hJc : ∀ a b, ContinuousAt (fun z => jacMat (F i) z a b) x := fun a b =>
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.continuousAt.comp
            (((contDiffAt_pi.mp hFx) b).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
        have hrc : ∀ a, ContinuousAt (fun z => pDeriv a (rFn i i) z) x := fun a =>
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.continuousAt.comp
            (hrx.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
        have hdc : ContinuousAt (fun z =>
            ((jacMat (F i) z).updateCol b₀ (fun a => pDeriv a (rFn i i) z)).det) x := by
          simp only [Matrix.det_apply, Matrix.updateCol_apply, Units.smul_def, zsmul_eq_mul]
          exact tendsto_finsetSum _ fun π _ => continuousAt_const.mul
            (tendsto_finsetProd _ fun b _ => by
              by_cases hb : b = b₀
              · subst hb; simp only [↓reduceIte]; exact hrc (π b)
              · simp only [hb, ↓reduceIte]; exact hJc (π b) b)
        exact ((hgs.continuous.continuousAt.comp hFx.continuousAt).mul hdc).congr hev.symm
      · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
        have hev0 : rem i =ᶠ[nhds x] 0 := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
          apply hrem_zero
          have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
          have := norm_sub_norm_le x z; linarith
        exact continuousAt_const.congr hev0.symm
    exact ⟨hc, hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
        by_contra hnb
        have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
        exact hx (hrem_zero i x (by linarith)))⟩
  have hpull_g_int : ∀ i, Integrable
      (pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t)) := fun i => by
    have hc : Continuous (pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t)) :=
      continuous_iff_continuousAt.mpr fun x => by
        by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
        · have hev : pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t) =ᶠ[nhds x]
              fun z => pDeriv b₀ g (F i z) * pullCh i (fun _ => cAlt t) z := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            simp [hpull_def, hz, F]; ring
          have hpg : Continuous (pDeriv b₀ g) :=
            (ContinuousLinearMap.apply ℝ ℝ (Pi.single b₀ 1)).continuous.comp
              (hgs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
          have hFx := hF_smooth i x (ball_subset_ball (by norm_num) hx)
          exact ((hpg.continuousAt.comp hFx.continuousAt).mul
            (hpull_cont_const i (cAlt t)).1.continuousAt).congr hev.symm
        · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
          have hev0 : pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t) =ᶠ[nhds x]
              0 := by
            filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
            change pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t) z = (0 : ℝ);
              exact hpull_zero i (fun p => pDeriv b₀ g (projT t p) • cAlt t) z (by
              have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
              have := norm_sub_norm_le x z; linarith)
          exact continuousAt_const.congr hev0.symm
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
        by_contra hnb
        have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
        exact hx (hpull_zero i (fun p => pDeriv b₀ g (projT t p) • cAlt t) x (by linarith)))
  have hchart_ibp : ∀ i : Fin N, (∫ x, rem i x) +
        (∫ x, pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t) x) = 0 := fun i => by
    rw [← MeasureTheory.integral_add (hrem_cont i).2 (hpull_g_int i)]
    have hibp_gen : ∀ (d : ℕ) (hd : d = n + 1) (b₁ : Fin d)
        (Fi : (Fin d → ℝ) → (Fin d → ℝ)) (ri gi : (Fin d → ℝ) → ℝ) (sumFn : (Fin d → ℝ) → ℝ),
        (∀ x ∈ ball (0 : Fin d → ℝ) 2, ContDiffAt ℝ (⊤ : ℕ∞) Fi x) →
        (∀ x ∈ ball (0 : Fin d → ℝ) 2, ContDiffAt ℝ (⊤ : ℕ∞) ri x) →
        ContDiff ℝ (⊤ : ℕ∞) gi →
        (∀ x ∈ ball (0 : Fin d → ℝ) 2, (3 / 2 : ℝ) ≤ ‖x‖ → ri x = 0) →
        (∀ x, sumFn x = if x ∈ ball (0 : Fin d → ℝ) 2 then
            gi (Fi x) * ((jacMat Fi x).updateCol b₁ (fun a => pDeriv a ri x)).det +
            ri x * (pDeriv b₁ gi (Fi x) * (jacMat Fi x).det)
          else 0) →
        Integrable sumFn →
        (∫ x : Fin d → ℝ, sumFn x) = 0 := by
      rintro _ rfl b₁ Fi ri gi sumFn hFis hris hgis hriz hsum hsum_int
      let φ : (Fin (n + 1) → ℝ) → ℝ := fun z =>
        let _ := Classical.propDecidable (z ∈ ball (0 : Fin (n + 1) → ℝ) 2)
        if z ∈ ball (0 : Fin (n + 1) → ℝ) 2 then ri z * gi (Fi z) else 0
      let vec (a : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : ℝ :=
        let _ := Classical.propDecidable (z ∈ ball (0 : Fin (n + 1) → ℝ) 2)
        if z ∈ ball (0 : Fin (n + 1) → ℝ) 2 then
          (-1 : ℝ) ^ b₁.1 *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
              (Equiv.Perm.sign π : ℝ) *
                (φ z * ∏ c : Fin n, jacMat Fi z (π c.succ) (b₁.succAbove c))
        else 0
      have hvec_zero : ∀ a z, (3 / 2 : ℝ) ≤ ‖z‖ → vec a z = 0 := fun a z hge => by
        dsimp only [vec, φ]; split_ifs with hz
        · simp [hriz z hz hge]
        · rfl
      have hvec_smooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (vec a) := fun a =>
        contDiff_iff_contDiffAt.mpr fun x => by
          by_cases hx : x ∈ ball (0 : Fin (n + 1) → ℝ) 2
          · have hev : vec a =ᶠ[nhds x] fun z => (-1 : ℝ) ^ b₁.1 *
                  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
                    (Equiv.Perm.sign π : ℝ) * ((ri z * gi (Fi z)) *
                        ∏ c : Fin n, jacMat Fi z (π c.succ) (b₁.succAbove c)) := by
              filter_upwards [isOpen_ball.mem_nhds hx] with z hz; dsimp only [vec, φ];
                simp only [if_pos hz]
            have hJs : ∀ u v, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => jacMat Fi z u v) x := fun u v =>
              (ContinuousLinearMap.apply ℝ ℝ (Pi.single u (1 : ℝ) : Fin (n + 1) →
                ℝ)).contDiff.contDiffAt.comp x
                (((contDiffAt_pi.mp (hFis x hx)) v).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
            exact (contDiffAt_const.mul (ContDiffAt.sum fun π _ => contDiffAt_const.mul
              (((hris x hx).mul (hgis.contDiffAt.comp x (hFis x hx))).mul
                (by
                  have hpr : ∀ S : Finset (Fin n), ContDiffAt ℝ (⊤ : ℕ∞) (fun z =>
                        ∏ c ∈ S, jacMat Fi z (π c.succ) (b₁.succAbove c)) x :=
                    fun S => Finset.induction_on S contDiffAt_const fun c S hc ih => by
                      simp_rw [Finset.prod_insert hc]; exact (hJs _ _).mul ih
                  exact hpr Finset.univ)))).congr_of_eventuallyEq hev
          · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
            have hev0 : vec a =ᶠ[nhds x] 0 := by
              filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
              apply hvec_zero
              have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
              linarith [norm_sub_norm_le x z]
            exact contDiffAt_const.congr_of_eventuallyEq hev0
      have hpv_int : ∀ a, Integrable (pDeriv a (vec a)) := fun a => by
        have hc : Continuous (pDeriv a (vec a)) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.comp
            ((hvec_smooth a).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
        refine hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => ?_)
        by_contra hnb
        have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
        have hev0 : vec a =ᶠ[nhds x] 0 := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
          apply hvec_zero
          have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
          have := norm_sub_norm_le x z; linarith
        exact hx (by
          unfold pDeriv
          rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev0).fderiv]; simp)
      have hpt : ∀ x, sumFn x = ∑ a : Fin (n + 1), pDeriv a (vec a) x := fun x => by
        rw [hsum x]
        by_cases hx : x ∈ ball (0 : Fin (n + 1) → ℝ) 2
        · rw [if_pos hx]
          let φ0 (z : Fin (n + 1) → ℝ) : ℝ := ri z * gi (Fi z)
          have hφ0s : ContDiffAt ℝ (⊤ : ℕ∞) φ0 x :=
            (hris x hx).mul (hgis.contDiffAt.comp x (hFis x hx))
          obtain ⟨_, hpl⟩ := piola_id b₁ Fi φ0 x (hFis x hx) hφ0s
          have hveq : ∀ a, pDeriv a (vec a) x = pDeriv a (fun z => (-1 : ℝ) ^ b₁.1 *
                ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
                  (Equiv.Perm.sign π : ℝ) *
                    (φ0 z * ∏ c : Fin n, jacMat Fi z (π c.succ) (b₁.succAbove c))) x := fun a => by
            have hev : vec a =ᶠ[nhds x] (fun z => (-1 : ℝ) ^ b₁.1 *
                ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π 0 = a),
                  (Equiv.Perm.sign π : ℝ) *
                    (φ0 z * ∏ c : Fin n, jacMat Fi z (π c.succ) (b₁.succAbove c))) := by
              filter_upwards [isOpen_ball.mem_nhds hx] with z hz;
                simp only [vec, φ, φ0, if_pos hz]
            exact DFunLike.congr_fun hev.fderiv_eq (Pi.single a 1)
          simp_rw [hveq]; rw [hpl]
          have hdφ0 : ∀ a, pDeriv a φ0 x = gi (Fi x) * pDeriv a ri x +
              ri x * ∑ b : Fin (n + 1), pDeriv b gi (Fi x) * jacMat Fi x a b := fun a => by
            have hFid := (hFis x hx).differentiableAt (by simp)
            have hrid := (hris x hx).differentiableAt (by simp)
            have hgid := hgis.differentiable (by simp) (Fi x)
            have hgf := (hgid.hasFDerivAt.comp x hFid.hasFDerivAt)
            have hprod := (hrid.hasFDerivAt.mul hgf).fderiv
            have hprod : fderiv ℝ φ0 x = _ := (hrid.hasFDerivAt.mul hgf).fderiv
            change fderiv ℝ φ0 x (Pi.single a 1) = _; rw [hprod]
            simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
              smul_eq_mul]
            have hexp : fderiv ℝ Fi x (Pi.single a 1) =
                ∑ b : Fin (n + 1), jacMat Fi x a b • Pi.single b 1 := by
              ext b; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
                mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                jacMat, Matrix.of_apply, pDeriv]
              have hp := ((ContinuousLinearMap.proj (R := ℝ) b).hasFDerivAt.comp x
                hFid.hasFDerivAt).fderiv
              exact (DFunLike.congr_fun hp (Pi.single a 1)).symm
            rw [hexp, map_sum]; simp only [map_smul, smul_eq_mul]
            change ri x * ∑ b,
              jacMat Fi x a b * pDeriv b gi (Fi x) + gi (Fi x) * pDeriv a ri x = _
            rw [add_comm]; congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          simp_rw [hdφ0]
          rw [det_uc_ch]; ring
        · rw [if_neg hx]; symm; refine Finset.sum_eq_zero fun a _ => ?_
          have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
          have hev0 : vec a =ᶠ[nhds x] 0 := by
            filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
            apply hvec_zero
            have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
            linarith [norm_sub_norm_le x z]
          unfold pDeriv
          rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev0).fderiv]; simp
      simp_rw [hpt]
      rw [integral_finsetSum _ fun a _ => hpv_int a]; exact Finset.sum_eq_zero fun a _ =>
        int_pDeriv_zero a ((hvec_smooth a).differentiable (by simp))
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.comp
            ((hvec_smooth a).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous)
          fun x hx => hvec_zero a x (by linarith)
    exact hibp_gen (2 * k) hn b₀ (F i) (rFn i i) g _
      (fun x hx => hF_smooth i x (ball_subset_ball (by norm_num) hx))
      (hρ_pull_smooth i i) hgs (fun x hx hge => hρ_self_zero i hx hge)
      (fun x => by
        rw [hpull_def]; dsimp only [rem, F, rFn]
        split_ifs with hx
        · simp only [AlternatingMap.smul_apply, smul_eq_mul, hcoord_jac i x hx]
        · simp)
      ((hrem_cont i).2.add (hpull_g_int i))
  suffices hrem_sum : ∑ i : Fin N, ∫ x, rem i x = 0 by
    have htot : ∑ i : Fin N, ((∫ x, rem i x) +
        ∫ x, pullCh i (fun p => pDeriv b₀ g (projT t p) • cAlt t) x) = 0 :=
      Finset.sum_eq_zero fun i _ => hchart_ibp i
    rw [Finset.sum_add_distrib, hrem_sum, zero_add] at htot; exact htot
  let cross (i j : Fin N) (y : Fin (2 * k) → ℝ) : ℝ :=
    let _ := Classical.propDecidable (y ∈ ball (0 : Fin (2 * k) → ℝ) 2)
    if y ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
      rFn j j y * g (F j y) * ((jacMat (F j) y).updateCol b₀ (fun a => pDeriv a (rFn i j) y)).det
    else 0
  have hcross_int : ∀ i j, Integrable (cross i j) := fun i j => by
    have hzero : ∀ y, (3 / 2 : ℝ) ≤ ‖y‖ → cross i j y = 0 := fun y hge => by
      dsimp only [cross]; split_ifs with hy
      · simp [rFn, hρ_self_zero j hy hge]
      · rfl
    have hc : Continuous (cross i j) := continuous_iff_continuousAt.mpr fun y => by
      by_cases hy : y ∈ ball (0 : Fin (2 * k) → ℝ) 2
      · have hev : cross i j =ᶠ[nhds y] fun z => rFn j j z * g (F j z) *
              ((jacMat (F j) z).updateCol b₀ (fun a => pDeriv a (rFn i j) z)).det := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz; dsimp only [cross];
            rw [if_pos hz]
        have hFy := hF_smooth j y (ball_subset_ball (by norm_num) hy)
        have hJc : ∀ a b, ContinuousAt (fun z => jacMat (F j) z a b) y := fun a b =>
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.continuousAt.comp
            (((contDiffAt_pi.mp hFy) b).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
        have hrc : ∀ a, ContinuousAt (fun z => pDeriv a (rFn i j) z) y := fun a =>
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)).continuous.continuousAt.comp
            ((hρ_pull_smooth i j y hy).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
        have hdc : ContinuousAt (fun z =>
            ((jacMat (F j) z).updateCol b₀ (fun a => pDeriv a (rFn i j) z)).det) y := by
          simp only [Matrix.det_apply, Matrix.updateCol_apply, Units.smul_def, zsmul_eq_mul]
          exact tendsto_finsetSum _ fun π _ => continuousAt_const.mul
            (tendsto_finsetProd _ fun b _ => by
              by_cases hb : b = b₀
              · subst hb; simp only [↓reduceIte]; exact hrc (π b)
              · simp only [hb, ↓reduceIte]; exact hJc (π b) b)
        exact (((hρ_pull_smooth j j y hy).continuousAt.mul
          (hgs.continuous.continuousAt.comp hFy.continuousAt)).mul hdc).congr hev.symm
      · have hge : (2 : ℝ) ≤ ‖y‖ := by simpa using hy
        have hev0 : cross i j =ᶠ[nhds y] 0 := by
          filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
          apply hzero
          have : ‖y - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
          linarith [norm_sub_norm_le y z]
        exact continuousAt_const.congr hev0.symm
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy => by
        by_contra hnb
        have hgt : (2 : ℝ) < ‖y‖ := by simpa using hnb
        exact hy (hzero y (by linarith)))
  have hcov_ij : ∀ i j : Fin N,
      (∫ x, (if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then rFn j i x * rem i x else 0)) =
      ∫ y, cross i j y := fun i j => by
    let Vji : Set (Fin (2 * k) → ℝ) :=
      {y ∈ ball (0 : Fin (2 * k) → ℝ) 2 | mkT ((ch j).Φ y) ∈ (ch i).U}
    let Vij : Set (Fin (2 * k) → ℝ) :=
      {x ∈ ball (0 : Fin (2 * k) → ℝ) 2 | mkT ((ch i).Φ x) ∈ (ch j).U}
    let τ : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun y => (ch i).inv (mkT ((ch j).Φ y))
    have hVji_open : IsOpen Vji := isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
      have hΦy := (ch j).smooth_Φ y (ball_subset_ball (by norm_num) hy1)
      filter_upwards [isOpen_ball.mem_nhds hy1,
        ((cont_mkT 8).continuousAt.comp hΦy.continuousAt).preimage_mem_nhds
          ((ch i).open_U.mem_nhds hy2)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hτ_img : τ '' Vji = Vij := by
      ext x; constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        obtain ⟨h1, h2⟩ := (ch i).right_inv _ ⟨(ch j).mem_W y hy1, hy2⟩
        exact ⟨h1, by rw [h2]; exact (ch j).mem_U y hy1⟩
      · rintro ⟨hx1, hx2⟩
        let y := (ch j).inv (mkT ((ch i).Φ x))
        obtain ⟨hy1, hy2⟩ := (ch j).right_inv _ ⟨(ch i).mem_W x hx1, hx2⟩
        exact ⟨y, ⟨hy1, by rw [hy2]; exact (ch i).mem_U x hx1⟩, by
          dsimp only [τ]; rw [hy2, (ch i).left_inv x hx1]⟩
    have hτ_inj : InjOn τ Vji := fun y₁ ⟨h1a, h1b⟩ y₂ ⟨h2a, h2b⟩ he => by
      have e1 := ((ch i).right_inv _ ⟨(ch j).mem_W y₁ h1a, h1b⟩).2
      have e2 := ((ch i).right_inv _ ⟨(ch j).mem_W y₂ h2a, h2b⟩).2
      have hm : mkT ((ch j).Φ y₁) = mkT ((ch j).Φ y₂) :=
        e1.symm.trans ((congrArg (fun z => mkT ((ch i).Φ z)) he).trans e2)
      rw [← (ch j).left_inv y₁ h1a, hm, (ch j).left_inv y₂ h2a]
    have hlhs_Vij : (∫ x, (if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then rFn j i x * rem i x
          else 0)) = ∫ x in Vij, rFn j i x * rem i x := by
      have hVij_m : MeasurableSet Vij := (isOpen_iff_mem_nhds.mpr fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        have hΦx := (ch i).smooth_Φ x (ball_subset_ball (by norm_num) hx1)
        filter_upwards [isOpen_ball.mem_nhds hx1,
          ((cont_mkT 8).continuousAt.comp hΦx.continuousAt).preimage_mem_nhds
            ((ch j).open_U.mem_nhds hx2)] with z hz1 hz2
        exact ⟨hz1, hz2⟩).measurableSet
      rw [← integral_indicator hVij_m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
      · by_cases hxU : mkT ((ch i).Φ x) ∈ (ch j).U
        · have hmem : x ∈ Vij := ⟨hx, hxU⟩; simp [hx, hmem]
        · have hnm : x ∉ Vij := fun h => hxU h.2
          have h0 : rFn j i x = 0 := hρ_zero_not_U j _ hxU
          simp [hx, hnm, h0]
      · have hnm : x ∉ Vij := fun h => hx h.1; simp [hx, hnm]
    have hrhs_Vji : (∫ y, cross i j y) = ∫ y in Vji, cross i j y := by
      rw [← integral_indicator hVji_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ball (0 : Fin (2 * k) → ℝ) 2
      · by_cases hyU : mkT ((ch j).Φ y) ∈ (ch i).U
        · have hmem : y ∈ Vji := ⟨hy, hyU⟩; simp [hmem]
        · have hnm : y ∉ Vji := fun h => hyU h.2
          rw [indicator_of_notMem hnm]
          have hgrad0 : ∀ a, pDeriv a (rFn i j) y = 0 := fun a => by
            let K : Set Tor8 := (fun z => mkT ((ch i).Φ z)) '' closedBall 0 (3 / 2)
            have hKc : IsClosed K := ((isCompact_closedBall 0 (3 / 2)).image_of_continuousOn
              ((cont_mkT 8).continuousOn.comp
                (fun z hz => ((ch i).smooth_Φ z (by
                  rw [mem_ball, dist_zero_right]
                  have h1 : ‖z‖ ≤ 3 / 2 := (by
                    rw [← dist_zero_right]
                    exact mem_closedBall.mp hz); linarith)).continuousAt.continuousWithinAt)
                (fun _ _ => Set.mem_univ _))).isClosed
            have hnK : mkT ((ch j).Φ y) ∉ K := by
              rintro ⟨w, hw, he⟩
              exact hyU (he ▸ (ch i).mem_U w (by
                rw [mem_ball, dist_zero_right]
                have h1 : ‖w‖ ≤ 3 / 2 := (by
                  rw [← dist_zero_right]
                  exact mem_closedBall.mp hw); linarith))
            have hΦy := (ch j).smooth_Φ y (ball_subset_ball (by norm_num) hy)
            have hev0 : rFn i j =ᶠ[nhds y] 0 := by
              filter_upwards [isOpen_ball.mem_nhds hy,
                ((cont_mkT 8).continuousAt.comp hΦy.continuousAt).preimage_mem_nhds
                  (hKc.isOpen_compl.mem_nhds hnK)] with z hz1 hzK
              change ρ i (mkT ((ch j).Φ z)) = 0
              by_contra hne
              exact hzK (hρ_supp_K i _ ((ch j).mem_W z hz1) hne)
            unfold pDeriv
            rw [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev0).fderiv]; simp
          dsimp only [cross]; rw [if_pos hy]; simp_rw [hgrad0]
          rw [Matrix.det_eq_zero_of_column_eq_zero b₀ (fun _ => by simp), mul_zero]
      · have hnm : y ∉ Vji := fun h => hy h.1; dsimp only [cross];
          rw [if_neg hy, indicator_of_notMem hnm]
    rw [hlhs_Vij, ← hτ_img, integral_image_eq_integral_abs_det_fderiv_smul volume
        hVji_open.measurableSet
        (fun y hy => ((subCh_tr (ch j) (ch i) hy.1 hy.2).2.1.differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
        hτ_inj,
      hrhs_Vji]
    refine setIntegral_congr_fun hVji_open.measurableSet fun y ⟨hy1, hy2⟩ => ?_
    obtain ⟨hτy, hτs, hchain, hdet_pos⟩ := subCh_tr (ch j) (ch i) hy1 hy2
    have hτeq : mkT ((ch i).Φ (τ y)) = mkT ((ch j).Φ y) :=
      ((ch i).right_inv _ ⟨(ch j).mem_W y hy1, hy2⟩).2
    rw [abs_of_pos hdet_pos, smul_eq_mul]; dsimp only [rem, cross]
    rw [if_pos hτy, if_pos hy1]
    have hrj : rFn j i (τ y) = rFn j j y := by dsimp only [rFn]; rw [hτeq]
    have hgy : g (F i (τ y)) = g (F j y) := by
      have hint := mkT_eq.mp hτeq
      have he : F i (τ y) = F j y + fun b => ((Classical.choose (hint (t b)) : ℤ) : ℝ) := by
        ext b; have hsp := Classical.choose_spec (hint (t b));
          simp only [F, projT, Pi.sub_apply, Pi.add_apply] at hsp ⊢; linarith
      rw [he, hgper]
    have hτd := hτs.differentiableAt (by simp)
    have hJmul : jacMat (F j) y = jacMat τ y * jacMat (F i) (τ y) := by
      ext a b; simp only [jacMat, Matrix.of_apply, Matrix.mul_apply, pDeriv]
      have hΦj := ((ch j).smooth_Φ y (ball_subset_ball (by norm_num) hy1)).differentiableAt
        (by simp)
      have hΦi := ((ch i).smooth_Φ (τ y)
        (ball_subset_ball (by norm_num) hτy)).differentiableAt (by simp)
      have hpj : fderiv ℝ (fun z => (ch j).Φ z (t b)) y = (ContinuousLinearMap.proj (R := ℝ) (φ :=
            fun _ : Fin 8 => ℝ) (t b)).comp (fderiv ℝ (ch j).Φ y) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ :=
          fun _ : Fin 8 => ℝ) (t b)).hasFDerivAt.comp y hΦj.hasFDerivAt).fderiv
      change fderiv ℝ (fun z => (ch j).Φ z (t b)) y (Pi.single a 1) = _
      rw [hpj, ContinuousLinearMap.comp_apply, hchain, ContinuousLinearMap.comp_apply]
      have hexp : fderiv ℝ τ y (Pi.single a 1) = ∑ c : Fin (2 * k),
            fderiv ℝ (fun z => τ z c) y (Pi.single a 1) • Pi.single c 1 := by
        ext c; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact (DFunLike.congr_fun
          (((ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp y hτd.hasFDerivAt).fderiv)
          (Pi.single a 1)).symm
      rw [hexp, map_sum, map_sum]; simp only [map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      exact (DFunLike.congr_fun (((ContinuousLinearMap.proj (R := ℝ) (t b)).hasFDerivAt.comp (τ y)
          hΦi.hasFDerivAt).fderiv) (Pi.single c 1)).symm
    have hrmul : (fun a => pDeriv a (rFn i j) y) =
        (jacMat τ y).mulVec (fun a => pDeriv a (rFn i i) (τ y)) := by
      have hev : rFn i j =ᶠ[nhds y] (rFn i i ∘ τ) := by
        filter_upwards [isOpen_ball.mem_nhds hy1, ((cont_mkT 8).continuousAt.comp
            ((ch j).smooth_Φ y (ball_subset_ball (by norm_num) hy1)).continuousAt)
            |>.preimage_mem_nhds ((ch i).open_U.mem_nhds hy2)] with z hz1 hz2
        dsimp only [rFn, Function.comp_apply]
        rw [((ch i).right_inv _ ⟨(ch j).mem_W z hz1, hz2⟩).2]
      have hri_d := (hρ_pull_smooth i i (τ y) hτy).differentiableAt (by simp)
      have hfd := ((hri_d.hasFDerivAt.comp y hτd.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
      ext a; simp only [pDeriv, hfd, ContinuousLinearMap.comp_apply, Matrix.mulVec,
        dotProduct, jacMat, Matrix.of_apply]
      have hexp : fderiv ℝ τ y (Pi.single a 1) = ∑ c : Fin (2 * k),
            fderiv ℝ (fun z => τ z c) y (Pi.single a 1) • Pi.single c 1 := by
        ext c; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact (DFunLike.congr_fun
          (((ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp y hτd.hasFDerivAt).fderiv)
          (Pi.single a 1)).symm
      rw [hexp, map_sum]; simp only [map_smul, smul_eq_mul];
        exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hrj, hgy, ← jacMat_eq_det_fderiv hτd, hJmul, hrmul, det_uc_mul, Matrix.det_mul]; ring
  have hsplit_i : ∀ i : Fin N, (∫ x, rem i x) = ∑ j : Fin N, ∫ y, cross i j y := fun i => by
    have hpt : ∀ x, rem i x = ∑ j : Fin N,
        if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then rFn j i x * rem i x else 0 := fun x => by
      by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
      · simp only [if_pos hx, ← Finset.sum_mul, rFn, hρ_sum_one _ ((ch i).mem_W x hx), one_mul]
      · dsimp only [rem]; simp only [if_neg hx, Finset.sum_const_zero]
    have hint_j : ∀ j : Fin N, Integrable
        (fun x => if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then rFn j i x * rem i x else 0) :=
      fun j => by
        have hc : Continuous (fun x =>
            if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then rFn j i x * rem i x else 0) :=
          continuous_iff_continuousAt.mpr fun x => by
            by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
            · have hev : (fun z => if z ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
                  rFn j i z * rem i z else 0) =ᶠ[nhds x] fun z => rFn j i z * rem i z := by
                filter_upwards [isOpen_ball.mem_nhds hx] with z hz; simp [hz]
              exact ((hρ_pull_smooth j i x hx).continuousAt.mul
                (hrem_cont i).1.continuousAt).congr hev.symm
            · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
              have hev0 : (fun z => if z ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
                  rFn j i z * rem i z else 0) =ᶠ[nhds x] 0 := by
                filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
                split_ifs
                · change _ = (0 : ℝ); rw [hrem_zero i z (by
                    have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
                    have := norm_sub_norm_le x z; linarith), mul_zero]
                · rfl
              exact continuousAt_const.congr hev0.symm
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
            by_contra hnb
            have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
            exact hx (by dsimp only; split_ifs <;> [simp [hrem_zero i x (by linarith)]; rfl]))
    conv_lhs => arg 2; ext x; rw [hpt x]
    rw [integral_finsetSum _ fun j _ => hint_j j]
    exact Finset.sum_congr rfl fun j _ => hcov_ij i j
  simp_rw [hsplit_i]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => hcross_int i j]
  convert MeasureTheory.integral_zero (Fin (2 * k) → ℝ) ℝ with y
  by_cases hy : y ∈ ball (0 : Fin (2 * k) → ℝ) 2
  · simp only [cross, if_pos hy, ← Finset.mul_sum]
    have hcol_sum : (∑ i : Fin N,
        ((jacMat (F j) y).updateCol b₀ (fun a => pDeriv a (rFn i j) y)).det) =
        ((jacMat (F j) y).updateCol b₀ (fun a => ∑ i : Fin N, pDeriv a (rFn i j) y)).det := by
      have hcs : ∀ S : Finset (Fin N),
          (∑ i ∈ S, ((jacMat (F j) y).updateCol b₀ (fun a => pDeriv a (rFn i j) y)).det) =
          ((jacMat (F j) y).updateCol b₀ (∑ i ∈ S, fun a => pDeriv a (rFn i j) y)).det :=
        fun S => Finset.induction_on S
          (by symm; exact ((jacMat (F j) y).updateCol b₀ 0).det_eq_zero_of_column_eq_zero b₀ fun a
            => by simp)
          fun i S hi ih =>
            by rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.det_updateCol_add, ih]
      rw [hcs Finset.univ]; congr 1; ext a; simp [Matrix.updateCol_apply]
    have hgrad_sum : ∀ a, ∑ i : Fin N, pDeriv a (rFn i j) y = 0 := fun a => by
      have hd : HasFDerivAt (fun z => ∑ i ∈ (Finset.univ : Finset (Fin N)), rFn i j z)
          (∑ i ∈ (Finset.univ : Finset (Fin N)), fderiv ℝ (rFn i j) y) y :=
        (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
          fun i _ => ((hρ_pull_smooth i j y hy).differentiableAt (by
            simp)).hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [rFn])
      have hev1 : (fun z => ∑ i : Fin N, rFn i j z) =ᶠ[nhds y] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact hρ_sum_one _ ((ch j).mem_W z hz)
      have h0 := hd.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev1)
      simpa [pDeriv] using DFunLike.congr_fun h0 (Pi.single a 1)
    rw [hcol_sum]; simp_rw [hgrad_sum]
    rw [Matrix.det_eq_zero_of_column_eq_zero b₀ (fun _ => by simp), mul_zero]
  · dsimp only [cross]; simp only [if_neg hy, Finset.sum_const_zero]

private lemma intW_int {k N : ℕ} (_ : 1 ≤ k) (W : Set Tor8) (hWcomp : IsCompact W)
    (ch : Fin N → SubCh k W) (hcover : ∀ q ∈ W, ∃ i : Fin N, q ∈ (ch i).U1)
    (ρ : Fin N → Tor8 → ℝ)
    (hρ_smooth : ∀ (i j : Fin N) (x : Fin (2 * k) → ℝ), x ∈ ball (0 : Fin (2 * k) → ℝ) 2 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ρ i (mkT ((ch j).Φ z))) x)
    (hρ_nonneg : ∀ i q, 0 ≤ ρ i q)
    (hρ_sum_one : ∀ q ∈ W, ∑ i : Fin N, ρ i q = 1)
    (hρ_zero_not_U : ∀ i q, q ∉ (ch i).U → ρ i q = 0)
    (pullCh : Fin N → ((Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))) →
      (Fin (2 * k) → ℝ) → ℝ)
    (hpull_def : ∀ i η x, pullCh i η x =
      let _ := Classical.propDecidable (x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
      if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
        ρ i (mkT ((ch i).Φ x)) * η ((ch i).Φ x) (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1))
      else 0)
    (hpull_zero : ∀ i η x, (3 / 2 : ℝ) ≤ ‖x‖ → pullCh i η x = 0)
    (hpull_cont_const : ∀ i (η₀ : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))),
      Continuous (pullCh i (fun _ => η₀)) ∧
      Integrable (pullCh i (fun _ => η₀)))
    (hintW_stokes : ∀ (t : Fin (2 * k) → Fin 8) (b₀ : Fin (2 * k)) (g : (Fin (2 * k) → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ (y : Fin (2 * k) → ℝ) (z : Fin (2 * k) → ℤ), g (y + fun b => (z b : ℝ)) = g y) →
      (∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ,
        pullCh i (fun p => pDeriv b₀ g (fun b => p (t b)) • cAlt t) x) = 0)
    (t : Fin (2 * k) → Fin 8) :
    ∃ d : ℤ,
      (∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ, pullCh i (fun _ => cAlt t) x) = (d : ℝ) := by
  let projT (t : Fin (2 * k) → Fin 8) (p : Fin 8 → ℝ) : Fin (2 * k) → ℝ := fun b => p (t b)
  let intW (η : (Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))) : ℝ :=
    ∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ, pullCh i η x
  classical
  let hρ_pull_smooth := hρ_smooth
  let F (i : Fin N) (z : Fin (2 * k) → ℝ) : Fin (2 * k) → ℝ := projT t ((ch i).Φ z)
  have hF_s : ∀ i x, x ∈ ball (0 : Fin (2 * k) → ℝ) (9 / 4) →
      ContDiffAt ℝ (⊤ : ℕ∞) (F i) x := fun i x hx =>
    contDiffAt_pi.mpr fun b => (contDiffAt_pi.mp ((ch i).smooth_Φ x hx)) (t b)
  let crit (i : Fin N) : Set (Fin (2 * k) → ℝ) := {x ∈ closedBall (0 : Fin (2 * k) → ℝ) 1 |
      LinearMap.det (fderiv ℝ (F i) x).toLinearMap = 0}
  have hcrit_null : ∀ (i : Fin N) (z : Fin (2 * k) → ℤ),
      volume ((fun y => y + fun b => (z b : ℝ)) '' (F i '' crit i)) = 0 :=
    fun i z => by

      let fz : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun x => F i x + fun b => (z b : ℝ)
      have hsard := MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
        (μ := volume) (f := fz) (s := crit i)
        (f' := fun x => fderiv ℝ (F i) x)
        (fun x hx => by
          have hxb : x ∈ ball 0 (9 / 4) := by
            rw [mem_ball, dist_zero_right]
            have h1 : ‖x‖ ≤ 1 := (by rw [← dist_zero_right]; exact mem_closedBall.mp hx.1)
            linarith
          exact (((hF_s i x hxb).differentiableAt (by simp)).hasFDerivAt.add_const
            _).hasFDerivWithinAt)
        (fun _ hx => hx.2)
      simpa only [Set.image_image] using hsard
  let allCrit : Set (Fin (2 * k) → ℝ) :=
    ⋃ i : Fin N, ⋃ z : Fin (2 * k) → ℤ, (fun y => y + fun b => (z b : ℝ)) '' (F i '' crit i)
  have hallCrit_null : volume allCrit = 0 :=
    MeasureTheory.measure_iUnion_null fun i => MeasureTheory.measure_iUnion_null (hcrit_null i)
  have hcube_pos : 0 < volume (ball (0 : Fin (2 * k) → ℝ) 1) :=
    isOpen_ball.measure_pos _ ⟨0, mem_ball_self one_pos⟩
  obtain ⟨y₀, _, hy₀_reg⟩ : ∃ y₀ ∈ ball (0 : Fin (2 * k) → ℝ) 1, y₀ ∉ allCrit := by
    have hpos : 0 < volume (ball (0 : Fin (2 * k) → ℝ) 1 \ allCrit) := by
      rwa [MeasureTheory.measure_sdiff_null hallCrit_null]
    exact MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
  let πT : Tor8 → Torus (2 * k) := Quotient.lift (fun p => mkT (projT t p)) fun p₁ p₂ h =>
      mkT_eq.mpr fun b => h (t b)
  have hπT_cont : Continuous πT := continuous_quot_lift _
    ((cont_mkT (2 * k)).comp (continuous_pi fun b => continuous_apply (t b)))
  let fib : Set Tor8 := {q ∈ W | πT q = mkT y₀}
  have hfib_comp : IsCompact fib := hWcomp.inter_right (isClosed_eq hπT_cont continuous_const)
  have hift : ∀ q ∈ fib, ∃ (iq : Fin N) (e : OpenPartialHomeomorph (Fin (2 * k) → ℝ)
      (Fin (2 * k) → ℝ)) (zq : Fin (2 * k) → ℤ) (δq : ℝ) (sgn : ℤ),
      (sgn = 1 ∨ sgn = -1) ∧ 0 < δq ∧ δq < 1 / 4 ∧
      q ∈ (ch iq).U1 ∧
      e.source ⊆ ball 0 2 ∧
      (∀ x ∈ e.source, e x = F iq x) ∧
      e.target = ball (y₀ + fun b => (zq b : ℝ)) δq ∧
      (∀ x ∈ e.source, LinearMap.det (fderiv ℝ (F iq) x).toLinearMap =
          (sgn : ℝ) * |LinearMap.det (fderiv ℝ (F iq) x).toLinearMap|) ∧
      (∀ q' ∈ fib, q' ∈ (fun x => mkT ((ch iq).Φ x)) '' e.source → q' = q) := by
    rintro q ⟨hqW, hqπ⟩
    obtain ⟨iq, hiq⟩ := hcover q hqW
    let xq := (ch iq).inv q
    have hxq1 : xq ∈ ball (0 : Fin (2 * k) → ℝ) 1 := (ch iq).inv_U1 q ⟨hqW, hiq⟩
    have hxq2 : xq ∈ ball (0 : Fin (2 * k) → ℝ) 2 := ball_subset_ball (by norm_num) hxq1
    have hmk_xq : mkT ((ch iq).Φ xq) = q := ((ch iq).right_inv q ⟨hqW, (ch iq).U1_sub_U hiq⟩).2
    have hFeq : mkT (F iq xq) = mkT y₀ := by
      rw [← hqπ, ← hmk_xq]; rfl
    let zq : Fin (2 * k) → ℤ := fun b => Classical.choose ((mkT_eq.mp hFeq) b)
    have hFxq : F iq xq = y₀ + fun b => (zq b : ℝ) := by
      ext b; have hsp := Classical.choose_spec ((mkT_eq.mp hFeq) b);
        simp only [zq, Pi.sub_apply, Pi.add_apply] at hsp ⊢; linarith
    have hdet_ne : LinearMap.det (fderiv ℝ (F iq) xq).toLinearMap ≠ 0 := fun h0 =>
      hy₀_reg (mem_iUnion.mpr ⟨iq, mem_iUnion.mpr ⟨-zq, F iq xq,
        ⟨xq, ⟨Metric.ball_subset_closedBall hxq1, h0⟩, rfl⟩,
        by ext b; simp [hFxq]⟩⟩)
    have hFx_s := hF_s iq xq (ball_subset_ball (by norm_num) hxq1)
    have hstrict : HasStrictFDerivAt (F iq) (fderiv ℝ (F iq) xq) xq :=
      hFx_s.hasStrictFDerivAt (by simp)
    have hbij : Function.Bijective (fderiv ℝ (F iq) xq).toLinearMap := by
      have hinj : Function.Injective (fderiv ℝ (F iq) xq).toLinearMap := by
        let bF := Pi.basisFun ℝ (Fin (2 * k))
        let M := LinearMap.toMatrix bF bF (fderiv ℝ (F iq) xq).toLinearMap
        have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
          (isUnit_iff_ne_zero.mpr (by rwa [← LinearMap.det_toMatrix bF] at hdet_ne))
        obtain ⟨U, hU⟩ := hMu
        refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
        have hmv : M.mulVec v = 0 := by
          ext a
          have h1 := congrFun (LinearMap.toMatrix_mulVec_repr bF bF (fderiv ℝ (F iq)
            xq).toLinearMap v) a
          rw [hv, map_zero] at h1
          have h1' : (0 : Fin (2 * k) → ℝ) a = (M.mulVec v) a := h1.symm
          exact h1'.symm
        have h2 : ((↑U⁻¹ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) * M).mulVec v = 0 := by
          rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
        have h3 : (↑U⁻¹ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) * M = 1 := by
          rw [← hU]; exact U.inv_mul
        rwa [h3, Matrix.one_mulVec] at h2
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let L : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin (2 * k) → ℝ) :=
      (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hstrictL : HasStrictFDerivAt (F iq) (L : (Fin (2 * k) → ℝ) →L[ℝ] (Fin (2 * k) → ℝ)) xq :=
      by
      convert hstrict; ext v; rfl
    let e0 := hstrictL.toOpenPartialHomeomorph (F iq)
    have hxq_e0 : xq ∈ e0.source := hstrictL.mem_toOpenPartialHomeomorph_source
    let sgn : ℤ := if 0 < LinearMap.det (fderiv ℝ (F iq) xq).toLinearMap then 1 else -1
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> [left; right] <;> rfl
    have hdet_cont : ContinuousAt
        (fun x => LinearMap.det (fderiv ℝ (F iq) x).toLinearMap) xq := by
      have hcd : ContinuousAt (fun x => (jacMat (F iq) x).det) xq := by
        simp only [Matrix.det_apply, jacMat, Matrix.of_apply, pDeriv, Units.smul_def,
          zsmul_eq_mul]
        exact tendsto_finsetSum _ fun π _ => continuousAt_const.mul
          (tendsto_finsetProd _ fun b _ =>
            (ContinuousLinearMap.apply ℝ ℝ (Pi.single (π b) 1)).continuous.continuousAt.comp
              (((contDiffAt_pi.mp hFx_s) b).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt)
      refine hcd.congr ?_
      filter_upwards [(hFx_s.of_le (m :=
        (2 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)] with x hx
      exact jacMat_eq_det_fderiv (hx.differentiableAt (by simp))
    have hsame_sign : ∀ᶠ x in nhds xq, LinearMap.det (fderiv ℝ (F iq) x).toLinearMap =
          (sgn : ℝ) * |LinearMap.det (fderiv ℝ (F iq) x).toLinearMap| := by
      by_cases hp : 0 < LinearMap.det (fderiv ℝ (F iq) xq).toLinearMap
      · have hs1 : sgn = 1 := if_pos hp
        filter_upwards [hdet_cont.eventually (lt_mem_nhds hp)] with x hx
        simp [hs1, abs_of_pos hx]
      · have hn : LinearMap.det (fderiv ℝ (F iq) xq).toLinearMap < 0 :=
          lt_of_le_of_ne (not_lt.mp hp) hdet_ne
        have hsm : sgn = -1 := if_neg hp
        filter_upwards [hdet_cont.eventually (gt_mem_nhds hn)] with x hx
        simp [hsm, abs_of_neg hx]
    obtain ⟨rA, hrA, hballA⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (e0.open_source.mem_nhds hxq_e0)
        (Filter.inter_mem (isOpen_ball.mem_nhds hxq2) hsame_sign))
    have hopen_img : IsOpen (e0 '' ball xq rA) := e0.isOpen_image_of_subset_source isOpen_ball
        fun x hx => (hballA (mem_ball.mp hx)).1
    have hmem_img : y₀ + (fun b => (zq b : ℝ)) ∈ e0 '' ball xq rA := ⟨xq, mem_ball_self hrA, hFxq⟩
    obtain ⟨δ0, hδ0, hballT⟩ := Metric.isOpen_iff.mp hopen_img _ hmem_img
    let δq : ℝ := min δ0 (1 / 5)
    have hδq0 : 0 < δq := lt_min hδ0 (by norm_num)
    have hδq4 : δq < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let Bq := ball (y₀ + fun b => (zq b : ℝ)) δq
    have hBq_sub : Bq ⊆ e0.target := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hballT (ball_subset_ball (min_le_left _ _) hy)
      exact e0.map_source (hballA (mem_ball.mp hx)).1
    let e := e0.restrOpen (e0.symm '' Bq)
      (e0.symm.isOpen_image_of_subset_source isOpen_ball hBq_sub)
    have he_src : e.source = e0.symm '' Bq :=
      Set.inter_eq_right.mpr fun x ⟨y, hy, hx⟩ => hx ▸ e0.map_target (hBq_sub hy)
    have he_subA : e.source ⊆ ball xq rA := by
      rw [he_src]; rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hballT (ball_subset_ball (min_le_left _ _) hy)
      rwa [e0.left_inv (hballA (mem_ball.mp hx)).1]
    have he_tgt : e.target = Bq := by
      rw [← e.image_source_eq_target, he_src]; ext y
      simp only [mem_image]; exact ⟨fun ⟨x, ⟨y', hy', hxy⟩, hxe⟩ => by
          have : e x = y' := by change e0 x = y'; rw [← hxy, e0.right_inv (hBq_sub hy')]
          rwa [← hxe, this],
        fun hy => ⟨e0.symm y, ⟨y, hy, rfl⟩, e0.right_inv (hBq_sub hy)⟩⟩
    refine ⟨iq, e, zq, δq, sgn, hsgn, hδq0, hδq4, hiq,
      fun x hx => (hballA (mem_ball.mp (he_subA hx))).2.1,
      fun _ _ => rfl, he_tgt,
      fun x hx => (hballA (mem_ball.mp (he_subA hx))).2.2, ?_⟩
    rintro q' ⟨_, hq'π⟩ ⟨x, hx, rfl⟩
    have hxe0 : x ∈ e0.source := (hballA (mem_ball.mp (he_subA hx))).1
    have hxB : F iq x ∈ Bq := he_tgt ▸ e.map_source hx
    have hint : isIntVec (F iq x - (y₀ + fun b => (zq b : ℝ))) := by
      intro b
      obtain ⟨zb, hzb⟩ := (mkT_eq.mp hq'π) b
      refine ⟨zb - zq b, ?_⟩
      have hzb' : F iq x b - y₀ b = (zb : ℝ) := hzb
      simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; linarith
    have hzero : F iq x - (y₀ + fun b => (zq b : ℝ)) = 0 :=
      isIntVec_eq_zero_of_abs_lt_one hint fun b =>
        lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using
            norm_le_pi_norm (F iq x - (y₀ + fun b => (zq b : ℝ))) b)
          (lt_trans (by
            have hb : dist (F iq x) (y₀ + fun b => (zq b : ℝ)) < δq := mem_ball.mp hxB
            rwa [dist_eq_norm] at hb) (by linarith))
    have heqx : x = xq := e0.injOn hxe0 hxq_e0 ((sub_eq_zero.mp hzero).trans hFxq.symm)
    rw [heqx]; exact hmk_xq
  have hrel_open : ∀ (i : Fin N) {A : Set (Fin (2 * k) → ℝ)}, IsOpen A → A ⊆ ball 0 2 →
      ∃ V : Set Tor8, IsOpen V ∧ W ∩ V = (fun x => mkT ((ch i).Φ x)) '' A :=
    fun i {A} hAo hAsub => by

      have hcont_inv_W : ∀ q ∈ W ∩ (ch i).U, (ch i).inv q ∈ A →
          ∃ Vq : Set Tor8, IsOpen Vq ∧ q ∈ Vq ∧ Vq ⊆ (ch i).U ∧
            ∀ q' ∈ W ∩ Vq, (ch i).inv q' ∈ A := fun q hq hqA => by
        obtain ⟨j, hj⟩ := hcover q hq.1
        let y := (ch j).inv q
        have hy2 : y ∈ ball 0 2 := ball_subset_ball (by norm_num) ((ch j).inv_U1 q ⟨hq.1, hj⟩)
        have hmy : mkT ((ch j).Φ y) = q := ((ch j).right_inv q ⟨hq.1, (ch j).U1_sub_U hj⟩).2
        obtain ⟨_, hτs, _, _⟩ := subCh_tr (ch j) (ch i) hy2 (hmy ▸ hq.2)
        have hpre : ∀ᶠ z in nhds y, (ch i).inv (mkT ((ch j).Φ z)) ∈ A :=
          hτs.continuousAt.preimage_mem_nhds (hAo.mem_nhds (by rwa [hmy]))
        obtain ⟨η, hη, hbη⟩ := Metric.eventually_nhds_iff.mp
          (Filter.inter_mem (isOpen_ball.mem_nhds hy2) hpre)
        let r0 : ℝ := min (η / 2) ((2 - ‖y‖) / 2)
        have hr0 : 0 < r0 := lt_min (by linarith)
          (by
            have h1 : ‖y‖ < 2 := (by rw [← dist_zero_right]; exact mem_ball.mp hy2)
            linarith)
        let Cj : Set Tor8 := (fun z => mkT ((ch j).Φ z)) '' (closedBall 0 (‖y‖ + r0) \ ball y r0)
        have hsub2 : closedBall (0 : Fin (2 * k) → ℝ) (‖y‖ + r0) ⊆ ball 0 2 :=
          fun z hz => by
            have h1 : ‖z‖ ≤ ‖y‖ + r0 := by simpa using hz
            have h2 : r0 ≤ (2 - ‖y‖) / 2 := min_le_right _ _
            have h3 : ‖y‖ < 2 := by simpa using hy2
            rw [mem_ball, dist_zero_right]; linarith
        have hCjc : IsClosed Cj :=
          (((isCompact_closedBall 0 (‖y‖ + r0)).diff isOpen_ball).image_of_continuousOn
            ((cont_mkT 8).continuousOn.comp (fun z hz => ((ch j).smooth_Φ z
                (ball_subset_ball (by norm_num) (hsub2 hz.1)))
                |>.continuousAt.continuousWithinAt)
              (fun _ _ => Set.mem_univ _))).isClosed

        have hy1 : ‖y‖ < 1 := by simpa using (ch j).inv_U1 q ⟨hq.1, hj⟩
        let Cj1 : Set Tor8 := (fun z => mkT ((ch j).Φ z)) '' (closedBall 0 1 \ ball y r0)
        have hCj1c : IsClosed Cj1 :=
          (((isCompact_closedBall 0 1).diff isOpen_ball).image_of_continuousOn
            ((cont_mkT 8).continuousOn.comp (fun z hz => ((ch j).smooth_Φ z
                (by
                  rw [mem_ball, dist_zero_right]
                  have h1 : ‖z‖ ≤ 1 := (by
                    rw [← dist_zero_right]
                    exact mem_closedBall.mp hz.1); linarith))
                |>.continuousAt.continuousWithinAt)
              (fun _ _ => Set.mem_univ _))).isClosed
        have hq_not_Cj1 : q ∉ Cj1 := by
          rintro ⟨z, ⟨hz1, hzn⟩, hze⟩
          have hz2 : z ∈ ball (0 : Fin (2 * k) → ℝ) 2 := by
            rw [mem_ball, dist_zero_right]
            have h1 : ‖z‖ ≤ 1 := (by rw [← dist_zero_right]; exact mem_closedBall.mp hz1)
            linarith
          have hze' : mkT ((ch j).Φ z) = q := hze
          have hzy : z = y := by rw [← (ch j).left_inv z hz2, hze']
          exact hzn (hzy ▸ mem_ball_self hr0)
        refine ⟨(ch i).U ∩ (ch j).U1 ∩ Cj1ᶜ,
          ((ch i).open_U.inter (ch j).open_U1).inter hCj1c.isOpen_compl,
          ⟨⟨hq.2, hj⟩, hq_not_Cj1⟩, fun _ h => h.1.1,
          fun q' ⟨hq'W, ⟨_, hq'j⟩, hq'n⟩ => ?_⟩
        let z := (ch j).inv q'
        have hz1 : z ∈ ball 0 1 := (ch j).inv_U1 q' ⟨hq'W, hq'j⟩
        have hmz : mkT ((ch j).Φ z) = q' := ((ch j).right_inv q' ⟨hq'W, (ch j).U1_sub_U hq'j⟩).2
        have hzy : z ∈ ball y r0 := by
          by_contra hnb
          exact hq'n ⟨z, ⟨Metric.ball_subset_closedBall hz1, hnb⟩, hmz⟩
        have hdist : dist z y < η := lt_trans hzy (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        simpa [hmz] using (hbη hdist).2
      let V : Set Tor8 := ⋃ (q : Tor8) (h : q ∈ W ∩ (ch i).U ∧ (ch i).inv q ∈ A),
        Classical.choose (hcont_inv_W q h.1 h.2)
      refine ⟨V, isOpen_iUnion fun q => isOpen_iUnion fun h =>
        (Classical.choose_spec (hcont_inv_W q h.1 h.2)).1, ?_⟩
      ext q; constructor
      · rintro ⟨hqW, hqV⟩
        obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hqV
        obtain ⟨_, _, hsubU, hinA⟩ := Classical.choose_spec (hcont_inv_W p hp.1 hp.2)
        exact ⟨(ch i).inv q, hinA q ⟨hqW, hqp⟩, ((ch i).right_inv q ⟨hqW, hsubU hqp⟩).2⟩
      · rintro ⟨x, hxA, rfl⟩
        have hx2 := hAsub hxA
        have hmem : mkT ((ch i).Φ x) ∈ W ∩ (ch i).U ∧ (ch i).inv (mkT ((ch i).Φ x)) ∈ A :=
          ⟨⟨(ch i).mem_W x hx2, (ch i).mem_U x hx2⟩, by rwa [(ch i).left_inv x hx2]⟩
        exact ⟨hmem.1.1, Set.mem_iUnion₂.mpr ⟨_, hmem,
          (Classical.choose_spec (hcont_inv_W _ hmem.1 hmem.2)).2.1⟩⟩
  have hfib_fin : fib.Finite := by
    have hopen_pt : ∀ q ∈ fib, ∃ V : Set Tor8, IsOpen V ∧ q ∈ V ∧
        ∀ q' ∈ fib, q' ∈ V → q' = q := fun q hq => by
      obtain ⟨iq, e, zq, δq, _, _, hδq0, _, hiq, hsub2, hFe, htgt, _, hiso⟩ := hift q hq
      obtain ⟨V, hVo, hWV⟩ := hrel_open iq e.open_source hsub2
      have hqV : q ∈ V := by
        have hqimg : q ∈ (fun x => mkT ((ch iq).Φ x)) '' e.source := by
          refine ⟨e.symm (y₀ + fun b => (zq b : ℝ)),
            e.map_target (htgt.symm ▸ mem_ball_self hδq0), ?_⟩
          have hxq1 := (ch iq).inv_U1 q ⟨hq.1, hiq⟩
          have hxq2 : (ch iq).inv q ∈ ball 0 2 := ball_subset_ball (by norm_num) hxq1
          have hmk := ((ch iq).right_inv q ⟨hq.1, (ch iq).U1_sub_U hiq⟩).2
          let x' := e.symm (y₀ + fun b => (zq b : ℝ))
          have hx's : x' ∈ e.source := e.map_target (htgt.symm ▸ mem_ball_self hδq0)
          have hFx' : F iq x' = y₀ + fun b => (zq b : ℝ) := by
            rw [← hFe x' hx's]; exact e.right_inv (htgt.symm ▸ mem_ball_self hδq0)
          have hq'fib : mkT ((ch iq).Φ x') ∈ fib := ⟨(ch iq).mem_W x' (hsub2 hx's), by
              change mkT (F iq x') = mkT y₀
              rw [hFx']; exact mkTorus_add_int y₀ zq⟩
          exact hiso _ hq'fib ⟨x', hx's, rfl⟩
        rw [← hWV] at hqimg; exact hqimg.2
      exact ⟨V, hVo, hqV, fun q' hq' hq'V => hiso q' hq' (by rw [← hWV]; exact ⟨hq'.1, hq'V⟩)⟩
    obtain ⟨F0, hF0cov⟩ := hfib_comp.elim_finite_subcover
      (fun q : fib => Classical.choose (hopen_pt q.1 q.2))
      (fun q => (Classical.choose_spec (hopen_pt q.1 q.2)).1)
      (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, (Classical.choose_spec (hopen_pt q hq)).2.1⟩)
    refine (F0.finite_toSet.image Subtype.val).subset fun q hq => ?_
    obtain ⟨p, hp1⟩ := mem_iUnion.mp (hF0cov hq)
    obtain ⟨hpF, hqp⟩ := mem_iUnion.mp hp1
    exact ⟨p, hpF, ((Classical.choose_spec (hopen_pt p.1 p.2)).2.2 q hq hqp).symm⟩
  let S : Finset Tor8 := hfib_fin.toFinset
  have hsep : ∀ q ∈ S, ∃ Uq : Set Tor8, IsOpen Uq ∧ q ∈ Uq ∧
      ∀ p ∈ S, p ≠ q → Disjoint Uq (by exact Set.univ) ∨ True := fun _ _ =>
    ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => Or.inr trivial⟩
  have hpair_disj : ∃ Uq : Tor8 → Set Tor8, (∀ q ∈ S, IsOpen (Uq q) ∧ q ∈ Uq q) ∧
      (S : Set Tor8).PairwiseDisjoint Uq := by
    classical
    have hex : ∀ p q : Tor8, p ≠ q → ∃ U V : Set Tor8,
        IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V := fun p q h => t2_separation h
    let U2 (p q : Tor8) : Set Tor8 := if h : p ≠ q then Classical.choose (hex p q h) else Set.univ
    let V2 (p q : Tor8) : Set Tor8 :=
      if h : p ≠ q then Classical.choose (Classical.choose_spec (hex p q h)) else Set.univ
    let Uq (q : Tor8) : Set Tor8 := (⋂ p ∈ S.erase q, U2 q p) ∩ (⋂ p ∈ S.erase q, V2 p q)
    refine ⟨Uq, fun q _ => ⟨IsOpen.inter
      (Set.Finite.isOpen_biInter (S.erase q).finite_toSet fun p hp => by
        have hne : q ≠ p := (Finset.mem_erase.mp hp).1.symm
        dsimp [U2]; rw [dif_pos hne];
          exact (Classical.choose_spec (Classical.choose_spec (hex q p hne))).1)
      (Set.Finite.isOpen_biInter (S.erase q).finite_toSet fun p hp => by
        have hne : p ≠ q := (Finset.mem_erase.mp hp).1
        dsimp [V2]; rw [dif_pos hne];
          exact (Classical.choose_spec (Classical.choose_spec (hex p q hne))).2.1),
      ⟨Set.mem_iInter₂.mpr fun p hp => by
        have hne : q ≠ p := (Finset.mem_erase.mp hp).1.symm
        dsimp [U2]; rw [dif_pos hne];
          exact (Classical.choose_spec (Classical.choose_spec (hex q p hne))).2.2.1,
       Set.mem_iInter₂.mpr fun p hp => by
        have hne : p ≠ q := (Finset.mem_erase.mp hp).1
        dsimp [V2]; rw [dif_pos hne];
          exact (Classical.choose_spec (Classical.choose_spec (hex p q hne))).2.2.2.1⟩⟩,
      fun q₁ h₁ q₂ h₂ hne => Set.disjoint_left.mpr fun r hr₁ hr₂ => by
        have hA : r ∈ U2 q₁ q₂ := Set.mem_iInter₂.mp hr₁.1 q₂ (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩)
        have hB : r ∈ V2 q₁ q₂ := Set.mem_iInter₂.mp hr₂.2 q₁ (Finset.mem_erase.mpr ⟨hne, h₁⟩)
        dsimp only [U2, V2] at hA hB; rw [dif_pos hne] at hA hB
        exact Set.disjoint_left.mp
          (Classical.choose_spec (Classical.choose_spec (hex q₁ q₂ hne))).2.2.2.2 hA hB⟩
  obtain ⟨Uq, hUq_mem, hUq_disj⟩ := hpair_disj
  have hift2 : ∀ q : S, ∃ (iq : Fin N)
      (e : OpenPartialHomeomorph (Fin (2 * k) → ℝ) (Fin (2 * k) → ℝ))
      (zq : Fin (2 * k) → ℤ) (δq : ℝ) (sgn : ℤ) (Vq : Set Tor8),
      (sgn = 1 ∨ sgn = -1) ∧ 0 < δq ∧ δq < 1 / 4 ∧
      IsOpen Vq ∧ Vq ⊆ Uq q.1 ∧ q.1 ∈ Vq ∧
      W ∩ Vq = (fun x => mkT ((ch iq).Φ x)) '' e.source ∧
      e.source ⊆ ball 0 2 ∧
      (∀ x ∈ e.source, e x = F iq x) ∧
      e.target = ball (y₀ + fun b => (zq b : ℝ)) δq ∧
      (∀ x ∈ e.source, LinearMap.det (fderiv ℝ (F iq) x).toLinearMap =
          (sgn : ℝ) * |LinearMap.det (fderiv ℝ (F iq) x).toLinearMap|) := fun q => by
    have hqf : q.1 ∈ fib := hfib_fin.mem_toFinset.mp q.2
    obtain ⟨iq, e, zq, δq, sgn, hsgn, hδq0, hδq4, _, hsub2, hFe, htgt, hsign, hiso⟩ :=
      hift q.1 hqf
    let yq := y₀ + fun b => (zq b : ℝ)
    let xq := e.symm yq
    have hxq_s : xq ∈ e.source := e.map_target (htgt.symm ▸ mem_ball_self hδq0)
    have hmk_xq : mkT ((ch iq).Φ xq) = q.1 := hiso _
      ⟨(ch iq).mem_W xq (hsub2 hxq_s), by
        change mkT (F iq xq) = mkT y₀
        rw [← hFe xq hxq_s, e.right_inv (htgt.symm ▸ mem_ball_self hδq0)]
        exact mkTorus_add_int y₀ zq⟩
      ⟨xq, hxq_s, rfl⟩
    have hΦxq := (ch iq).smooth_Φ xq (ball_subset_ball (by norm_num) (hsub2 hxq_s))
    have hpreU : ∀ᶠ x in nhds xq, x ∈ e.source ∧ mkT ((ch iq).Φ x) ∈ Uq q.1 :=
      Filter.inter_mem (e.open_source.mem_nhds hxq_s)
        (((cont_mkT 8).continuousAt.comp hΦxq.continuousAt).preimage_mem_nhds
          ((hUq_mem q.1 q.2).1.mem_nhds (hmk_xq ▸ (hUq_mem q.1 q.2).2)))
    obtain ⟨r1, hr1, hbr1⟩ := Metric.eventually_nhds_iff.mp hpreU
    have hop := e.isOpen_image_of_subset_source isOpen_ball fun x hx => (hbr1 (mem_ball.mp hx)).1
    have hyq_m : yq ∈ e '' ball xq r1 :=
      ⟨xq, mem_ball_self hr1, e.right_inv (htgt.symm ▸ mem_ball_self hδq0)⟩
    obtain ⟨δ1, hδ1, hbδ1⟩ := Metric.isOpen_iff.mp hop yq hyq_m
    let δ' := min δq δ1
    have hδ'0 : 0 < δ' := lt_min hδq0 hδ1
    have hB' : ball yq δ' ⊆ e.target := by
      rw [htgt]; exact ball_subset_ball (min_le_left _ _)
    let e' := e.restrOpen (e.symm '' ball yq δ')
      (e.symm.isOpen_image_of_subset_source isOpen_ball hB')
    have he's : e'.source = e.symm '' ball yq δ' :=
      Set.inter_eq_right.mpr fun _ ⟨y, hy, hx⟩ => hx ▸ e.map_target (hB' hy)
    have he'sub : e'.source ⊆ e.source ∩ ball xq r1 := by
      rw [he's]; rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hbδ1 (ball_subset_ball (min_le_right _ _) hy)
      rw [e.left_inv (hbr1 (mem_ball.mp hx)).1]; exact ⟨(hbr1 (mem_ball.mp hx)).1, hx⟩
    have he't : e'.target = ball yq δ' := by
      rw [← e'.image_source_eq_target, he's]; ext y
      simp only [mem_image]; exact ⟨fun ⟨x, ⟨y', hy', hxy⟩, hxe⟩ => by
          have : e' x = y' := by change e x = y'; rw [← hxy, e.right_inv (hB' hy')]
          rwa [← hxe, this],
        fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hB' hy)⟩⟩
    obtain ⟨V0, hV0o, hWV0⟩ := hrel_open iq e'.open_source fun x hx => hsub2 (he'sub hx).1
    let Vq := V0 ∩ Uq q.1
    have hWVq : W ∩ Vq = (fun x => mkT ((ch iq).Φ x)) '' e'.source := by
      have h1 : W ∩ Vq = (W ∩ V0) ∩ Uq q.1 := by ext; simp [Vq, and_assoc]
      rw [h1, hWV0, Set.inter_eq_left.mpr]
      rintro _ ⟨x, hx, rfl⟩
      exact (hbr1 (mem_ball.mp (he'sub hx).2)).2
    have hqVq : q.1 ∈ Vq := by
      have : q.1 ∈ W ∩ Vq := by
        rw [hWVq]; exact ⟨xq, by rw [he's]; exact ⟨yq, mem_ball_self hδ'0, rfl⟩, hmk_xq⟩
      exact this.2
    exact ⟨iq, e', zq, δ', sgn, Vq, hsgn, hδ'0, lt_of_le_of_lt (min_le_left _ _) hδq4,
      hV0o.inter (hUq_mem q.1 q.2).1, Set.inter_subset_right, hqVq, hWVq,
      fun x hx => hsub2 (he'sub hx).1, fun x hx => hFe x (he'sub hx).1, he't,
      fun x hx => hsign x (he'sub hx).1⟩
  let iq (q : S) := Classical.choose (hift2 q)
  let spec1 (q : S) := Classical.choose_spec (hift2 q)
  let eq_ (q : S) := Classical.choose (spec1 q)
  let spec2 (q : S) := Classical.choose_spec (spec1 q)
  let zq (q : S) := Classical.choose (spec2 q)
  let spec3 (q : S) := Classical.choose_spec (spec2 q)
  let δq (q : S) := Classical.choose (spec3 q)
  let spec4 (q : S) := Classical.choose_spec (spec3 q)
  let sgn (q : S) := Classical.choose (spec4 q)
  let spec5 (q : S) := Classical.choose_spec (spec4 q)
  let Vq (q : S) := Classical.choose (spec5 q)
  let hsp (q : S) := Classical.choose_spec (spec5 q)
  let Wrem : Set Tor8 := W \ ⋃ q : S, Vq q
  have hWrem_c : IsCompact Wrem := hWcomp.diff (isOpen_iUnion fun q => (hsp q).2.2.2.1)
  have hnot_img : mkT y₀ ∉ πT '' Wrem := by
    rintro ⟨p, ⟨hpW, hpnV⟩, hpπ⟩
    have hpS : p ∈ S := hfib_fin.mem_toFinset.mpr ⟨hpW, hpπ⟩
    exact hpnV (mem_iUnion.mpr ⟨⟨p, hpS⟩, (hsp ⟨p, hpS⟩).2.2.2.2.2.1⟩)
  obtain ⟨δrem, hδrem, hbrem⟩ := Metric.isOpen_iff.mp
    (((hWrem_c.image hπT_cont).isClosed.isOpen_compl).preimage (cont_mkT (2 * k)))
    y₀ hnot_img
  let δ : ℝ := Finset.fold min (min δrem (1 / 5)) (fun q : S => δq q) Finset.univ
  have hδ_pos : 0 < δ := by
    have hfold : ∀ T : Finset S, 0 < Finset.fold min (min δrem (1 / 5)) δq T := fun T =>
      Finset.induction_on T (lt_min hδrem (by norm_num)) fun q T _ ih => by
        rw [Finset.fold_insert_idem]; exact lt_min (hsp q).2.1 ih
    exact hfold Finset.univ
  have hδ_le_rem : δ ≤ δrem := le_trans (by
      have hf : ∀ T : Finset S, Finset.fold min (min δrem (1 / 5)) δq T ≤ min δrem (1 / 5) :=
        fun T => Finset.induction_on T le_rfl fun q T _ ih => by
          rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
      exact hf Finset.univ) (min_le_left _ _)
  have hδ_lt4 : δ < 1 / 4 := by
    have hf : ∀ T : Finset S, Finset.fold min (min δrem (1 / 5)) δq T ≤ min δrem (1 / 5) :=
      fun T => Finset.induction_on T le_rfl fun q T _ ih => by
        rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact lt_of_le_of_lt ((hf Finset.univ).trans (min_le_right _ _)) (by norm_num)
  have hδ_le_q : ∀ q : S, δ ≤ δq q := fun q => by
    have hf : ∀ T : Finset S, q ∈ T → Finset.fold min (min δrem (1 / 5)) δq T ≤ δq q :=
      fun T => Finset.induction_on T (fun h => absurd h (Finset.notMem_empty q))
        fun p T _ ih hq => by
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hq with rfl | hqT
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hqT)
    exact hf Finset.univ (Finset.mem_univ q)
  have h1d := fun b : Fin (2 * k) => ex_bump1d (y₀ b) δ hδ_pos hδ_lt4
  let b₁ (b : Fin (2 * k)) := Classical.choose (h1d b)
  let s1d1 (b : Fin (2 * k)) := Classical.choose_spec (h1d b)
  let w₁ (b : Fin (2 * k)) := Classical.choose (s1d1 b)
  let s1d2 (b : Fin (2 * k)) := Classical.choose_spec (s1d1 b)
  let G₁ (b : Fin (2 * k)) := Classical.choose (s1d2 b)
  let h1sp (b : Fin (2 * k)) := Classical.choose_spec (s1d2 b)
  let w : (Fin (2 * k) → ℝ) → ℝ := fun y => ∏ b : Fin (2 * k), w₁ b (y b)
  let gTel (b : Fin (2 * k)) (y : Fin (2 * k) → ℝ) : ℝ :=
    (∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * G₁ b (y b)
  have hprod_w1 : ∀ S : Finset (Fin (2 * k)),
      ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin (2 * k) → ℝ => ∏ c ∈ S, w₁ c (y c)) := fun S =>
    Finset.induction_on S contDiff_const fun c S hc ih => by
      simp_rw [Finset.prod_insert hc]
      exact ((h1sp c).2.1.comp (contDiff_apply ℝ ℝ c)).mul ih
  have hgTel_s : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (gTel b) := fun b =>
    (hprod_w1 _).mul ((h1sp b).2.2.1.comp (contDiff_apply ℝ ℝ b))
  have hgTel_per : ∀ b (y : Fin (2 * k) → ℝ) (z : Fin (2 * k) → ℤ),
      gTel b (y + fun c => (z c : ℝ)) = gTel b y := fun b y z => by
    dsimp only [gTel, Pi.add_apply]
    congr 1
    · exact Finset.prod_congr rfl fun c _ => (h1sp c).2.2.2.2.2.2.1 (y c) (z c)
    · exact (h1sp b).2.2.2.2.2.2.2.1 (y b) (z b)
  have hgTel_pd : ∀ b y, pDeriv b (gTel b) y =
      (∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * (1 - w₁ b (y b)) := fun b y => by
    have hins : HasDerivAt (fun s : ℝ => Function.update y b s) (Pi.single b 1) (y b) :=
      hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.mpr fun c => by
        change HasFDerivAt (fun s : ℝ => Function.update y b s c)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k) => ℝ) c).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single b (1 : ℝ)))) (y b)
        by_cases hc : c = b
        · subst hc
          have hfn : (fun s : ℝ => Function.update y c s c) = id :=
            funext fun s => Function.update_self c s y
          rw [hfn]; exact (hasDerivAt_id (y c)).hasFDerivAt.congr_fderiv (by ext; simp)
        · have hfn : (fun s : ℝ => Function.update y b s c) = fun _ => y c :=
            funext fun s => Function.update_of_ne hc s y
          rw [hfn]; exact (hasDerivAt_const (y b) (y c)).hasFDerivAt.congr_fderiv
            (by ext; simp [hc]))
    have hcomp : HasDerivAt (fun s : ℝ => gTel b (Function.update y b s))
        (pDeriv b (gTel b) y) (y b) := by
      have hfy : HasFDerivAt (gTel b) (fderiv ℝ (gTel b) y) (Function.update y b (y b)) := by
        rw [Function.update_eq_self]; exact ((hgTel_s b).differentiable (by simp) y).hasFDerivAt
      exact hfy.comp_hasDerivAt (y b) hins
    have hfn : (fun s : ℝ => gTel b (Function.update y b s)) =
        fun s => (∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * G₁ b s := by
      ext s; dsimp only [gTel]; rw [Function.update_self]; congr 1
      exact Finset.prod_congr rfl fun c hc => by
        rw [Function.update_of_ne (Finset.mem_filter.mp hc).2.ne]
    have hd2 : HasDerivAt (fun s : ℝ => (∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * G₁ b s)
        ((∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * (1 - w₁ b (y b))) (y b) :=
      ((h1sp b).2.2.2.2.2.2.2.2.2.2 (y b)).const_mul _
    exact hcomp.unique (hfn ▸ hd2)
  have htel : ∀ y : Fin (2 * k) → ℝ, 1 - w y = ∑ b : Fin (2 * k), pDeriv b (gTel b) y :=
    fun y => by
      simp_rw [hgTel_pd]
      have hpref : ∀ m : ℕ, m ≤ 2 * k →
          (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * k) => b.1 < m),
            (∏ c ∈ Finset.univ.filter (· < b), w₁ c (y c)) * (1 - w₁ b (y b))) =
          1 - ∏ c ∈ Finset.univ.filter (fun c : Fin (2 * k) => c.1 < m), w₁ c (y c) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          let bm : Fin (2 * k) := ⟨m, hm⟩
          have hins : Finset.univ.filter (fun b : Fin (2 * k) => b.1 < m + 1) =
              insert bm (Finset.univ.filter (fun b : Fin (2 * k) => b.1 < m)) := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, bm]; omega
          have hnm : bm ∉ Finset.univ.filter (fun b : Fin (2 * k) => b.1 < m) := by simp [bm]
          have hlt_eq : Finset.univ.filter (· < bm) =
              Finset.univ.filter (fun c : Fin (2 * k) => c.1 < m) := by
            ext c; simp [Fin.lt_def, bm]
          rw [hins, Finset.sum_insert hnm, Finset.prod_insert hnm, ih (Nat.le_of_succ_le hm),
            hlt_eq]; ring
      have hall : Finset.univ.filter (fun b : Fin (2 * k) => b.1 < 2 * k) = Finset.univ := by
        ext b; simp
      simpa [hall, w] using (hpref (2 * k) le_rfl).symm
  have hw_s : ContDiff ℝ (⊤ : ℕ∞) w := hprod_w1 Finset.univ
  have hpull_w_int : ∀ i,
      Integrable (pullCh i (fun p => w (projT t p) • cAlt t)) := fun i => by
    have hc : Continuous (pullCh i (fun p => w (projT t p) • cAlt t)) :=
      continuous_iff_continuousAt.mpr fun x => by
        by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
        · have hev : pullCh i (fun p => w (projT t p) • cAlt t) =ᶠ[nhds x]
              fun z => w (F i z) * pullCh i (fun _ => cAlt t) z := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            simp [hpull_def, hz, F]; ring
          exact ((hw_s.continuous.continuousAt.comp
            (hF_s i x (ball_subset_ball (by norm_num) hx)).continuousAt).mul
            (hpull_cont_const i (cAlt t)).1.continuousAt).congr hev.symm
        · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
          have hev0 : pullCh i (fun p => w (projT t p) • cAlt t) =ᶠ[nhds x] 0 := by
            filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
            change pullCh i (fun p => w (projT t p) • cAlt t) z = (0 : ℝ);
              exact hpull_zero i (fun p => w (projT t p) • cAlt t) z (by
              have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
              have := norm_sub_norm_le x z; linarith)
          exact continuousAt_const.congr hev0.symm
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
        by_contra hnb
        have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
        exact hx (hpull_zero i (fun p => w (projT t p) • cAlt t) x (by linarith)))
  have hintW_eq_w : intW (fun _ => cAlt t) =
      intW (fun p => w (projT t p) • cAlt t) := by
    have hsub : intW (fun _ => cAlt t) - intW (fun p => w (projT t p) • cAlt t) =
        ∑ b : Fin (2 * k), intW (fun p => pDeriv b (gTel b) (projT t p) • cAlt t) := by
      simp only [intW, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpd_int : ∀ b, Integrable
          (pullCh i (fun p => pDeriv b (gTel b) (projT t p) • cAlt t)) := fun b => by
        have hc : Continuous (pullCh i (fun p => pDeriv b (gTel b) (projT t p) • cAlt t)) :=
          continuous_iff_continuousAt.mpr fun x => by
            by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
            · have hev : pullCh i (fun p => pDeriv b (gTel b) (projT t p) • cAlt t)
                  =ᶠ[nhds x] fun z =>
                    pDeriv b (gTel b) (F i z) * pullCh i (fun _ => cAlt t) z := by
                filter_upwards [isOpen_ball.mem_nhds hx] with z hz
                simp [hpull_def, hz, F]; ring
              have hpc : Continuous (pDeriv b (gTel b)) :=
                (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).continuous.comp
                  ((hgTel_s b).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
              exact ((hpc.continuousAt.comp
                (hF_s i x (ball_subset_ball (by norm_num) hx)).continuousAt).mul
                (hpull_cont_const i (cAlt t)).1.continuousAt).congr hev.symm
            · have hge : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
              have hev0 : pullCh i (fun p => pDeriv b (gTel b) (projT t p) • cAlt t)
                  =ᶠ[nhds x] 0 := by
                filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
                change pullCh i (fun p =>
                  pDeriv b (gTel b) (projT t p) • cAlt t) z = (0 : ℝ)
                exact hpull_zero i (fun p => pDeriv b (gTel b) (projT t p) • cAlt t) z (by
                  have : ‖x - z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_sub_rev] using hz
                  linarith [norm_sub_norm_le x z])
              exact continuousAt_const.congr hev0.symm
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
            by_contra hnb
            have hgt : (2 : ℝ) < ‖x‖ := by simpa using hnb
            exact hx (hpull_zero i (fun p =>
              pDeriv b (gTel b) (projT t p) • cAlt t) x (by linarith)))
      rw [← MeasureTheory.integral_sub (hpull_cont_const i (cAlt t)).2 (hpull_w_int i),
        ← integral_finsetSum _ fun b _ => hpd_int b]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hpull_def]; split_ifs with hx
      · simp only [AlternatingMap.smul_apply, smul_eq_mul]
        have ht := htel (projT t ((ch i).Φ x))
        calc ρ i (mkT ((ch i).Φ x)) * cAlt t _ -
              ρ i (mkT ((ch i).Φ x)) * (w (projT t ((ch i).Φ x)) * cAlt t _)
            = ρ i (mkT ((ch i).Φ x)) * (1 - w (projT t ((ch i).Φ x))) * cAlt t _ := by
                ring
          _ = ∑ b : Fin (2 * k), ρ i (mkT ((ch i).Φ x)) *
                (pDeriv b (gTel b) (projT t ((ch i).Φ x)) * cAlt t _) := by
                rw [ht, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
      · simp
    rw [sub_eq_zero.mp (hsub.trans (Finset.sum_eq_zero fun b _ =>
      hintW_stokes t b (gTel b) (hgTel_s b) (hgTel_per b)))]
  refine ⟨∑ q : S, sgn q, ?_⟩
  change intW (fun _ => cAlt t) = _; rw [hintW_eq_w, Int.cast_sum]
  have hw_supp : ∀ (i : Fin N) {x : Fin (2 * k) → ℝ},
      x ∈ ball (0 : Fin (2 * k) → ℝ) 2 → w (F i x) ≠ 0 →
      ∃ q : S, mkT ((ch i).Φ x) ∈ Vq q := fun i {x} hx hne => by
    have hall : ∀ b, ∃ zb : ℤ, |F i x b - (zb : ℝ) - y₀ b| < δ := fun b =>
      (h1sp b).2.2.2.2.2.2.2.2.1 _ fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ b) h0)
    let z : Fin (2 * k) → ℤ := fun b => Classical.choose (hall b)
    have hball : (F i x - fun b => (z b : ℝ)) ∈ ball y₀ δrem := by
      rw [mem_ball, dist_eq_norm]
      refine (pi_norm_lt_iff hδrem).mpr fun b =>
        lt_of_lt_of_le (by simpa [z] using Classical.choose_spec (hall b)) hδ_le_rem
    have hnot_rem : mkT (F i x - fun b => (z b : ℝ)) ∉ πT '' Wrem := hbrem hball
    have hmk_eq : mkT (F i x - fun b => (z b : ℝ)) = πT (mkT ((ch i).Φ x)) :=
      mkT_eq.mpr fun b => ⟨-z b, by simp [F, projT]⟩
    rw [hmk_eq] at hnot_rem
    by_contra hno; push Not at hno
    exact hnot_rem ⟨mkT ((ch i).Φ x),
      ⟨(ch i).mem_W x hx, fun h => let ⟨q, hq⟩ := mem_iUnion.mp h; hno q hq⟩, rfl⟩
  have hVq_disj : ∀ q₁ q₂ : S, q₁ ≠ q₂ → Disjoint (Vq q₁) (Vq q₂) := fun q₁ q₂ hne =>
    (hUq_disj q₁.2 q₂.2 (Subtype.coe_injective.ne hne)).mono (hsp q₁).2.2.2.2.1 (hsp q₂).2.2.2.2.1
  let Oi (i : Fin N) (q : S) : Set (Fin (2 * k) → ℝ) :=
    {x ∈ ball (0 : Fin (2 * k) → ℝ) 2 | mkT ((ch i).Φ x) ∈ Vq q}
  have hOi_open : ∀ i q, IsOpen (Oi i q) := fun i q =>
    isOpen_iff_mem_nhds.mpr fun x ⟨hx1, hx2⟩ => by
      have hΦx := (ch i).smooth_Φ x (ball_subset_ball (by norm_num) hx1)
      filter_upwards [isOpen_ball.mem_nhds hx1,
        ((cont_mkT 8).continuousAt.comp hΦx.continuousAt).preimage_mem_nhds
          ((hsp q).2.2.2.1.mem_nhds hx2)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
  have hpart_i : ∀ i : Fin N, (∫ x, pullCh i (fun p => w (projT t p) • cAlt t) x) =
      ∑ q : S, ∫ x in Oi i q, pullCh i (fun p => w (projT t p) • cAlt t) x := fun i => by
    simp_rw [← integral_indicator (hOi_open i _).measurableSet]
    rw [← integral_finsetSum _ fun q _ =>
      (hpull_w_int i).indicator (hOi_open i q).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
    · by_cases hw0 : w (F i x) = 0
      · have hp0 : pullCh i (fun p => w (projT t p) • cAlt t) x = 0 := by
          simp [hpull_def, hx, F, hw0]
        simp [Set.indicator_apply, hp0]
      · obtain ⟨q₀, hq₀⟩ := hw_supp i hx hw0
        dsimp only
        rw [Finset.sum_eq_single q₀ (fun q _ hne => indicator_of_notMem (s := Oi i q)
            (f := pullCh i (fun p => w (projT t p) • cAlt t))
            fun h => Set.disjoint_left.mp (hVq_disj q₀ q hne.symm) hq₀ h.2)
          (fun h => absurd (Finset.mem_univ _) h),
          indicator_of_mem (s := Oi i q₀) ⟨hx, hq₀⟩]
    · have hp0 : pullCh i (fun p => w (projT t p) • cAlt t) x = 0 := by
        rw [hpull_def]; dsimp only; exact if_neg hx
      simp [Set.indicator_apply, hp0]
  dsimp only [intW]; simp_rw [hpart_i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨hsgn, _, _, hVqo, _, _, hWVq, hsub2, hFe, htgt, hsign⟩ := hsp q
  have hcov_q : ∀ i : Fin N, (∫ x in Oi i q, pullCh i (fun p => w (projT t p) • cAlt t) x) =
      ∫ y in (eq_ q).source, ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
          LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap := fun i => by
    let Oq : Set (Fin (2 * k) → ℝ) := {y ∈ (eq_ q).source | mkT ((ch (iq q)).Φ y) ∈ (ch i).U}
    have hOq_open : IsOpen Oq := isOpen_iff_mem_nhds.mpr fun y ⟨hy1, hy2⟩ => by
      have hΦy := (ch (iq q)).smooth_Φ y (ball_subset_ball (by norm_num) (hsub2 hy1))
      filter_upwards [(eq_ q).open_source.mem_nhds hy1,
        ((cont_mkT 8).continuousAt.comp hΦy.continuousAt).preimage_mem_nhds
          ((ch i).open_U.mem_nhds hy2)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    let τ : (Fin (2 * k) → ℝ) → (Fin (2 * k) → ℝ) := fun y => (ch i).inv (mkT ((ch (iq q)).Φ y))
    have hτ_img : τ '' Oq = Oi i q := by
      ext x; constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        obtain ⟨hx1, hx2⟩ := (ch i).right_inv _ ⟨(ch (iq q)).mem_W y (hsub2 hy1), hy2⟩
        have hmem : mkT ((ch (iq q)).Φ y) ∈ W ∩ Vq q := by rw [hWVq]; exact ⟨y, hy1, rfl⟩
        exact ⟨hx1, hx2.symm ▸ hmem.2⟩
      · rintro ⟨hx1, hx2⟩
        have hmem : mkT ((ch i).Φ x) ∈ (fun y =>
          mkT ((ch (iq q)).Φ y)) '' (eq_ q).source :=
          hWVq ▸ ⟨(ch i).mem_W x hx1, hx2⟩
        obtain ⟨y, hy1, hye⟩ := hmem
        have hye' : mkT ((ch (iq q)).Φ y) = mkT ((ch i).Φ x) := hye
        exact ⟨y, ⟨hy1, hye'.symm ▸ (ch i).mem_U x hx1⟩, by
          dsimp only [τ]; rw [hye', (ch i).left_inv x hx1]⟩
    have hτ_inj : InjOn τ Oq := fun y₁ ⟨h1a, h1b⟩ y₂ ⟨h2a, h2b⟩ he => by
      have e1 := ((ch i).right_inv _ ⟨(ch (iq q)).mem_W y₁ (hsub2 h1a), h1b⟩).2
      have e2 := ((ch i).right_inv _ ⟨(ch (iq q)).mem_W y₂ (hsub2 h2a), h2b⟩).2
      have hm : mkT ((ch (iq q)).Φ y₁) = mkT ((ch (iq q)).Φ y₂) :=
        e1.symm.trans ((congrArg (fun z => mkT ((ch i).Φ z)) he).trans e2)
      rw [← (ch (iq q)).left_inv y₁ (hsub2 h1a), hm, (ch (iq q)).left_inv y₂ (hsub2 h2a)]
    rw [← hτ_img, integral_image_eq_integral_abs_det_fderiv_smul volume hOq_open.measurableSet
        (fun y hy => ((subCh_tr (ch (iq q)) (ch i) (hsub2 hy.1) hy.2).2.1.differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt) hτ_inj]
    have hrest : (∫ y in (eq_ q).source, ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
          LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) =
        ∫ y in Oq, ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
          LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap := by
      rw [← integral_indicator (eq_ q).open_source.measurableSet,
        ← integral_indicator hOq_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy1 : y ∈ (eq_ q).source
      · by_cases hy2 : mkT ((ch (iq q)).Φ y) ∈ (ch i).U
        · have hm : y ∈ Oq := ⟨hy1, hy2⟩; simp [hy1, hm]
        · have hnm : y ∉ Oq := fun h => hy2 h.2
          have h0 : ρ i (mkT ((ch (iq q)).Φ y)) = 0 := hρ_zero_not_U i _ hy2
          simp [hy1, hnm, h0]
      · have hnm : y ∉ Oq := fun h => hy1 h.1; simp [hy1, hnm]
    rw [hrest]
    refine setIntegral_congr_fun hOq_open.measurableSet fun y ⟨hy1, hy2⟩ => ?_
    obtain ⟨hτy, _, hchain, hdet_pos⟩ := subCh_tr (ch (iq q)) (ch i) (hsub2 hy1) hy2
    have hτeq : mkT ((ch i).Φ (τ y)) = mkT ((ch (iq q)).Φ y) :=
      ((ch i).right_inv _ ⟨(ch (iq q)).mem_W y (hsub2 hy1), hy2⟩).2
    rw [abs_of_pos hdet_pos, smul_eq_mul]
    rw [hpull_def]; dsimp only; rw [if_pos hτy]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    have hwy : w (F i (τ y)) = w (F (iq q) y) := by
      have hint := mkT_eq.mp hτeq
      dsimp only [w]; refine Finset.prod_congr rfl fun b _ => ?_
      obtain ⟨zb, hzb⟩ := hint (t b)
      have hzb' : (ch i).Φ (τ y) (t b) - (ch (iq q)).Φ y (t b) = (zb : ℝ) := hzb
      rw [show F i (τ y) b = F (iq q) y b + (zb : ℝ) by dsimp only [F, projT]; linarith]
      exact (h1sp b).2.2.2.2.2.2.1 _ _
    have hcd : cAlt t (fun a => fderiv ℝ (ch i).Φ (τ y) (Pi.single a 1)) =
        LinearMap.det (fderiv ℝ (F i) (τ y)).toLinearMap := by
      have hΦd := ((ch i).smooth_Φ (τ y)
        (ball_subset_ball (by norm_num) hτy)).differentiableAt (by simp)
      have hFd := (hF_s i (τ y) (ball_subset_ball (by norm_num) hτy)).differentiableAt (by simp)
      rw [← jacMat_eq_det_fderiv hFd]
      change (Matrix.of fun a b => fderiv ℝ (ch i).Φ (τ y) (Pi.single a 1) (t b)).det = _
      congr 1; ext a b
      exact (DFunLike.congr_fun (((ContinuousLinearMap.proj (R := ℝ) (t b)).hasFDerivAt.comp
        (τ y) hΦd.hasFDerivAt).fderiv) (Pi.single a 1)).symm
    have hFchain : fderiv ℝ (F (iq q)) y =
        (fderiv ℝ (F i) (τ y)).comp (fderiv ℝ τ y) := by
      let prCLM : (Fin 8 → ℝ) →L[ℝ] (Fin (2 * k) → ℝ) :=
        ({ toFun := projT t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin 8 → ℝ) →ₗ[ℝ] (Fin (2 * k) → ℝ)).toContinuousLinearMap
      have h1 : fderiv ℝ (F (iq q)) y = prCLM.comp (fderiv ℝ (ch (iq q)).Φ y) :=
        (prCLM.hasFDerivAt.comp y (((ch (iq q)).smooth_Φ y
          (ball_subset_ball (by norm_num) (hsub2 hy1))).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (F i) (τ y) = prCLM.comp (fderiv ℝ (ch i).Φ (τ y)) :=
        (prCLM.hasFDerivAt.comp (τ y) (((ch i).smooth_Φ (τ y)
          (ball_subset_ball (by norm_num) hτy)).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h1, h2, hchain]; rfl
    have hdet_mul : LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap =
        LinearMap.det (fderiv ℝ (F i) (τ y)).toLinearMap *
          LinearMap.det (fderiv ℝ τ y).toLinearMap := by
      rw [hFchain]; exact LinearMap.det_comp _ _
    change _ * (_ * (w (F i (τ y)) * _)) = _
    rw [hτeq, hwy, hcd, hdet_mul]; ring
  have hbase_int : IntegrableOn
      (fun y => w (F (iq q) y) * |LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap|)
      (eq_ q).source := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume (eq_ q).open_source.measurableSet
      (fun y hy => ((hF_s (iq q) y (ball_subset_ball (by norm_num) (hsub2 hy))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun y₁ h₁ y₂ h₂ he => (eq_ q).injOn h₁ h₂ (by rwa [hFe y₁ h₁, hFe y₂ h₂]))
      (g := w)
    have himg : F (iq q) '' (eq_ q).source = (eq_ q).target := by
      rw [← (eq_ q).image_source_eq_target]; exact image_congr fun y hy => (hFe y hy).symm
    rw [himg, htgt] at hiff
    have hw_on : IntegrableOn w (ball (y₀ + fun b => (zq q b : ℝ)) (δq q)) :=
      hw_s.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
        |>.mono_set Metric.ball_subset_closedBall
    exact (hiff.mp hw_on).congr_fun
      (fun y _ => by simp only [smul_eq_mul]; exact mul_comm _ _)
      (eq_ q).open_source.measurableSet
  have hi_int : ∀ i : Fin N, IntegrableOn (fun y => ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
        LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) (eq_ q).source := fun i => by
    have hmeas : AEStronglyMeasurable (fun y => ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
          LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap)
        (volume.restrict (eq_ q).source) := by
      refine (ContinuousOn.aestronglyMeasurable ?_ (eq_ q).open_source.measurableSet)
      intro y hy
      have hFy := hF_s (iq q) y (ball_subset_ball (by norm_num) (hsub2 hy))
      have hdc : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (F (iq q)) z).toLinearMap) y := by
        have h1 : ContinuousAt (fun z => (jacMat (F (iq q)) z).det) y := by
          simp only [Matrix.det_apply, jacMat, Matrix.of_apply, pDeriv, Units.smul_def,
            zsmul_eq_mul]
          exact tendsto_finsetSum _ fun π _ => continuousAt_const.mul
            (tendsto_finsetProd _ fun b _ =>
              (ContinuousLinearMap.apply ℝ ℝ (Pi.single (π b) 1)).continuous.continuousAt.comp
                (((contDiffAt_pi.mp hFy) b).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt)
        exact h1.congr (by
          filter_upwards [(hFy.of_le (m :=
            (2 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)] with z hz
          exact jacMat_eq_det_fderiv (hz.differentiableAt (by simp)))
      exact (((hρ_pull_smooth i (iq q) y (hsub2 hy)).continuousAt.mul
        (hw_s.continuous.continuousAt.comp hFy.continuousAt)).mul hdc).continuousWithinAt
    refine hbase_int.mono' hmeas
      ((MeasureTheory.ae_restrict_mem (eq_ q).open_source.measurableSet).mono fun y hy => ?_)
    have hρle : ρ i (mkT ((ch (iq q)).Φ y)) ≤ 1 := by
      rw [← hρ_sum_one _ ((ch (iq q)).mem_W y (hsub2 hy))]
      exact Finset.single_le_sum (fun l _ => hρ_nonneg l _) (Finset.mem_univ i)
    have hwnn : 0 ≤ w (F (iq q) y) := Finset.prod_nonneg fun b _ => by
      by_cases h0 : w₁ b (F (iq q) y b) = 0
      · rw [h0]
      · obtain ⟨zb, hzb⟩ := (h1sp b).2.2.2.2.2.2.2.2.1 _ h0
        have hweq : w₁ b (F (iq q) y b) = b₁ b (F (iq q) y b - (zb : ℝ)) :=
          (h1sp b).2.2.2.2.2.2.2.2.2.1 zb _ hzb
        rw [hweq]; exact (h1sp b).2.2.2.1 _
    have hassoc : ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
        LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap =
        ρ i (mkT ((ch (iq q)).Φ y)) *
          (w (F (iq q) y) * LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) := mul_assoc _ _ _
    rw [Real.norm_eq_abs, hassoc, abs_mul, abs_mul,
      abs_of_nonneg (hρ_nonneg i _), abs_of_nonneg hwnn]
    exact mul_le_of_le_one_left (mul_nonneg hwnn (abs_nonneg _)) hρle
  simp_rw [hcov_q]
  rw [← integral_finsetSum _ fun i _ => hi_int i]
  have hsum_eq : (∫ y in (eq_ q).source, ∑ i : Fin N,
      ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
        LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) =
      (sgn q : ℝ) * ∫ y in (eq_ q).source,
        |LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap| • w (F (iq q) y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (eq_ q).open_source.measurableSet fun y hy => ?_
    have h1 : (∑ i : Fin N, ρ i (mkT ((ch (iq q)).Φ y)) * w (F (iq q) y) *
        LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) =
        (∑ i : Fin N, ρ i (mkT ((ch (iq q)).Φ y))) *
          (w (F (iq q) y) * LinearMap.det (fderiv ℝ (F (iq q)) y).toLinearMap) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [h1, hρ_sum_one _ ((ch (iq q)).mem_W y (hsub2 hy)), one_mul, smul_eq_mul]
    conv_lhs => rw [hsign y hy]
    ring
  rw [hsum_eq, ← integral_image_eq_integral_abs_det_fderiv_smul
    volume (eq_ q).open_source.measurableSet
    (fun y hy => ((hF_s (iq q) y (ball_subset_ball (by norm_num) (hsub2 hy))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun y₁ h₁ y₂ h₂ he => (eq_ q).injOn h₁ h₂ (by rwa [hFe y₁ h₁, hFe y₂ h₂])) w]
  have himg : F (iq q) '' (eq_ q).source = ball (y₀ + fun b => (zq q b : ℝ)) (δq q) := by
    rw [← htgt, ← (eq_ q).image_source_eq_target]; exact image_congr fun y hy => (hFe y hy).symm
  rw [himg]
  suffices hball1 : (∫ u in ball (y₀ + fun b => (zq q b : ℝ)) (δq q), w u) = 1 by
    rw [hball1, mul_one]
  have hshift : (∫ u in ball (y₀ + fun b => (zq q b : ℝ)) (δq q), w u) =
      ∫ u in ball y₀ (δq q), w u := by
    have hw_z : ∀ u, w (u + fun b => (zq q b : ℝ)) = w u := fun u =>
      Finset.prod_congr rfl fun b _ => (h1sp b).2.2.2.2.2.2.1 (u b) (zq q b)
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_add_right_eq_self
        (fun u => (ball (y₀ + fun b => (zq q b : ℝ)) (δq q)).indicator w u)
        (fun b => (zq q b : ℝ)),
      ← integral_indicator isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hmem_iff : (u + fun b => (zq q b : ℝ)) ∈
        ball (y₀ + fun b => (zq q b : ℝ)) (δq q) ↔ u ∈ ball y₀ (δq q) := by
      simp only [mem_ball, dist_add_right]
    by_cases hu : u ∈ ball y₀ (δq q)
    · simp [hu, hmem_iff.mpr hu, hw_z u]
    · simp [hu, mt hmem_iff.mp hu]
  have hto_b1 : (∫ u in ball y₀ (δq q), w u) =
      ∫ u : Fin (2 * k) → ℝ, ∏ b : Fin (2 * k), b₁ b (u b) := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ ball y₀ δ
    · rw [indicator_of_mem (ball_subset_ball (hδ_le_q q) hu)]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hb : |u b - y₀ b| < δ :=
        lt_of_le_of_lt (norm_le_pi_norm (u - y₀) b) (by simpa [dist_eq_norm] using hu)
      simpa using (h1sp b).2.2.2.2.2.2.2.2.2.1 0 (u b) (by simpa using hb)
    · have hb0 : (∏ b : Fin (2 * k), b₁ b (u b)) = 0 := by
        have : ¬ ∀ b, |u b - y₀ b| < δ := fun h =>
          hu (by rw [mem_ball, dist_eq_norm]; exact (pi_norm_lt_iff hδ_pos).mpr h)
        push Not at this; obtain ⟨b, hb⟩ := this
        exact Finset.prod_eq_zero (Finset.mem_univ b) ((h1sp b).2.2.2.2.1 _ hb)
      dsimp only; rw [hb0]
      by_cases hu2 : u ∈ ball y₀ (δq q)
      · rw [indicator_of_mem hu2]
        by_contra hne
        refine hu (by
          rw [mem_ball, dist_eq_norm]
          refine (pi_norm_lt_iff hδ_pos).mpr fun b => ?_
          obtain ⟨zb, hzb⟩ := (h1sp b).2.2.2.2.2.2.2.2.1 (u b)
            fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ b) h0)
          have hu2' : ‖u - y₀‖ < δq q := by
            simpa only [mem_ball, dist_eq_norm] using hu2
          have hub : |u b - y₀ b| < 1 / 4 :=
            lt_of_le_of_lt (norm_le_pi_norm (u - y₀) b) (lt_trans hu2' (hsp q).2.2.1)
          have hzb0 : zb = 0 := by
            have hr : |(zb : ℝ)| < 1 := by
              rw [abs_lt] at hzb hub ⊢; constructor <;> linarith
            obtain ⟨hz1, hz2⟩ := abs_lt.mp (show |zb| < 1 by exact_mod_cast hr)
            omega
          simpa [hzb0] using hzb)
      · simp [hu2]
  have hprod1 : (∫ u : Fin (2 * k) → ℝ, ∏ b : Fin (2 * k), b₁ b (u b)) = 1 := by
    have hfub : ∀ m : ℕ, ∀ f : Fin m → ℝ → ℝ, (∀ b, (∫ s : ℝ, f b s) = 1) →
        (∫ u : Fin m → ℝ, ∏ b : Fin m, f b (u b)) = 1 := by
      intro m; induction m with
      | zero =>
        intro _ _
        rw [MeasureTheory.volume_pi, Measure.pi_of_empty]
        simp
      | succ m ih =>
        intro f hf
        let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
        have hmp : MeasurePreserving e0 :=
          (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
        rw [← hmp.integral_comp e0.measurableEmbedding (fun u : Fin (m + 1) → ℝ => ∏ b, f b (u b))]
        have heq : ∀ p : ℝ × (Fin m → ℝ),
            (∏ b : Fin (m + 1), f b (e0 p b)) = f 0 p.1 * ∏ c : Fin m, f c.succ (p.2 c) :=
          fun ⟨s, v⟩ => by
            rw [Fin.prod_univ_succ]
            refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun c _ => rfl)
        change (∫ p : ℝ × (Fin m → ℝ), (∏ b : Fin (m + 1), f b (e0 p b))
          ∂(volume.prod volume)) = 1
        simp_rw [heq]
        rw [integral_prod_mul (f := f 0) (g := fun v : Fin m → ℝ => ∏ c : Fin m, f c.succ (v c)),
          hf 0, one_mul, ih (fun c => f c.succ) (fun c => hf c.succ)]
    refine hfub (2 * k) b₁ fun b => ?_
    rw [← (show (∫ s in Ioo (y₀ b - δ) (y₀ b + δ), b₁ b s) = 1 from ?_)]
    · rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo (y₀ b - δ) (y₀ b + δ)
      · simp [hs]
      · rw [indicator_of_notMem hs]; apply (h1sp b).2.2.2.2.1
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hs; rw [ge_iff_le, le_abs]
        rcases hs with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    · exact (h1sp b).2.2.2.2.2.1
  rw [hshift, hto_b1, hprod1]

private lemma not_sub123 {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (W : Set Tor8) : ¬ IsCompactComplexSubmanifold 4 KM k W := by
  rintro ⟨hk4, hWcomp, hWne, hWchart⟩
  have hchart_all : ∀ q ∈ W, ∃ c : SubCh k W, q ∈ c.U1 := fun q hq => by
    obtain ⟨φ, hqφ, had⟩ := hWchart q hq
    obtain ⟨c, hc0⟩ := ex_subCh hk4 hq hqφ had
    exact ⟨c, hc0 ▸ c.zero_mem_U1⟩
  let chartOf (q : Tor8) (hq : q ∈ W) : SubCh k W := Classical.choose (hchart_all q hq)
  have hmem_chartOf : ∀ (q : Tor8) (hq : q ∈ W), q ∈ (chartOf q hq).U1 :=
    fun q hq => Classical.choose_spec (hchart_all q hq)
  classical
  obtain ⟨S0, hS0_cov⟩ := hWcomp.elim_finite_subcover
    (fun q : W => (chartOf q.1 q.2).U1) (fun q => (chartOf q.1 q.2).open_U1)
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hmem_chartOf q hq⟩)
  have hS0_ne : Nonempty S0 := by
    obtain ⟨q₀, hq₀⟩ := hWne
    obtain ⟨q, hq'⟩ := mem_iUnion.mp (hS0_cov hq₀)
    obtain ⟨hqS, _⟩ := mem_iUnion.mp hq'
    exact ⟨⟨q, hqS⟩⟩
  let N : ℕ := Fintype.card S0
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr hS0_ne
  let eIdx : Fin N ≃ S0 := (Fintype.equivFin S0).symm
  let ch (i : Fin N) : SubCh k W := chartOf (eIdx i).1.1 (eIdx i).1.2
  have hcover : ∀ q ∈ W, ∃ i : Fin N, q ∈ (ch i).U1 := fun q hq => by
    obtain ⟨q', hq1⟩ := mem_iUnion.mp (hS0_cov hq)
    obtain ⟨hq'S, hq'U⟩ := mem_iUnion.mp hq1
    exact ⟨eIdx.symm ⟨q', hq'S⟩, by simpa [ch] using hq'U⟩
  let bmp : ContDiffBump (0 : Fin (2 * k) → ℝ) :=
    { rIn := 1, rOut := 3 / 2, rIn_pos := one_pos, rIn_lt_rOut := by norm_num }
  let β (i : Fin N) (q : Tor8) : ℝ :=
    let _ := Classical.propDecidable (q ∈ (ch i).U)
    if q ∈ (ch i).U then bmp ((ch i).inv q) else 0
  have hβ_nonneg : ∀ i q, 0 ≤ β i q := fun i q => by
    dsimp only [β]; split_ifs <;> [exact bmp.nonneg; exact le_rfl]
  have hβ_sum_pos : ∀ q ∈ W, 0 < ∑ i : Fin N, β i q := fun q hq => by
    obtain ⟨i₀, hi₀⟩ := hcover q hq
    refine Finset.sum_pos' (fun i _ => hβ_nonneg i q) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hiU : q ∈ (ch i₀).U := (ch i₀).U1_sub_U hi₀
    have hb1 : (ch i₀).inv q ∈ ball 0 1 := (ch i₀).inv_U1 q ⟨hq, hi₀⟩
    dsimp only [β]; rw [if_pos hiU, bmp.one_of_mem_closedBall (Metric.ball_subset_closedBall hb1)]
    exact one_pos
  have hβ_pull_smooth : ∀ (i j : Fin N), ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => β i (mkT ((ch j).Φ z))) x := fun i j x hx => by
    have hΦj := (ch j).smooth_Φ x (ball_subset_ball (by norm_num) hx)
    by_cases hU : mkT ((ch j).Φ x) ∈ (ch i).U
    · obtain ⟨_, hτs, _, _⟩ := subCh_tr (ch j) (ch i) hx hU
      have hev : (fun z => β i (mkT ((ch j).Φ z))) =ᶠ[nhds x]
          fun z => bmp ((ch i).inv (mkT ((ch j).Φ z))) := by
        filter_upwards [((cont_mkT 8).continuousAt.comp hΦj.continuousAt)
          |>.preimage_mem_nhds ((ch i).open_U.mem_nhds hU)] with z hz
        have hz' : mkT ((ch j).Φ z) ∈ (ch i).U := hz; dsimp only [β]; exact if_pos hz'
      exact (bmp.contDiff.contDiffAt.comp x hτs).congr_of_eventuallyEq hev
    · let K : Set Tor8 := (fun z => mkT ((ch i).Φ z)) '' closedBall (0 : Fin (2 * k) → ℝ) (3 / 2)
      have hKc : IsClosed K := ((isCompact_closedBall 0 (3 / 2)).image_of_continuousOn
        ((cont_mkT 8).continuousOn.comp
          (fun z hz => ((ch i).smooth_Φ z (by
            rw [mem_ball, dist_zero_right]
            have h1 : ‖z‖ ≤ 3 / 2 := (by
              rw [← dist_zero_right]
              exact mem_closedBall.mp hz); linarith)).continuousAt.continuousWithinAt)
          (fun _ _ => Set.mem_univ _))).isClosed
      have hnotK : mkT ((ch j).Φ x) ∉ K := by
        rintro ⟨w, hw, heq⟩
        exact hU (heq ▸ (ch i).mem_U w (by
            rw [mem_ball, dist_zero_right]
            have h1 : ‖w‖ ≤ 3 / 2 := (by
              rw [← dist_zero_right]
              exact mem_closedBall.mp hw); linarith))
      have hev0 : (fun z => β i (mkT ((ch j).Φ z))) =ᶠ[nhds x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx, ((cont_mkT 8).continuousAt.comp hΦj.continuousAt)
            |>.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hnotK)] with z hz1 hzK
        dsimp only [β]; split_ifs with hzU
        · by_contra hne
          have hlt : ‖(ch i).inv (mkT ((ch j).Φ z))‖ < 3 / 2 := by
            have : (ch i).inv (mkT ((ch j).Φ z)) ∈ Function.support bmp := hne
            rw [bmp.support_eq] at this; simpa using this
          exact hzK ⟨_, mem_closedBall.mpr (by simpa using hlt.le),
            ((ch i).right_inv _ ⟨(ch j).mem_W z hz1, hzU⟩).2⟩
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  let ρ (i : Fin N) (q : Tor8) : ℝ := β i q / ∑ l : Fin N, β l q
  have hρ_nonneg : ∀ i q, 0 ≤ ρ i q := fun i q =>
    div_nonneg (hβ_nonneg i q) (Finset.sum_nonneg fun l _ => hβ_nonneg l q)
  have hρ_sum_one : ∀ q ∈ W, ∑ i : Fin N, ρ i q = 1 := fun q hq => by
    simp only [ρ, ← Finset.sum_div]; exact div_self (hβ_sum_pos q hq).ne'
  have hρ_pull_smooth : ∀ (i j : Fin N), ∀ x ∈ ball (0 : Fin (2 * k) → ℝ) 2,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ρ i (mkT ((ch j).Φ z))) x := fun i j x hx =>
    (hβ_pull_smooth i j x hx).div (ContDiffAt.sum fun l _ => hβ_pull_smooth l j x hx)
      (hβ_sum_pos _ ((ch j).mem_W x hx)).ne'
  have hρ_self_zero : ∀ (i : Fin N) {x : Fin (2 * k) → ℝ},
      x ∈ ball (0 : Fin (2 * k) → ℝ) 2 → (3 / 2 : ℝ) ≤ ‖x‖ →
      ρ i (mkT ((ch i).Φ x)) = 0 := fun i {x} hx hge => by
    have h0 : β i (mkT ((ch i).Φ x)) = 0 := by
      dsimp only [β]; rw [if_pos ((ch i).mem_U x hx), (ch i).left_inv x hx]
      exact bmp.zero_of_le_dist (by simpa using hge)
    simp [ρ, h0]
  let pullCh (i : Fin N) (η : (Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k)))
      (x : Fin (2 * k) → ℝ) : ℝ :=
    let _ := Classical.propDecidable (x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
    if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
      ρ i (mkT ((ch i).Φ x)) * η ((ch i).Φ x) (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1))
    else 0
  let intW (η : (Fin 8 → ℝ) → AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))) : ℝ :=
    ∑ i : Fin N, ∫ x : Fin (2 * k) → ℝ, pullCh i η x
  have hpull_zero : ∀ i η (x : Fin (2 * k) → ℝ), (3 / 2 : ℝ) ≤ ‖x‖ → pullCh i η x = 0 :=
    fun i η x hge => by
      dsimp only [pullCh]; split_ifs with hx
      · rw [hρ_self_zero i hx hge, zero_mul]
      · rfl
  have hpull_cont_const : ∀ (i : Fin N) (η₀ : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k))),
      Continuous (pullCh i (fun _ => η₀)) ∧
      Integrable (pullCh i (fun _ => η₀)) := fun i η₀ => by
    have hc : Continuous (pullCh i (fun _ => η₀)) :=
      continuous_iff_continuousAt.mpr fun x => by
        by_cases hx : x ∈ ball (0 : Fin (2 * k) → ℝ) 2
        · have hev : pullCh i (fun _ => η₀) =ᶠ[nhds x] fun z => ρ i (mkT ((ch i).Φ z)) *
                ∑ t : {t : Fin (2 * k) → Fin 8 // StrictMono t},
                  η₀ (fun a => Pi.single (t.1 a) 1) *
                    cAlt t.1 (fun a => fderiv ℝ (ch i).Φ z (Pi.single a 1)) := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            dsimp only [pullCh]; rw [if_pos hz, ← alt_apply_eq_sum_strictMono]
          have hΦx := (ch i).smooth_Φ x (ball_subset_ball (by norm_num) hx)
          have hfd_c : ∀ (a : Fin (2 * k)) (l : Fin 8),
              ContinuousAt (fun z => fderiv ℝ (ch i).Φ z (Pi.single a 1) l) x := fun a l =>
            ((ContinuousLinearMap.proj (R := ℝ) l).continuous.continuousAt.comp
              ((ContinuousLinearMap.apply ℝ (Fin 8 →
                ℝ) (Pi.single a 1)).continuous.continuousAt.comp
                (hΦx.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt))
          have hdet_c : ∀ t : Fin (2 * k) → Fin 8, ContinuousAt (fun z => cAlt t (fun a =>
                fderiv ℝ (ch i).Φ z (Pi.single a 1))) x :=
            fun t => by
              simp only [cAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.det_apply,
                Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
              exact tendsto_finsetSum _ fun π _ => continuousAt_const.mul
                (tendsto_finsetProd _ fun a _ => hfd_c (π a) (t a))
          exact ((hρ_pull_smooth i i x hx).continuousAt.mul
            (tendsto_finsetSum _ fun t _ => continuousAt_const.mul (hdet_c t.1))).congr hev.symm
        · have hgt : (3 / 2 : ℝ) < ‖x‖ := by
            have : (2 : ℝ) ≤ ‖x‖ := by simpa using hx
            linarith
          have hev0 : pullCh i (fun _ => η₀) =ᶠ[nhds x] 0 := by
            filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with z hz
            change pullCh i (fun _ => η₀) z = (0 : ℝ); exact hpull_zero i (fun _ => η₀) z (by
              have : ‖x - z‖ < ‖x‖ - 3 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hz
              have := norm_sub_norm_le x z; linarith)
          exact continuousAt_const.congr hev0.symm
    refine ⟨hc, hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2))
        fun x hx => by
          by_contra hnb; have hgt : (3 / 2 : ℝ) < ‖x‖ := by simpa using hnb
          exact hx (hpull_zero i (fun _ => η₀) x (by linarith)))⟩
  have hintW_expand : ∀ η₀ : AlternatingMap ℝ (Fin 8 → ℝ) ℝ (Fin (2 * k)),
      intW (fun _ => η₀) = ∑ t : {t : Fin (2 * k) → Fin 8 // StrictMono t},
        η₀ (fun a => Pi.single (t.1 a) 1) * intW (fun _ => cAlt t.1) := fun η₀ => by
    have hp : ∀ i x, pullCh i (fun _ => η₀) x = ∑ t : {t : Fin (2 * k) → Fin 8 // StrictMono t},
          η₀ (fun a => Pi.single (t.1 a) 1) * pullCh i (fun _ => cAlt t.1) x :=
            fun i x => by
      dsimp only [pullCh]; split_ifs with hx
      · rw [alt_apply_eq_sum_strictMono, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp
    simp only [intW, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hp i]
    rw [integral_finsetSum _ fun t _ =>
      (hpull_cont_const i (cAlt t.1)).2.const_mul _]
    exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _
  have hintW_pos : 0 < intW (fun _ => (wirtForm k).compLinearMap pLin) := by
    let ηW := (wirtForm k).compLinearMap pLin
    have hnn : ∀ i x, 0 ≤ pullCh i (fun _ => ηW) x := fun i x => by
      dsimp only [pullCh]; split_ifs with hx
      · obtain ⟨L, hLinj, hL⟩ := (ch i).hol_Φ x hx
        refine mul_nonneg (hρ_nonneg i _) ?_
        have heq : ηW (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1)) =
            wirtForm k (fun a => L (cpxRBas k a)) := by
          change wirtForm k (fun a => pLin (fderiv ℝ (ch i).Φ x (Pi.single a 1))) = _
          simp_rw [hL, realToCpxLin_single]
        rw [heq]; exact (wirt_pos L hLinj).le
      · exact le_rfl
    let i₀ : Fin N := ⟨0, hN_pos⟩
    refine Finset.sum_pos' (fun i _ => MeasureTheory.integral_nonneg (hnn i))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (hnn i₀) (hpull_cont_const i₀ ηW).2]
    have h0pos : 0 < pullCh i₀ (fun _ => ηW) 0 := by
      have h0b : (0 : Fin (2 * k) → ℝ) ∈ ball 0 2 := mem_ball_self (by norm_num)
      dsimp only [pullCh]; rw [if_pos h0b]
      obtain ⟨L, hLinj, hL⟩ := (ch i₀).hol_Φ 0 h0b
      have hρ0 : 0 < ρ i₀ (mkT ((ch i₀).Φ 0)) := by
        refine div_pos ?_ (hβ_sum_pos _ ((ch i₀).mem_W 0 h0b))
        dsimp only [β]; rw [if_pos ((ch i₀).mem_U 0 h0b), (ch i₀).left_inv 0 h0b,
          bmp.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
        exact one_pos
      refine mul_pos hρ0 ?_
      change 0 < wirtForm k (fun a => pLin (fderiv ℝ (ch i₀).Φ 0 (Pi.single a 1)))
      simp_rw [hL, realToCpxLin_single]; exact wirt_pos L hLinj
    exact ((hpull_cont_const i₀ ηW).1.isOpen_support).measure_pos _ ⟨0, h0pos.ne'⟩
  have hintW_pq : ∀ s : Fin (2 * k) → Fin 8,
      (Finset.univ.filter (fun b : Fin (2 * k) => (s b).1 < 4)).card ≠ k →
      intW (fun _ => (pqRe s).compLinearMap pLin) = 0 ∧
      intW (fun _ => (pqIm s).compLinearMap pLin) = 0 := fun s hs => by
    have hpz : ∀ i x, x ∈ ball (0 : Fin (2 * k) → ℝ) 2 →
        pqF s (fun a => pLin (fderiv ℝ (ch i).Φ x (Pi.single a 1))) = 0 := fun i x hx => by
      obtain ⟨L, _, hL⟩ := (ch i).hol_Φ x hx
      simp_rw [hL]; exact pq_van L s hs _
    constructor
    · refine Finset.sum_eq_zero fun i _ => ?_
      convert MeasureTheory.integral_zero (Fin (2 * k) → ℝ) ℝ with x
      dsimp only [pullCh]; split_ifs with hx
      · change _ * (pqF s _).re = 0; rw [hpz i x hx]; simp
      · rfl
    · refine Finset.sum_eq_zero fun i _ => ?_
      convert MeasureTheory.integral_zero (Fin (2 * k) → ℝ) ℝ with x
      dsimp only [pullCh]; split_ifs with hx
      · change _ * (pqF s _).im = 0; rw [hpz i x hx]; simp
      · rfl
  let projT (t : Fin (2 * k) → Fin 8) (p : Fin 8 → ℝ) : Fin (2 * k) → ℝ := fun b => p (t b)
  have hpull_def : ∀ i η x, pullCh i η x =
      (let _ := Classical.propDecidable (x ∈ ball (0 : Fin (2 * k) → ℝ) 2)
       if x ∈ ball (0 : Fin (2 * k) → ℝ) 2 then
         ρ i (mkT ((ch i).Φ x)) * η ((ch i).Φ x) (fun a => fderiv ℝ (ch i).Φ x (Pi.single a 1))
       else 0) := fun _ _ _ => rfl
  have hρ_zero_not_U : ∀ i q, q ∉ (ch i).U → ρ i q = 0 := fun i q hq => by
    simp [ρ, β, hq]
  have hρ_supp_K : ∀ i q, q ∈ W → ρ i q ≠ 0 →
      q ∈ (fun z => mkT ((ch i).Φ z)) '' closedBall (0 : Fin (2 * k) → ℝ) (3 / 2) :=
    fun i q hqW hne => by
      have hqU : q ∈ (ch i).U := by by_contra h; exact hne (hρ_zero_not_U i q h)
      have hbne : bmp ((ch i).inv q) ≠ 0 := fun h => hne (by simp [ρ, β, hqU, h])
      have hlt : ‖(ch i).inv q‖ < 3 / 2 := by
        have hm : (ch i).inv q ∈ Function.support bmp := hbne
        rw [bmp.support_eq] at hm; simpa [mem_ball, dist_zero_right] using hm
      exact ⟨(ch i).inv q, by rw [mem_closedBall, dist_zero_right]; exact hlt.le,
        ((ch i).right_inv q ⟨hqW, hqU⟩).2⟩
  have hintW_stokes : ∀ (t : Fin (2 * k) → Fin 8) (b₀ : Fin (2 * k)) (g : (Fin (2 * k) → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ (y : Fin (2 * k) → ℝ) (z : Fin (2 * k) → ℤ), g (y + fun b => (z b : ℝ)) = g y) →
      intW (fun p => pDeriv b₀ g (projT t p) • cAlt t) = 0 :=
    intW_stokes hk1 W ch ρ hρ_pull_smooth hρ_sum_one hρ_zero_not_U hρ_supp_K
      hρ_self_zero pullCh hpull_def hpull_zero hpull_cont_const
  have hintW_int : ∀ t : Fin (2 * k) → Fin 8, ∃ d : ℤ, intW (fun _ => cAlt t) = (d : ℝ) :=
    intW_int hk1 W hWcomp ch hcover ρ hρ_pull_smooth hρ_nonneg hρ_sum_one
      hρ_zero_not_U pullCh hpull_def hpull_zero hpull_cont_const hintW_stokes
  let wt : {t : Fin (2 * k) → Fin 8 // StrictMono t} → ℚ :=
    fun t => ((Classical.choose (hintW_int t.1) : ℤ) : ℚ)
  have hwt : ∀ t : {t : Fin (2 * k) → Fin 8 // StrictMono t},
      intW (fun _ => cAlt t.1) = (wt t : ℝ) := fun t => by
    simpa [wt] using Classical.choose_spec (hintW_int t.1)
  have hwt0 : wt = 0 := hdg_van hk1 hk3 wt fun s hs => by
    obtain ⟨hre, him⟩ := hintW_pq s hs
    rw [hintW_expand] at hre him
    simp_rw [hwt] at hre him
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← hre]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
      exact mul_comm _ _
    · rw [Complex.im_sum, Complex.zero_im, ← him]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
      exact mul_comm _ _
  have hW0 : intW (fun _ => (wirtForm k).compLinearMap pLin) = 0 := by
    rw [hintW_expand]
    exact Finset.sum_eq_zero fun t _ => by rw [hwt t, hwt0]; simp
  linarith [hintW_pos]

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_370923.main) := by
  intro hmain
  refine not_kiso (hmain 4 Tor8 Tor8 KM KN ex_symp ex_bihol ex_oiso ?_)
  rintro ⟨k, W, hk1, hW, hconj⟩
  have hk4 : k ≤ 4 := hW.1
  by_cases hk3 : k ≤ 3
  · exact not_sub123 hk1 hk3 W hW
  · have hkeq : k = 4 := by omega
    subst hkeq
    exact not_sc4 W hW hconj

end OMA.P_mo_370923

/-- Disproof of the question: a pair of compact Kähler complex `4`-tori over an `S₄` quartic field
is symplectomorphic, biholomorphic, and orientation-preservingly isometric, contains no
positive-dimensional compact complex submanifold biholomorphic to its conjugate, yet admits no
Kähler isomorphism. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370923.main) := OMA.P_mo_370923.disproof_main
