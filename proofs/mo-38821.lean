import OMAStatements.S_mo_38821
import Mathlib

namespace OMA.P_mo_38821

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open OMA.S_mo_38821

private lemma lintegral_gammaPDF_Ioi_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), gammaPDF a r x = 1 := by
  have hcompl : ∫⁻ x in Iio (0 : ℝ), gammaPDF a r x = 0 :=
    lintegral_gammaPDF_of_nonpos (le_refl 0)
  have h1 : ∫⁻ x in Ici (0 : ℝ), gammaPDF a r x = 1 := by
    have hadd := lintegral_add_compl (gammaPDF a r) (measurableSet_Ici (a := (0 : ℝ))) (μ := volume)
    rw [compl_Ici, hcompl, add_zero, lintegral_gammaPDF_eq_one ha hr] at hadd
    exact hadd
  rw [← h1]
  exact setLIntegral_congr Ioi_ae_eq_Ici

private lemma pointwise_eq {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {n : ℕ}
    (hkn : k < (n : ℝ)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x =
      gammaPDF k r x * gammaPDF ((n : ℝ) - k) x y := by
  have hn : 0 < (n : ℝ) := lt_trans hk hkn
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr hkn
  have hry : 0 < r + y := add_pos hr hy
  rw [rateDensity, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hy.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hGn : Gamma (n : ℝ) ≠ 0 := (Gamma_pos_of_pos hn).ne'
  have hGk : Gamma k ≠ 0 := (Gamma_pos_of_pos hk).ne'
  have hGnk : Gamma ((n : ℝ) - k) ≠ 0 := (Gamma_pos_of_pos hnk).ne'
  have hry_pow : (r + y) ^ (n : ℝ) ≠ 0 := (rpow_pos_of_pos hry _).ne'
  have hexp : exp (-((r + y) * x)) = exp (-(r * x)) * exp (-(x * y)) := by
    rw [← exp_add]
    congr 1
    ring
  have hxpow : x ^ ((n : ℝ) - 1) = x ^ (k - 1) * x ^ ((n : ℝ) - k) := by
    rw [← rpow_add hx]
    congr 1
    ring
  rw [hexp, hxpow]
  field_simp

private lemma measurable_integrand (k r : ℝ) (n : ℕ) :
    Measurable (Function.uncurry fun x y : ℝ =>
      rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x) := by
  have h1 : Measurable (fun p : ℝ × ℝ => rateDensity k r n p.2) := by
    unfold rateDensity
    fun_prop
  have h2 : Measurable (fun p : ℝ × ℝ => gammaPDF (n : ℝ) (r + p.2) p.1) := by
    unfold gammaPDF gammaPDFReal
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.ite (measurableSet_Ici.preimage measurable_fst) ?_ measurable_const
    fun_prop
  exact h1.mul h2

end OMA.P_mo_38821

open MeasureTheory ProbabilityTheory Real Set OMA.S_mo_38821 OMA.P_mo_38821 in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_38821.main := by
  intro k r hk hr _
  dsimp only
  set n : ℕ := ⌊k⌋₊ + 1
  have hkn : k < (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one k
  have hn : 0 < (n : ℝ) := lt_trans hk hkn
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr hkn
  have hpart2 : ∀ x : ℝ, 0 < x →
      (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x) =
        gammaPDF k r x := by
    intro x hx
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun y (hy : 0 < y) => pointwise_eq hk hr hkn hx hy)]
    have hmeas : Measurable (gammaPDF ((n : ℝ) - k) x) :=
      (measurable_gammaPDFReal ((n : ℝ) - k) x).ennreal_ofReal
    rw [lintegral_const_mul _ hmeas]
    rw [lintegral_gammaPDF_Ioi_eq_one hnk hx, mul_one]
  refine ⟨?_, hpart2⟩
  have h1 : (1 : ℝ≥0∞) = ∫⁻ x in Ioi (0 : ℝ), gammaPDF k r x :=
    (lintegral_gammaPDF_Ioi_eq_one hk hr).symm
  rw [h1]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => (hpart2 x hx).symm)]
  rw [lintegral_lintegral_swap (measurable_integrand k r n).aemeasurable]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_).symm
  have hmeas : Measurable (gammaPDF (n : ℝ) (r + y)) :=
    (measurable_gammaPDFReal (n : ℝ) (r + y)).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas]
  rw [lintegral_gammaPDF_Ioi_eq_one hn (add_pos hr hy), mul_one]
