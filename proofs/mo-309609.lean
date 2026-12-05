import OMAStatements.S_mo_309609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  have hw : PowerSeries.constantCoeff
      (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hu]
  have hf : (Polynomial.X ^ 2 -
      Polynomial.C (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) :
        Polynomial (PowerSeries k)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have h1 : (Polynomial.X ^ 2 -
      Polynomial.C (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) :
        Polynomial (PowerSeries k)).eval 1 ∈
        (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) := by
    have e : (Polynomial.X ^ 2 -
        Polynomial.C (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) :
          Polynomial (PowerSeries k)).eval 1 =
        1 - PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u := by
      simp
    rw [e, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, hw, map_one, sub_self]
  have h2u : IsUnit (2 : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have e : PowerSeries.constantCoeff (2 : PowerSeries k) = 2 := map_ofNat _ 2
    rw [e]
    exact IsUnit.mk0 2 h2
  have h3 : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k))
      ((Polynomial.derivative (Polynomial.X ^ 2 -
        Polynomial.C (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) :
          Polynomial (PowerSeries k))).eval 1)) := by
    have e : (Polynomial.derivative (Polynomial.X ^ 2 -
        Polynomial.C (PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u) :
          Polynomial (PowerSeries k))).eval 1 = 2 := by
      simp
      norm_num
    rw [e]
    exact h2u.map _
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian
    (R := PowerSeries k) (I := Ideal.span {PowerSeries.X}) _ hf 1 h1 h3
  have ha' : a ^ 2 = PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u := by
    have h := ha
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at ha1
  refine ⟨a, ha1, ?_⟩
  rw [ha', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
