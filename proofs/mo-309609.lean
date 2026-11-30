import OMAStatements.S_mo_309609
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Derivative

-- Problem: Cohen structure theorem with explicit equations (MathOverflow 309609)
-- Credit: @yhay81
-- Hensel's lemma (k[[t]] is (t)-adically complete, hence Henselian at (t)) for Y^2 - w with
-- w = u / u(0): the root 1 mod t is simple since 2 is a unit.

namespace OMA.P309609

theorem sol :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ u : PowerSeries k,
      PowerSeries.constantCoeff u ≠ 0 →
        ∃ v : PowerSeries k, PowerSeries.constantCoeff v = 1 ∧
          u = PowerSeries.C (PowerSeries.constantCoeff u) * v ^ 2 := by
  intro k _ h2 u hu
  set c := PowerSeries.constantCoeff u with hc
  set w : PowerSeries k := PowerSeries.C c⁻¹ * u with hw
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    rw [hw, map_mul, PowerSeries.constantCoeff_C, ← hc, inv_mul_cancel₀ hu]
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let f : Polynomial (PowerSeries k) := Polynomial.X ^ 2 - Polynomial.C w
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C w two_ne_zero
  have h1 : f.eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hw0]
  have h2' : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    apply IsUnit.map
    have : f.derivative.eval 1 = (2 : PowerSeries k) := by
      simp [f]; exact one_add_one_eq_two
    rw [this, PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
    exact h2.isUnit
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian f hmon 1 h1 h2'
  have hsq : a ^ 2 = w := by
    have := ha.eq_zero
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  have ha0 : PowerSeries.constantCoeff a = 1 := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one] at ha1
    exact sub_eq_zero.1 ha1
  refine ⟨a, ha0, ?_⟩
  rw [hsq, hw, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]

end OMA.P309609

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := OMA.P309609.sol
