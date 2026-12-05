import OMAStatements.S_mo_309609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  set c := PowerSeries.constantCoeff u
  set w : PowerSeries k := PowerSeries.C c⁻¹ * u with hw
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    simp [w, c, inv_mul_cancel₀ hu]
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have memI : ∀ φ : PowerSeries k, φ ∈ I ↔ PowerSeries.constantCoeff φ = 0 := by
    intro φ; rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let f : Polynomial (PowerSeries k) := Polynomial.X ^ 2 - Polynomial.C w
  have hf : f.Monic := by
    unfold f; exact Polynomial.monic_X_pow_sub_C w (by norm_num)
  have he : f.eval 1 ∈ I := by
    rw [memI]; simp [f, hw0]
  have hd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    apply IsUnit.map
    have : f.derivative.eval 1 = PowerSeries.C (2 : k) := by
      simp [f]; rw [map_ofNat]; norm_num
    rw [this, PowerSeries.isUnit_iff_constantCoeff]
    simpa using h2
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (I := I) f hf 1 he hd
  refine ⟨a, ?_, ?_⟩
  · rw [memI, map_sub, map_one, sub_eq_zero] at ha1; exact ha1
  · have : a ^ 2 = w := by
      have := ha; simp [f, Polynomial.IsRoot, sub_eq_zero] at this; exact this
    rw [this, hw, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
