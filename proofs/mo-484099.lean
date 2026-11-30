import OMAStatements.S_mo_484099
import Mathlib

open MeasureTheory ProbabilityTheory

instance OMA.mo484099_prob (n : ℕ) : IsProbabilityMeasure (OMA.S_mo_484099.gauss n) := by
  unfold OMA.S_mo_484099.gauss
  infer_instance

theorem OMA.mo484099_coord (n : ℕ) (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => z i) (OMA.S_mo_484099.gauss n) :=
  integrable_eval ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl)

theorem OMA.mo484099_id (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => z) (OMA.S_mo_484099.gauss n) :=
  integrable_pi_iff.mpr (fun i => OMA.mo484099_coord n i)

theorem OMA.mo484099_mean (n : ℕ) (i : Fin n) :
    ∫ z : Fin n → ℝ, z i ∂(OMA.S_mo_484099.gauss n) = 0 := by
  unfold OMA.S_mo_484099.gauss
  rw [integral_eval, integral_id_gaussianReal]

theorem OMA.mo484099_lower (n : ℕ) (x : Fin n → ℝ) :
    ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n) := by
  have hint : Integrable (fun z : Fin n → ℝ => x + z) (OMA.S_mo_484099.gauss n) :=
    (integrable_const x).add (OMA.mo484099_id n)
  have h0 : 0 ≤ ∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n) :=
    integral_nonneg (fun z => norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg h0]
  intro i
  have hci : Integrable (fun z : Fin n → ℝ => x i + z i) (OMA.S_mo_484099.gauss n) :=
    (integrable_const (x i)).add (OMA.mo484099_coord n i)
  have e1 : ∫ z : Fin n → ℝ, (x i + z i) ∂(OMA.S_mo_484099.gauss n) = x i := by
    rw [integral_add (integrable_const _) (OMA.mo484099_coord n i), OMA.mo484099_mean,
      integral_const]
    simp
  calc ‖x i‖ = |∫ z : Fin n → ℝ, (x i + z i) ∂(OMA.S_mo_484099.gauss n)| := by
        rw [e1, Real.norm_eq_abs]
    _ ≤ ∫ z : Fin n → ℝ, |x i + z i| ∂(OMA.S_mo_484099.gauss n) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n) := by
        apply integral_mono hci.abs hint.norm
        intro z
        have := norm_le_pi_norm (x + z) i
        simpa [Real.norm_eq_abs] using this

theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  have hz : Integrable (fun z : Fin n → ℝ => ‖z‖) (OMA.S_mo_484099.gauss n) :=
    (OMA.mo484099_id n).norm
  have hxz : Integrable (fun z : Fin n → ℝ => ‖x + z‖) (OMA.S_mo_484099.gauss n) :=
    ((integrable_const x).add (OMA.mo484099_id n)).norm
  have hF : OMA.S_mo_484099.F n x =
      (∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n)) - ∫ z, ‖z‖ ∂(OMA.S_mo_484099.gauss n) := by
    unfold OMA.S_mo_484099.F
    exact integral_sub hxz hz
  have hlow := OMA.mo484099_lower n x
  have hup : OMA.S_mo_484099.F n x ≤ ‖x‖ := by
    unfold OMA.S_mo_484099.F
    calc ∫ z, (‖x + z‖ - ‖z‖) ∂(OMA.S_mo_484099.gauss n)
        ≤ ∫ _z : Fin n → ℝ, ‖x‖ ∂(OMA.S_mo_484099.gauss n) := by
          apply integral_mono (hxz.sub hz) (integrable_const _)
          intro z
          have := norm_add_le x z
          show ‖x + z‖ - ‖z‖ ≤ ‖x‖
          linarith
      _ = ‖x‖ := by
          rw [integral_const]
          simp
  refine ⟨?_, hup⟩
  rw [hF]
  linarith
