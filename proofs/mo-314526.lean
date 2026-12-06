import OMAStatements.S_mo_314526
import Mathlib

/-!
# Proof of mo-314526: Tightness and uniform lower mass from second and fourth moments

Given `v ≤ E[Y_n^2] ≤ C` and `E[Y_n^4] ≤ D`, Markov's inequality on `Y_n^2` yields tightness,
while splitting `E[Y_n^2]` over `A = {|Y_n| ≥ √(v/2)}` and `Aᶜ` and applying the AM-GM bound
`Y_n^2 ≤ Y_n^4 / (2c) + c / 2` on `A` gives `μ.real A ≥ v^2 / (4(D + 1))`.
-/

namespace OMA.P_mo_314526

open MeasureTheory

theorem main_proof : type_of% @OMA.S_mo_314526.main := by
  intro Ω _ μ _ X v C D hX hv hC hD mean Y hmoms
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n => by
    dsimp [Y]
    refine (Finset.measurable_sum (Finset.range (n + 1)) fun (i : ℕ) _ =>
      (hX ((i : ℤ) + 1)).sub_const mean).div_const _
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨Real.sqrt (C / ε) + 1, by positivity, fun n => ?_⟩
    have hR0 : 0 < Real.sqrt (C / ε) + 1 := by positivity
    let R : ℝ := Real.sqrt (C / ε) + 1
    have hR_sq : C / ε < R ^ 2 := by
      have hle : Real.sqrt (C / ε) < R := by dsimp [R]; linarith
      have hsq : Real.sqrt (C / ε) ^ 2 < R ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (C / ε)]) hle
      rwa [Real.sq_sqrt (div_nonneg hC hε.le)] at hsq
    have hset : {ω | R ≤ |Y n ω|} ⊆ {ω | R ^ 2 ≤ Y n ω ^ 2} := by
      intro ω hω
      calc R ^ 2 ≤ |Y n ω| ^ 2 := pow_le_pow_left₀ hR0.le hω 2
        _ = Y n ω ^ 2 := sq_abs _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all μ fun ω => sq_nonneg (Y n ω)) (hmoms n).1 (R ^ 2)
    have hmeas_le : μ.real {ω | R ≤ |Y n ω|} ≤ μ.real {ω | R ^ 2 ≤ Y n ω ^ 2} :=
      measureReal_mono hset
    have hmul_le : R ^ 2 * μ.real {ω | R ≤ |Y n ω|} ≤ C := by
      calc R ^ 2 * μ.real {ω | R ≤ |Y n ω|}
          ≤ R ^ 2 * μ.real {ω | R ^ 2 ≤ Y n ω ^ 2} :=
            mul_le_mul_of_nonneg_left hmeas_le (sq_nonneg R)
        _ ≤ ∫ ω, Y n ω ^ 2 ∂μ := hmarkov
        _ ≤ C := (hmoms n).2.2.2.1
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
    have hCE : C ≤ ε * R ^ 2 := by
      calc C = ε * (C / ε) := by field_simp [hε.ne']
        _ ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left hR_sq.le hε.le
    nlinarith
  · let r : ℝ := Real.sqrt (v / 2)
    let D1 : ℝ := D + 1
    let c : ℝ := 2 * D1 / v
    let δ : ℝ := v / (2 * c)
    have hD1_pos : 0 < D1 := by dsimp [D1]; linarith
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    refine ⟨r, δ, hr_pos, hδ_pos, fun n => ?_⟩
    have hr_sq : r ^ 2 = v / 2 := Real.sq_sqrt (by linarith)
    let A : Set Ω := {ω | r ≤ |Y n ω|}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const (hY_meas n).abs
    have h2_int := (hmoms n).1
    have h4_int := (hmoms n).2.1
    have hsplit : (∫ ω, Y n ω ^ 2 ∂μ) = (∫ ω in A, Y n ω ^ 2 ∂μ) + (∫ ω in Aᶜ, Y n ω ^ 2 ∂μ) :=
      (integral_add_compl hA_meas h2_int).symm
    have hcompl_le : (∫ ω in Aᶜ, Y n ω ^ 2 ∂μ) ≤ v / 2 := by
      have hpt : ∀ᵐ ω ∂(μ.restrict Aᶜ), Y n ω ^ 2 ≤ v / 2 := by
        rw [ae_restrict_iff' hA_meas.compl]
        filter_upwards with ω hω
        have hlt : |Y n ω| < r := lt_of_not_ge hω
        calc Y n ω ^ 2 = |Y n ω| ^ 2 := (sq_abs _).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
          _ = v / 2 := hr_sq
      calc (∫ ω in Aᶜ, Y n ω ^ 2 ∂μ)
          ≤ ∫ _ in Aᶜ, (v / 2 : ℝ) ∂μ :=
            integral_mono_ae (h2_int.integrableOn) (integrableOn_const) hpt
        _ = (v / 2) * μ.real Aᶜ := by simp [mul_comm]
        _ ≤ (v / 2) * 1 := mul_le_mul_of_nonneg_left
            (by simp) (by linarith)
        _ = v / 2 := mul_one _
    have hA_le : (∫ ω in A, Y n ω ^ 2 ∂μ) ≤ v / 4 + (c / 2) * μ.real A := by
      have hpt : ∀ ω : Ω, Y n ω ^ 2 ≤ (1 / (2 * c)) * Y n ω ^ 4 + (c / 2) := fun ω => by
        have hsq : 0 ≤ (Y n ω ^ 2 - c) ^ 2 := sq_nonneg _
        have h2c : 0 < 2 * c := by positivity
        have hlin : (2 * c) * Y n ω ^ 2 ≤ Y n ω ^ 4 + c ^ 2 := by nlinarith
        calc Y n ω ^ 2 = ((2 * c) * Y n ω ^ 2) / (2 * c) := by field_simp [h2c.ne']
          _ ≤ (Y n ω ^ 4 + c ^ 2) / (2 * c) := div_le_div_of_nonneg_right hlin h2c.le
          _ = (1 / (2 * c)) * Y n ω ^ 4 + (c / 2) := by field_simp [hc_pos.ne']
      have hmono : (∫ ω in A, Y n ω ^ 2 ∂μ) ≤
          ∫ ω in A, ((1 / (2 * c)) * Y n ω ^ 4 + (c / 2)) ∂μ :=
        integral_mono (h2_int.integrableOn)
          ((h4_int.integrableOn.const_mul _).add integrableOn_const) hpt
      have hsplit_rhs : (∫ ω in A, ((1 / (2 * c)) * Y n ω ^ 4 + (c / 2)) ∂μ) =
          (1 / (2 * c)) * (∫ ω in A, Y n ω ^ 4 ∂μ) + (c / 2) * μ.real A := by
        rw [integral_add (h4_int.integrableOn.const_mul _) integrableOn_const,
          integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
      have h4_le : (∫ ω in A, Y n ω ^ 4 ∂μ) ≤ D1 := by
        calc (∫ ω in A, Y n ω ^ 4 ∂μ)
            ≤ ∫ ω, Y n ω ^ 4 ∂μ := setIntegral_le_integral h4_int (ae_of_all μ fun ω => by positivity)
          _ ≤ D := (hmoms n).2.2.2.2
          _ ≤ D1 := by dsimp [D1]; linarith
      have hconst_eq : (1 / (2 * c)) * D1 = v / 4 := by
        dsimp [c]
        field_simp [hv.ne', hD1_pos.ne']
        ring
      calc (∫ ω in A, Y n ω ^ 2 ∂μ)
          ≤ (1 / (2 * c)) * (∫ ω in A, Y n ω ^ 4 ∂μ) + (c / 2) * μ.real A :=
            hsplit_rhs ▸ hmono
        _ ≤ (1 / (2 * c)) * D1 + (c / 2) * μ.real A := by
            gcongr
        _ = v / 4 + (c / 2) * μ.real A := by rw [hconst_eq]
    have hv_le : v ≤ (v / 4 + (c / 2) * μ.real A) + v / 2 := by
      calc v ≤ ∫ ω, Y n ω ^ 2 ∂μ := (hmoms n).2.2.1
        _ = (∫ ω in A, Y n ω ^ 2 ∂μ) + (∫ ω in Aᶜ, Y n ω ^ 2 ∂μ) := hsplit
        _ ≤ (v / 4 + (c / 2) * μ.real A) + v / 2 := add_le_add hA_le hcompl_le
    have hmul : v / 4 ≤ (c / 2) * μ.real A := by linarith
    have hδ_eq : δ * (c / 2) = v / 4 := by
      dsimp [δ]
      field_simp [hc_pos.ne']
      ring
    nlinarith

end OMA.P_mo_314526

theorem OMA.solution : type_of% @OMA.S_mo_314526.main := OMA.P_mo_314526.main_proof
