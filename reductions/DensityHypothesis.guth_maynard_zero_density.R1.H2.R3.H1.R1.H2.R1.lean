import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
import Mathlib

/-!
# Huxley (1972) Subinterval Partition & Halász-to-Sixth-Power Large-Values Bridge

Reduces Huxley's dyadic-band zero-density theorem
`DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H1.R1.H2` (`4 / 5 ≤ q < 1`,
exponent `3(1 - q) / (3q - 1) + δ`) to:
* `H1` (`0 sorryAx`): Universal Huxley subinterval subdivision & exponent-balance theorem:
  1. Whenever a finite set `W ⊆ [0, 4T]` satisfies a local Halász–Montgomery inequality
     `|W_loc| · V² ≤ B_diag + |W_loc| · T₀^{1/2} · B_off` on every subinterval `[a, a + T₀]`
     (`T₀ > 0`), choosing `T₀ = (V² / (2 B_off))²` yields the global sixth-power inequality
     `|W| ≤ 2 B_diag / V² + 32 T · B_diag · B_off² / V⁶`.
  2. At Huxley's critical length `L = T^{1 / (3q - 1)}` (`4 / 5 ≤ q < 1`), both endpoint
     regimes match `3(1 - q) / (3q - 1)` identically:
     `(L^{3/2})^{2 - 2q} = T^{3(1 - q) / (3q - 1)}` and
     `T · L^{4 - 6q} = T^{3(1 - q) / (3q - 1)}`.
* `H2`: Analytic Huxley zero-detection & local Halász–reflection bridge on `[4 / 5, 1)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Universal Huxley subinterval subdivision theorem (deriving `V⁻² + T · V⁻⁶` from local
Halász–Montgomery bounds) plus exact Huxley critical-scale exponent balance. -/
def H1 : Prop :=
  (∀ (W : Finset ℝ) (T V B_diag B_off : ℝ),
    0 < T → 0 < V → 0 ≤ B_diag → 0 < B_off →
    (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) →
    (∀ (a T₀ : ℝ), 0 < T₀ →
      let W_loc := W.filter (fun x => a ≤ x ∧ x ≤ a + T₀)
      (W_loc.card : ℝ) * V ^ (2 : ℕ) ≤
        B_diag + (W_loc.card : ℝ) * Real.sqrt T₀ * B_off) →
    (W.card : ℝ) ≤
      2 * B_diag / V ^ (2 : ℕ) +
        32 * T * B_diag * B_off ^ (2 : ℕ) / V ^ (6 : ℕ)) ∧
  (∀ (q T : ℝ), 4 / 5 ≤ q → q < 1 → 0 < T →
    let L : ℝ := T ^ (1 / (3 * q - 1))
    (L ^ (3 / 2 : ℝ)) ^ (2 - 2 * q) = T ^ (3 * (1 - q) / (3 * q - 1)) ∧
      T * L ^ (4 - 6 * q) = T ^ (3 * (1 - q) / (3 * q - 1)))

/-- Analytic Huxley zero-detection & reflection decomposition on `[q, 1] × (2^k, 2^(k+1)]`
(`4 / 5 ≤ q < 1`) producing local Halász subinterval parameters at critical scale `L`. -/
def H2 : Prop :=
  ∀ q : ℚ, 4 / 5 ≤ q → q < 1 → ∀ η : ℝ, 0 < η →
    ∃ C_det C_H : ℝ, 0 < C_det ∧ 0 < C_H ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      let T : ℝ := (2 : ℝ) ^ k
      let qR : ℝ := (q : ℝ)
      let L : ℝ := T ^ (1 / (3 * qR - 1))
      ∃ (W : Finset ℝ) (M V B_diag B_off : ℝ),
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) ∧
        L ≤ M ∧ M ≤ L ^ (3 / 2 : ℝ) ∧
        0 < V ∧ 0 ≤ B_diag ∧ 0 < B_off ∧
        2 * B_diag / V ^ (2 : ℕ) ≤ C_H * T ^ η * M ^ (2 - 2 * qR) ∧
        32 * T * B_diag * B_off ^ (2 : ℕ) / V ^ (6 : ℕ) ≤
          C_H * T ^ η * (T * M ^ (4 - 6 * qR)) ∧
        (∀ (a T₀ : ℝ), 0 < T₀ →
          let W_loc := W.filter (fun x => a ≤ x ∧ x ≤ a + T₀)
          (W_loc.card : ℝ) * V ^ (2 : ℕ) ≤
            B_diag + (W_loc.card : ℝ) * Real.sqrt T₀ * B_off) ∧
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | qR ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
          C_det * T ^ η * (L ^ (3 / 2 : ℝ)) ^ (2 - 2 * qR) +
            C_det * T ^ η * (W.card : ℝ)

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨hSubdiv, hExpBal⟩ hAnalytic q hq45 hq1 δ hδ
  let qR : ℝ := (q : ℝ)
  have hq45R : (4 / 5 : ℝ) ≤ qR := by simpa [qR] using (Rat.cast_le (K := ℝ)).mpr hq45
  have hq1R : qR < 1 := by simpa [qR] using (Rat.cast_lt (K := ℝ)).mpr hq1
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C_det, C_H, hCdet, hCH, K₀, hK₀⟩ := hAnalytic q hq45 hq1 η hη
  refine ⟨C_det + 2 * C_det * C_H, by positivity, K₀, ?_⟩
  intro k hk
  let T : ℝ := (2 : ℝ) ^ k
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let L : ℝ := T ^ (1 / (3 * qR - 1))
  have hLPos : 0 < L := by dsimp [L]; positivity
  obtain ⟨hBalHi, hBalLo⟩ := hExpBal qR T hq45R hq1R hTPos
  obtain ⟨W, M, V, B_diag, B_off, hWRange, hLM, hML32, hV, hBdiag, hBoff,
    hTerm1, hTerm2, hLoc, hCount⟩ := hK₀ k hk
  have hWCardLe := hSubdiv W T V B_diag B_off hTPos hV hBdiag hBoff hWRange hLoc
  have hMPos : 0 < M := lt_of_lt_of_le hLPos hLM
  have hM2q : M ^ (2 - 2 * qR) ≤ T ^ (3 * (1 - qR) / (3 * qR - 1)) := by
    calc
      M ^ (2 - 2 * qR) ≤ (L ^ (3 / 2 : ℝ)) ^ (2 - 2 * qR) :=
        Real.rpow_le_rpow hMPos.le hML32 (by linarith)
      _ = T ^ (3 * (1 - qR) / (3 * qR - 1)) := hBalHi
  have hM46q : T * M ^ (4 - 6 * qR) ≤ T ^ (3 * (1 - qR) / (3 * qR - 1)) := by
    have hPow : M ^ (4 - 6 * qR) ≤ L ^ (4 - 6 * qR) :=
      Real.rpow_le_rpow_of_nonpos hLPos hLM (by linarith)
    calc
      T * M ^ (4 - 6 * qR) ≤ T * L ^ (4 - 6 * qR) :=
        mul_le_mul_of_nonneg_left hPow hTPos.le
      _ = T ^ (3 * (1 - qR) / (3 * qR - 1)) := hBalLo
  let huxExp : ℝ := 3 * (1 - qR) / (3 * qR - 1)
  have hWGrowth : (W.card : ℝ) ≤ 2 * C_H * T ^ η * T ^ huxExp := by
    calc
      (W.card : ℝ)
        ≤ 2 * B_diag / V ^ (2 : ℕ) +
            32 * T * B_diag * B_off ^ (2 : ℕ) / V ^ (6 : ℕ) := hWCardLe
      _ ≤ C_H * T ^ η * M ^ (2 - 2 * qR) + C_H * T ^ η * (T * M ^ (4 - 6 * qR)) :=
          add_le_add hTerm1 hTerm2
      _ ≤ C_H * T ^ η * T ^ huxExp + C_H * T ^ η * T ^ huxExp :=
          add_le_add (mul_le_mul_of_nonneg_left hM2q (by positivity))
            (mul_le_mul_of_nonneg_left hM46q (by positivity))
      _ = 2 * C_H * T ^ η * T ^ huxExp := by ring
  have hEta1 : T ^ η * T ^ huxExp ≤ T ^ (huxExp + δ) := by
    rw [← Real.rpow_add hTPos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [η]; linarith)
  have hEta2 : T ^ η * (T ^ η * T ^ huxExp) = T ^ (huxExp + δ) := by
    rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
    congr 1; dsimp [η]; ring
  calc
    (Complex.zeroCountOn riemannZeta
        {z : ℂ | qR ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ)
      ≤ C_det * T ^ η * (L ^ (3 / 2 : ℝ)) ^ (2 - 2 * qR) +
          C_det * T ^ η * (W.card : ℝ) := hCount
    _ ≤ C_det * (T ^ η * T ^ huxExp) +
          C_det * T ^ η * (2 * C_H * T ^ η * T ^ huxExp) := by
        rw [hBalHi]
        refine add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left hWGrowth (by positivity))
    _ = C_det * (T ^ η * T ^ huxExp) +
          2 * C_det * C_H * (T ^ η * (T ^ η * T ^ huxExp)) := by ring
    _ ≤ C_det * T ^ (huxExp + δ) + 2 * C_det * C_H * T ^ (huxExp + δ) := by
        rw [hEta2]
        exact add_le_add (mul_le_mul_of_nonneg_left hEta1 hCdet.le) le_rfl
    _ = (C_det + 2 * C_det * C_H) * T ^ (huxExp + δ) := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1_H2_R1
