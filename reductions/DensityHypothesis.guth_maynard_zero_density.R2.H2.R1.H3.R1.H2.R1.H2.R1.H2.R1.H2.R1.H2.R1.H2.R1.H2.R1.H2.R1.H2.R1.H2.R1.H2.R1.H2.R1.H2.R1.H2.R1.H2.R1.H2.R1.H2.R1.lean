import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 18: Unit-Sphere Scaling, Two-Stream Matryoshka Window Localization, & Dyadic Shift-Octave Decomposition

Decomposes the strictly long-time (`(π / 2) N < T`) super-Nyquist positive-shift cone into
single-scale dyadic shift octaves `D < t₂ - t₁ ≤ 2 D` inside local time windows `W' ⊆ [0, 4 D]`
(`0 sorryAx` in `H1`):
1. **Unit-Sphere Homogeneity Reduction**: normalizes the dyadic `ℓ²` operator norm on `Ioc N (2 * N)`
   to unit vectors `∑_{t ∈ W} ‖u(t)‖² = 1`.
2. **Two-Stream Matryoshka Window Localization**: partitions `[0, T]` into strips `L_m = [2mD, (2m+2)D)`
   paired with overlapping windows `W_m = [2mD, (2m+4)D)` (shifted to `[0, 4 D]`), localizing any
   `(D, 2D]` shift-invariant bilinear kernel from `[0, T]` to `[0, 4 D]` with sharp overlap factor `2`
   and **zero `T / D` energy loss**, shrinking the global height `√T` to the local shift scale `√D`.
3. **Dyadic Shift-Octave Covering**: partitions `((π / 2) N, T]` into `J = ⌊log₂(T / L)⌋ + 1`
   disjoint octaves `(L · 2^j, L · 2^(j+1)]` with `L ≤ L · 2^j ≤ T` and `J ≤ (2 / δ + 1) · T^δ`,
   absorbing the logarithmic octave count cleanly into `T^(η / 2)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional unit-sphere normalization, two-stream `[0, 4D]` Matryoshka window localization,
and dyadic shift-octave decomposition with explicit `T^δ` logarithmic absorption. -/
def H1 : Prop :=
  (∀ (N : ℕ) (W : Finset ℝ) (Λ : ℝ),
    0 ≤ Λ →
    (∀ u : ℝ → ℂ, (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤ Λ) →
    ∀ v : ℝ → ℂ,
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
        Λ * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)) ∧
  (∀ (D T Λ_oct : ℝ) (W : Finset ℝ) (K : ℝ → ℂ),
    0 < D → D ≤ T → 0 ≤ Λ_oct →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
    (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
    (∀ (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
      W'.card ≤ W.card →
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
      (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤ Λ_oct) →
    ∀ v : ℝ → ℂ,
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
        2 * Λ_oct * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)) ∧
  (∀ (L T δ M_bound : ℝ) (W : Finset ℝ) (v : ℝ → ℂ) (K : ℝ → ℂ),
    1 ≤ L → L < T → 0 < δ → 0 ≤ M_bound →
    (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
    (∀ D : ℝ, L ≤ D → D ≤ T →
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (v t₁) * v t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤ M_bound) →
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (v t₁) * v t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re) ≤
      (2 / δ + 1) * T ^ δ * M_bound)

/-- Single-octave (`D < t₂ - t₁ ≤ 2 D`), local-window (`W' ⊆ [0, 4 D]`) super-Nyquist bilinear bound
and unit-sphere dyadic `ℓ²` operator bound in the strictly long-time regime `(π / 2) N < T`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ B₁ T₀ : ℝ, 1 ≤ B₁ ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (Real.pi / 2) * (N : ℝ) < T →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
        (∀ u : ℝ → ℂ,
          (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
          (∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
            B₁ * T ^ η *
              ((N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
                Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ))) ∧
        (∀ (D : ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
          (Real.pi / 2) * (N : ℝ) ≤ D → D ≤ T →
          W'.card ≤ W.card →
          (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
          (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
          (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
          (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
          (∑ t₁ ∈ W', ∑ t₂ ∈ W',
            (star (u₁ t₁) * u₂ t₂ *
              (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
                ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                  ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                    (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
              else 0)).re) ≤
            B₁ * T ^ (η / 2) *
              ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
                Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨hUnitScale, hTwoStream, hDyadic⟩ hLocSpec η hη
  obtain ⟨B₁, T₀, hB1, hT0, hCore⟩ := hLocSpec η hη
  have hη2 : 0 < η / 2 := half_pos hη
  let B₀ : ℝ := 2 * (2 / (η / 2) + 1) * B₁
  have hB0Ge1 : 1 ≤ B₀ := by
    have hFactor : 1 ≤ 2 / (η / 2) + 1 := by linarith [div_pos ( zero_lt_two' ℝ ) hη2]
    dsimp [B₀]
    nlinarith
  refine ⟨B₀, T₀, hB0Ge1, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hUnitDyad, hOctave⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let X : ℝ := (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
    Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ)
  have hXNN : 0 ≤ X := by
    dsimp [X]
    positivity
  let Λ : ℝ := B₀ * T ^ η * X
  have hΛNN : 0 ≤ Λ := by
    dsimp [Λ]
    positivity
  have hB1LeB0 : B₁ ≤ B₀ := by
    have hPos : 0 < 2 / (η / 2) := div_pos (zero_lt_two' ℝ) hη2
    dsimp [B₀]
    nlinarith
  refine ⟨?_, ?_⟩
  · refine hUnitScale N W Λ hΛNN (fun u hu => ?_)
    have h1 := hUnitDyad u hu
    have h2 : B₁ * T ^ η * X ≤ B₀ * T ^ η * X := by
      apply mul_le_mul_of_nonneg_right _ hXNN
      exact mul_le_mul_of_nonneg_right hB1LeB0 (by positivity)
    exact h1.trans h2
  · intro v
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K : ℝ → ℂ := fun Δ =>
      ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
        ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)
    let Λ_base : ℝ := B₁ * T ^ (η / 2) * X
    have hΛbaseNN : 0 ≤ Λ_base := by
      dsimp [Λ_base]
      positivity
    let L : ℝ := (Real.pi / 2) * (N : ℝ)
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hLGe1 : 1 ≤ L := by
      dsimp [L]
      linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hN2R (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    let S : ℝ := ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)
    have hSNN : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hPerOctave : ∀ D : ℝ, L ≤ D → D ≤ T →
        (∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (v t₁) * v t₂ *
            (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then K (t₂ - t₁) else 0)).re) ≤
          2 * Λ_base * S := by
      intro D hLD hDT
      have hDPos : 0 < D := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hLGe1) hLD
      refine hTwoStream D T Λ_base W K hDPos hDT hΛbaseNN hSep hInT (fun W' u₁ u₂ hCard hSep' hIn4D hu1 hu2 => ?_) v
      have h1 := hOctave D W' u₁ u₂ hLD hDT hCard hSep' hIn4D hu1 hu2
      have hSqrtCard : Real.sqrt (W'.card : ℝ) ≤ Real.sqrt (W.card : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hCard)
      have hSqrtD : Real.sqrt D ≤ Real.sqrt T := Real.sqrt_le_sqrt hDT
      have hTerm2 : Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤
          Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hSqrtCard (by positivity)
      have hTerm3 : Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) ≤
          Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hSqrtCard hSqrtD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hXLe : (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
            Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) ≤ X := by
        dsimp [X]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hXLe (by positivity))
    have hSumOct := hDyadic L T (η / 2) (2 * Λ_base * S) W v K hLGe1 hLong hη2 (by positivity) hInT hPerOctave
    have hTpow : T ^ (η / 2) * T ^ (η / 2) = T ^ η := by
      rw [← Real.rpow_add hTPos]
      congr 1
      ring
    have hEq : (2 / (η / 2) + 1) * T ^ (η / 2) * (2 * Λ_base * S) = Λ * S := by
      dsimp [Λ, Λ_base, B₀]
      calc (2 / (η / 2) + 1) * T ^ (η / 2) * (2 * (B₁ * T ^ (η / 2) * X) * S)
          = 2 * (2 / (η / 2) + 1) * B₁ * (T ^ (η / 2) * T ^ (η / 2)) * X * S := by ring
        _ = 2 * (2 / (η / 2) + 1) * B₁ * T ^ η * X * S := by rw [hTpow]
    rw [hEq] at hSumOct
    exact hSumOct

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
