import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 23: Gauge Phase Elimination & Dyadic Whitney Strip Decoupling into Pure Bipartite Product Blocks (`W₁ × W₂`)

Absorbs the global phase `(N : ℂ)^(i(t₂ - t₁))` into unit-norm gauge-rotated vectors `v₁, v₂` and
applies a multi-scale parity-filtered dyadic Whitney decomposition (`idx(s, x) = ⌊2^s x / D⌋₊`)
of the coupled strip `D < t₂ - t₁ ≤ 2 D` on `[0, 4 D]²` down to sub-unit resolution `D / 2^S < 1 / 4`.
On 1-separated `W'`, this decouples the indicator `if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D` into pure
indicator-free bipartite product blocks `W₁ × W₂` (`∀ t₁ ∈ W₁, ∀ t₂ ∈ W₂, D < t₂ - t₁ ≤ 2 D`) with
at most `O(T^(η/4))` logarithmic loss and `800 √D` boundary-matching remainder (`0 sorryAx` in `H1`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional gauge phase absorption and dyadic Whitney strip decoupling reducing the coupled
`D < t₂ - t₁ ≤ 2 D` bilinear form on 1-separated `W' ⊆ [0, 4 D]` to indicator-free bipartite
product blocks `W₁ × W₂`. -/
def H1 : Prop :=
  ∀ (N:ℕ) (D T δ Λ_bip : ℝ) (W' : Finset ℝ) (A : ℝ → ℂ),2 ≤ N → (π/2)*(N:ℝ) ≤ D → D ≤ T → 0 < δ → 0 ≤ Λ_bip → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → (∀ Δ : ℝ,D < Δ → Δ ≤ 2*D → ‖((N:ℝ) : ℂ)*A Δ‖ ≤ 400 * √D) → (∀ (W₁ W₂ : Finset ℝ) (v₁ v₂ : ℝ → ℂ),W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → (∑ r ∈ W₁, ‖v₁ r‖ ^ 2 ≤ 1) → (∑ s ∈ W₂, ‖v₂ s‖ ^ 2 ≤ 1) → (N:ℝ)*(∑ r ∈ W₁, ∑ s ∈ W₂,(star (v₁ r)*v₂ s*A (s-r)).re) ≤ Λ_bip) → ∀ u₁ u₂ : ℝ → ℂ,(∑ t ∈ W', ‖u₁ t‖ ^ 2 ≤ 1) → (∑ t ∈ W', ‖u₂ t‖ ^ 2 ≤ 1) → (∑ r ∈ W', ∑ s ∈ W',(star (u₁ r)*u₂ s*(if D < s-r ∧ s-r ≤ 2*D then ((N:ℝ) : ℂ)*(N:ℂ)^(((s-r : ℝ) : ℂ)*I)*A (s-r) else 0)).re) ≤ (16 / δ + 16)*T ^ δ * Λ_bip+800 * √D


/-- Indicator-free, gauge-reduced bipartite reflected dual Guth–Maynard core on `W₁ × W₂ ⊆ W' × W'`
with `∀ t₁ ∈ W₁, ∀ t₂ ∈ W₂, D < t₂ - t₁ ≤ 2 D`. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₅ t₀ : ℝ,1 ≤ B₅ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₅*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ) (v₁ v₂ : ℝ → ℂ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → (∑ r ∈ W₁, ‖v₁ r‖ ^ 2 ≤ 1) → (∑ s ∈ W₂, ‖v₂ s‖ ^ 2 ≤ 1) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));(N:ℝ)*(∑ r ∈ W₁, ∑ s ∈ W₂,(star (v₁ r)*v₂ s*(∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I))).re) ≤ B₅*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))


lemma mode_sum_pointwise_le
    (hVdC : ∀ (Δ Ω : ℝ), 0 < Δ →
      let w : ℝ → ℝ := fun u => (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)
      ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤
        280 / Real.sqrt Δ)
    (N : ℕ) (D Δ : ℝ) (hN2 : 2 ≤ N) (hLD : (Real.pi / 2) * (N : ℝ) ≤ D) (hDΔ : D < Δ) :
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    ‖((N : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I)‖ ≤ 400 * Real.sqrt D := by
  intro w K_lo K_hi
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hΔPos : 0 < Δ := lt_trans hDPos hDΔ
  have hSqrtDPos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDPos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNPos.le]
  have hSumLe : ‖∑ k ∈ Finset.Icc K_lo K_hi,
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ((w u : ℝ) : ℂ) *
          Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
            Complex.I)‖ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
    calc _ ≤ ∑ k ∈ Finset.Icc K_lo K_hi,
            ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              ((w u : ℝ) : ℂ) *
                Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                  Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc K_lo K_hi, (280 / Real.sqrt D) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have h1 := hVdC Δ (2 * Real.pi * (k : ℝ) * (N : ℝ)) hΔPos
          have h2 : 280 / Real.sqrt Δ ≤ 280 / Real.sqrt D :=
            div_le_div_of_nonneg_left (by norm_num) hSqrtDPos (Real.sqrt_le_sqrt hDΔ.le)
          exact h1.trans h2
      _ = ((Finset.Icc K_lo K_hi).card : ℝ) * (280 / Real.sqrt D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
          have hCardNat : (Finset.Icc K_lo K_hi).card ≤ K_hi := by
            rw [Nat.card_Icc]
            have hKlo1 : 1 ≤ K_lo := by dsimp only [K_lo]; omega
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNat) (by positivity)
  have hKhiLe : (K_hi : ℝ) ≤ 4 * D / (Real.pi * (N : ℝ)) := Nat.floor_le (by positivity)
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (N : ℝ) * _ ≤ (N : ℝ) * ((K_hi : ℝ) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left hSumLe hNPos.le
    _ ≤ (N : ℝ) * ((4 * D / (Real.pi * (N : ℝ))) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKhiLe (by positivity)) hNPos.le
    _ = (1120 / Real.pi) * (D / Real.sqrt D) := by
        field_simp [Real.pi_pos.ne', hNPos.ne', hSqrtDPos.ne']; ring
    _ = (1120 / Real.pi) * Real.sqrt D := by rw [Real.div_sqrt]
    _ ≤ 400 * Real.sqrt D := by
        have hCoeff : 1120 / Real.pi ≤ 400 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        exact mul_le_mul_of_nonneg_right hCoeff hSqrtDPos.le

lemma whitney_combine_le
    (N : ℕ) (T D η B₅ : ℝ) (W' : Finset ℝ)
    (hN2 : 2 ≤ N) (hT1 : 1 ≤ T) (hη : 0 < η) (hB5 : 1 ≤ B₅) (hCard2 : 2 ≤ W'.card) :
    let X' : ℝ := (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)
    (16 / (η / 4) + 16) * T ^ (η / 4) * (B₅ * T ^ (η / 4) * X') + 800 * Real.sqrt D ≤
      ((16 / (η / 4) + 16) * B₅ + 800) * T ^ (η / 2) * X' := by
  intro X'
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hη4 : 0 < η / 4 := by linarith
  have hη2 : 0 < η / 2 := half_pos hη
  have hTpow2 : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT1 hη2.le
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNrpow1 : 1 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
  have hCard1 : (1 : ℝ) ≤ (W'.card : ℝ) := by exact_mod_cast (show 1 ≤ W'.card by omega)
  have hSqrtW1 : 1 ≤ Real.sqrt (W'.card : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCard1
  have hSqrtDLeX' : Real.sqrt D ≤ X' := by
    have h1 : 1 * Real.sqrt D * 1 ≤
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hSqrtW1 (Real.sqrt_nonneg D)
      exact le_trans (mul_le_mul_of_nonneg_right hm1 zero_le_one)
        (mul_le_mul_of_nonneg_left hNrpow1 (by positivity))
    have hNN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hNN2 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNN1 _)
    dsimp only [X']
    linarith
  have hX'NN : 0 ≤ X' := le_trans (Real.sqrt_nonneg D) hSqrtDLeX'
  have hTmul : T ^ (η / 4) * T ^ (η / 4) = T ^ (η / 2) := by
    rw [← Real.rpow_add hTPos]; congr 1; ring
  have hTerm1 : (16 / (η / 4) + 16) * T ^ (η / 4) * (B₅ * T ^ (η / 4) * X') =
      (16 / (η / 4) + 16) * B₅ * T ^ (η / 2) * X' := by
    calc (16 / (η / 4) + 16) * T ^ (η / 4) * (B₅ * T ^ (η / 4) * X')
        = (16 / (η / 4) + 16) * B₅ * (T ^ (η / 4) * T ^ (η / 4)) * X' := by ring
      _ = (16 / (η / 4) + 16) * B₅ * T ^ (η / 2) * X' := by rw [hTmul]
  have hTerm2 : 800 * Real.sqrt D ≤ 800 * T ^ (η / 2) * X' := by
    calc 800 * Real.sqrt D ≤ 800 * X' := mul_le_mul_of_nonneg_left hSqrtDLeX' (by norm_num)
      _ = (800 * 1) * X' := by ring
      _ ≤ (800 * T ^ (η / 2)) * X' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTpow2 (by norm_num)) hX'NN
  linarith [hTerm1, hTerm2]

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hWhitney hBipImp hVdC η hη
  obtain ⟨B₅, T₀, hB5, hT0, hCore⟩ := hBipImp hVdC η hη
  have hη4 : 0 < η / 4 := by linarith
  let B₄ : ℝ := (16 / (η / 4) + 16) * B₅ + 800
  have hB4Ge1 : 1 ≤ B₄ := by
    have hPos : 0 < 16 / (η / 4) := div_pos (by norm_num) hη4
    dsimp only [B₄]; nlinarith
  refine ⟨B₄, T₀, hB4Ge1, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hBip⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  refine ⟨?_, ?_⟩
  · intro u hCard2 hTSparse huUnit
    have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have hB5LeB4 : B₅ ≤ B₄ := by
      have hPos : 0 < 16 / (η / 4) := div_pos (by norm_num) hη4
      dsimp only [B₄]; nlinarith
    have h1 := hDyad u hCard2 hTSparse huUnit
    have hLe : B₅ * T ^ η ≤ B₄ * T ^ η :=
      mul_le_mul_of_nonneg_right hB5LeB4 (Real.rpow_nonneg (by linarith) _)
    exact h1.trans (mul_le_mul_of_nonneg_right hLe hXNN)
  · intro D W' u₁ u₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hu1 hu2
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    let A : ℝ → ℂ := fun Δ =>
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I)
    let Λ_bip : ℝ := B₅ * T ^ (η / 4) *
      ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
    have hΛNN : 0 ≤ Λ_bip := by
      have hTPos : 0 ≤ T ^ (η / 4) := Real.rpow_nonneg (by linarith) _
      have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
        add_nonneg (add_nonneg (Nat.cast_nonneg N)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      exact mul_nonneg (mul_nonneg (by linarith) hTPos) hXNN
    have hStep := hWhitney N D T (η / 4) Λ_bip W' A hN2 hLD hDT hη4 hΛNN hSep' hIn4D
      (fun Δ h1 _h2 => mode_sum_pointwise_le hVdC N D Δ hN2 hLD h1)
      (fun W₁ W₂ v₁ v₂ hSub1 hSub2 hPair hv1 hv2 =>
        hBip D W' W₁ W₂ v₁ v₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D
          hSub1 hSub2 hPair hv1 hv2)
      u₁ u₂ hu1 hu2
    exact hStep.trans (whitney_combine_le N T D η B₅ W' hN2 hT1 hη hB5 hCard2)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
