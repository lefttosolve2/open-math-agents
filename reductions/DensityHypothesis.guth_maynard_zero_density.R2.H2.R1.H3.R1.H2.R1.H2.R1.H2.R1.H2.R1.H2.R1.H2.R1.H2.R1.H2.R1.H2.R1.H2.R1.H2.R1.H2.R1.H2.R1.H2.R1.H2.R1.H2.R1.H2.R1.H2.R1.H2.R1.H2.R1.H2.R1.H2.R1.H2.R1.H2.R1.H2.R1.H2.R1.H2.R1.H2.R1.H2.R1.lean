import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 30: Hollow-Triangle (`(t₁, t₂, t₃) ∈ W₁³`) & Decoupled Hollow-Gram Pair-Energy (`‖H₁(t₁, t₂)‖²`) Decomposition

Expands the non-backtracking cubic Schatten-6 norm into:
1. **2-Vertex Off-Diagonal Hollow-Gram Pair Energy** (`t₁ ≠ t₂`, decoupled to the full Hermitian
   Gram kernel `H₁(t₁, t₂) = ∑_{s₂ ∈ W₂} A(t₁, s₂) star(A(t₂, s₂))`),
2. **3-Vertex Strictly Distinct Hollow Triangles** `(t₁, t₂, t₃)` (`t₂ ∈ W₁.erase t₁`,
   `t₃ ∈ (W₁.erase t₁).erase t₂`, so all three time vertices in `W₁` are pairwise distinct), and
3. **3-Vertex Pinched `s₂ = s₃, t₃ = t₂` Collision** (`2 N⁶ ∑_{t₁ ≠ t₂, s₃} ‖A(t₁, s₃)‖² ‖A(t₂, s₃)‖⁴`),
   which is unconditionally bounded and eliminated (`0 sorryAx` in `H1`) by
   `2 |W'|³ (400 √D)⁶ ≤ (600 √|W'| √D N^(1/5))⁶` across all window densities `|W'|`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional decomposition of the hollow cubic Frobenius energy into decoupled Hollow-Gram
pair energy (`t₁ ≠ t₂`) and strictly distinct hollow triangles `(t₁, t₂, t₃) ∈ W₁³`, with complete
Van der Corput elimination of the 3-vertex pinched `s₂ = s₃, t₃ = t₂` collision. -/
def H1 : Prop :=
  ∀ (N:ℕ) (D:ℝ) (W' W₁ W₂ : Finset ℝ) (A : ℝ → ℝ → ℂ),2 ≤ N → 0 ≤ D → W₁ ⊆ W' → W₂ ⊆ W' → (∀ t₁ ∈ W₁, ∀ s ∈ W₂, ‖((N:ℝ) : ℂ)*A t₁ s‖ ≤ 400 * √D) → let Hg : ℝ → ℝ → ℂ := fun t₁ t₂ => ∑ s₂ ∈ W₂,A t₁ s₂*star (A t₂ s₂);let Gh : ℝ → ℝ → ℝ → ℂ := fun s₃ t₁ t₂ => ∑ s₂ ∈ W₂.erase s₃,A t₁ s₂*star (A t₂ s₂);(N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,A t₁ s₂*star (A t₂ s₂)*A t₂ s₃‖ ^ 2) ≤ (600*(√(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6+(2*(N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ‖Hg t₁ t₂‖ ^ 2 * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ 2)+(N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ t₃ ∈ (W₁.erase t₁).erase t₂, ∑ s₃ ∈ W₂,(Gh s₃ t₁ t₂*star (Gh s₃ t₁ t₃)*A t₂ s₃*star (A t₃ s₃)).re))


/-- Guth–Maynard core reduced to decoupled 2-vertex Hollow-Gram pair energy (`I₂`) plus 3-vertex
strictly distinct hollow triangle interference (`I₃`). -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₈ t₀ : ℝ,1 ≤ B₈ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₈*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let S := Icc a₀ a₁;let A := fun (r s : ℝ) => ∑ k ∈ S, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);let Hg : ℝ → ℝ → ℂ := fun r s => ∑ s₂ ∈ W₂,A r s₂*star (A s s₂);let Gh : ℝ → ℝ → ℝ → ℂ := fun s₃ r s => ∑ s₂ ∈ W₂.erase s₃,A r s₂*star (A s s₂);2*(N:ℝ)^6*(∑ r ∈ W₁, ∑ s ∈ W₁.erase r, ‖Hg r s‖ ^ 2 * ∑ s₃ ∈ W₂, ‖A s s₃‖ ^ 2)+(N:ℝ)^6*(∑ r ∈ W₁, ∑ s ∈ W₁.erase r, ∑ t₃ ∈ (W₁.erase r).erase s, ∑ s₃ ∈ W₂,(Gh s₃ r s*star (Gh s₃ r t₃)*A s s₃*star (A t₃ s₃)).re) ≤ (B₈*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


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

lemma triangle_combine_pow6_le
    (N : ℕ) (T D η B₈ : ℝ) (W' : Finset ℝ)
    (hT1 : 1 ≤ T) (hη : 0 < η) (hB8 : 1 ≤ B₈) :
    let X' : ℝ := (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)
    (600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) +
      (B₈ * T ^ (η / 4) * X') ^ (6 : ℕ) ≤
    ((B₈ + 600) * T ^ (η / 4) * X') ^ (6 : ℕ) := by
  intro X'
  have hη4 : 0 < η / 4 := by linarith
  have hTpow : 1 ≤ T ^ (η / 4) := Real.one_le_rpow hT1 hη4.le
  have hNN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNN2 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNN1 _)
  have hNN3 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNN1 _)
  have h3LeX' : Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) ≤ X' := by
    dsimp only [X']; linarith
  have hX'NN : 0 ≤ X' := le_trans hNN3 h3LeX'
  have hBase1 : 600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ≤
      600 * T ^ (η / 4) * X' := by
    have h600 : (600 : ℝ) ≤ 600 * T ^ (η / 4) := by linarith
    calc 600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
        ≤ (600 * T ^ (η / 4)) *
            (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right h600 hNN3
      _ ≤ (600 * T ^ (η / 4)) * X' :=
          mul_le_mul_of_nonneg_left h3LeX' (by positivity)
  have hPow1 : (600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) ≤
      (600 * T ^ (η / 4) * X') ^ (6 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hBase1 6
  have hAddPow : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ (6 : ℕ) + v ^ (6 : ℕ) ≤ (u + v) ^ (6 : ℕ) := by
    intro u v hu hv
    have hExpand : (u + v) ^ (6 : ℕ) - (u ^ (6 : ℕ) + v ^ (6 : ℕ)) =
        6 * u ^ (5 : ℕ) * v + 15 * u ^ (4 : ℕ) * v ^ (2 : ℕ) +
        20 * u ^ (3 : ℕ) * v ^ (3 : ℕ) + 15 * u ^ (2 : ℕ) * v ^ (4 : ℕ) +
        6 * u * v ^ (5 : ℕ) := by ring
    have hRemNN : 0 ≤ 6 * u ^ (5 : ℕ) * v + 15 * u ^ (4 : ℕ) * v ^ (2 : ℕ) +
        20 * u ^ (3 : ℕ) * v ^ (3 : ℕ) + 15 * u ^ (2 : ℕ) * v ^ (4 : ℕ) +
        6 * u * v ^ (5 : ℕ) := by positivity
    linarith
  have hTNN : 0 ≤ T ^ (η / 4) := Real.rpow_nonneg (by linarith) _
  have haNN : 0 ≤ 600 * T ^ (η / 4) * X' := mul_nonneg (mul_nonneg (by norm_num) hTNN) hX'NN
  have hbNN : 0 ≤ B₈ * T ^ (η / 4) * X' := mul_nonneg (mul_nonneg (by linarith) hTNN) hX'NN
  have hBinom := hAddPow _ _ haNN hbNN
  have hABEq : 600 * T ^ (η / 4) * X' + B₈ * T ^ (η / 4) * X' =
      (B₈ + 600) * T ^ (η / 4) * X' := by ring
  rw [hABEq] at hBinom
  exact (add_le_add hPow1 (le_refl _)).trans hBinom

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hTriSplit hTriImp hVdC η hη
  obtain ⟨B₈, T₀, hB8, hT0, hCore⟩ := hTriImp hVdC η hη
  let B₇ : ℝ := B₈ + 600
  have hB7Ge1 : 1 ≤ B₇ := by dsimp only [B₇]; linarith
  refine ⟨B₇, T₀, hB7Ge1, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hTri⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  refine ⟨?_, ?_⟩
  · intro u hCard2 hTSparse huUnit
    have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have hLe : B₈ * T ^ η ≤ B₇ * T ^ η :=
      mul_le_mul_of_nonneg_right (by dsimp only [B₇]; linarith) (Real.rpow_nonneg (by linarith) _)
    exact (hDyad u hCard2 hTSparse huUnit).trans (mul_le_mul_of_nonneg_right hLe hXNN)
  · intro D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
    have hTriBnd :=
      hTri D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
    have hDNN : 0 ≤ D := le_trans (by positivity) hLD
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    let A : ℝ → ℝ → ℂ := fun t₁ t₂ =>
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp ((((t₂ - t₁) * Real.log u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
    have hStep := hTriSplit N D W' W₁ W₂ A hN2 hDNN hSub1 hSub2
      (fun t₁ ht₁ s hs => mode_sum_pointwise_le hVdC N D (s - t₁) hN2 hLD (hPair t₁ ht₁ s hs).1)
    exact (hStep.trans (add_le_add (le_refl _) hTriBnd)).trans
      (triangle_combine_pow6_le N T D η B₈ W' hT1 hη hB8)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
