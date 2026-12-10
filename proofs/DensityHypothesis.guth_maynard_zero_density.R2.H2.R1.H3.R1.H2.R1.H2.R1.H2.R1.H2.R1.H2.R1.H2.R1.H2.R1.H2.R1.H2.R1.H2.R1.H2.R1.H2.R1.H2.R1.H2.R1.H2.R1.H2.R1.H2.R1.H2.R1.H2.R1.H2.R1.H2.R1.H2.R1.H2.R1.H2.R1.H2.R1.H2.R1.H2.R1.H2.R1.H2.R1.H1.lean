import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Layer 30 (`H1`): Hollow-Triangle & Decoupled Hollow-Gram Pair-Energy Decomposition

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` (`0 sorryAx`) by expanding the squared norm over `t₂, t₃ ∈ W₁.erase t₁` into
the diagonal pair energy (`t₃ = t₂`) plus pairwise distinct hollow triangles (`t₃ ≠ t₂`), decoupling
`G_hol(s₃, t₁, t₂) = H_gram(t₁, t₂) - A(t₁, s₃) star(A(t₂, s₃))` via `‖u - v‖² ≤ 2 ‖u‖² + 2 ‖v‖²`,
and bounding the 3-vertex pinched `s₂ = s₃, t₃ = t₂` collision by
`2 |W'|³ (400 √D)⁶ ≤ (600 √|W'| √D N^(1/5))⁶`.
-/

open Complex Finset MeasureTheory
open scoped BigOperators

private lemma complex_norm_sub_sq_le_two (u v : ℂ) :
    ‖u - v‖ ^ (2 : ℕ) ≤ 2 * ‖u‖ ^ (2 : ℕ) + 2 * ‖v‖ ^ (2 : ℕ) := by
  calc ‖u - v‖ ^ (2 : ℕ) ≤ (‖u‖ + ‖v‖) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    _ ≤ 2 * ‖u‖ ^ (2 : ℕ) + 2 * ‖v‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sq_sum_diag_offdiag
    (S : Finset ℝ) (f : ℝ → ℂ) :
    ‖∑ x ∈ S, f x‖ ^ (2 : ℕ) =
      (∑ x ∈ S, ‖f x‖ ^ (2 : ℕ)) +
        ∑ x ∈ S, ∑ y ∈ S.erase x, (f x * star (f y)).re := by
  have hRe : ‖∑ x ∈ S, f x‖ ^ (2 : ℕ) = ((∑ x ∈ S, f x) * star (∑ y ∈ S, f y)).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hRe, star_sum, Finset.sum_mul]
  have hExpand : (∑ x ∈ S, f x * ∑ y ∈ S, star (f y)).re =
      ∑ x ∈ S, ∑ y ∈ S, (f x * star (f y)).re := by
    simp_rw [Finset.mul_sum, Complex.re_sum]
  rw [hExpand]
  have hSplitEach : ∀ x ∈ S,
      (∑ y ∈ S, (f x * star (f y)).re) =
        ‖f x‖ ^ (2 : ℕ) + ∑ y ∈ S.erase x, (f x * star (f y)).re := by
    intro x hx
    rw [← Finset.add_sum_erase S (fun y => (f x * star (f y)).re) hx]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [Finset.sum_congr rfl hSplitEach, Finset.sum_add_distrib]

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N D W' W₁ W₂ A hN2 hDNN hSub1 hSub2 hPt H_gram G_hol
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCard1 : (W₁.card : ℝ) ≤ (W'.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub1
  have hCard2 : (W₂.card : ℝ) ≤ (W'.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub2
  have hInnerSwap : ∀ t₁ s₃ : ℝ,
      (∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) =
      ∑ t₂ ∈ W₁.erase t₁, G_hol s₃ t₁ t₂ * A t₂ s₃ := by
    intro t₁ s₃
    have hComm :
        (∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) =
        ∑ t₂ ∈ W₁.erase t₁, ∑ s₂ ∈ W₂.erase s₃, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃ :=
      Finset.sum_comm
    rw [hComm]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    dsimp only [G_hol]
    rw [Finset.sum_mul]
  have hLHS_Expand :
      (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂,
        ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,
          A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ)) =
      (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
        ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) +
      (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ t₃ ∈ (W₁.erase t₁).erase t₂, ∑ s₃ ∈ W₂,
        (G_hol s₃ t₁ t₂ * star (G_hol s₃ t₁ t₃) * A t₂ s₃ * star (A t₃ s₃)).re) := by
    have hStep1 : ∀ t₁ ∈ W₁,
        (∑ s₃ ∈ W₂,
          ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,
            A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ)) =
        (∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ t₂ ∈ W₁.erase t₁, ∑ t₃ ∈ (W₁.erase t₁).erase t₂, ∑ s₃ ∈ W₂,
          (G_hol s₃ t₁ t₂ * star (G_hol s₃ t₁ t₃) * A t₂ s₃ * star (A t₃ s₃)).re) := by
      intro t₁ _ht₁
      have hPerS3 : ∀ s₃ ∈ W₂,
          ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,
            A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ) =
          (∑ t₂ ∈ W₁.erase t₁, ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) +
          (∑ t₂ ∈ W₁.erase t₁, ∑ t₃ ∈ (W₁.erase t₁).erase t₂,
            (G_hol s₃ t₁ t₂ * star (G_hol s₃ t₁ t₃) * A t₂ s₃ * star (A t₃ s₃)).re) := by
        intro s₃ _hs₃
        rw [hInnerSwap t₁ s₃, norm_sq_sum_diag_offdiag (W₁.erase t₁) (fun t₂ => G_hol s₃ t₁ t₂ * A t₂ s₃)]
        congr 1
        · refine Finset.sum_congr rfl (fun t₂ _ => ?_)
          rw [norm_mul, mul_pow]
        · refine Finset.sum_congr rfl (fun t₂ _ => Finset.sum_congr rfl (fun t₃ _ => ?_))
          rw [star_mul]
          congr 1
          ring
      rw [Finset.sum_congr rfl hPerS3, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t₂ _ => ?_)
        exact Finset.sum_comm
    rw [Finset.sum_congr rfl hStep1, Finset.sum_add_distrib]
  rw [hLHS_Expand, mul_add]
  have hDiagSplit :
      (N : ℝ) ^ (6 : ℕ) *
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) ≤
      2 * (N : ℝ) ^ (6 : ℕ) *
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁,
          ‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
      2 * (N : ℝ) ^ (6 : ℕ) *
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
    have hRaw :
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) ≤
        2 * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁,
          ‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        2 * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
      have hEach : ∀ t₁ ∈ W₁, ∀ t₂ ∈ W₁.erase t₁,
          (∑ s₃ ∈ W₂, ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ)) ≤
          2 * (‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
          2 * (∑ s₃ ∈ W₂, ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
        intro t₁ _ht₁ t₂ _ht₂
        have hPerS : ∀ s₃ ∈ W₂,
            ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ) ≤
            (2 * ‖H_gram t₁ t₂‖ ^ (2 : ℕ)) * ‖A t₂ s₃‖ ^ (2 : ℕ) +
            2 * (‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
          intro s₃ hs₃
          have hSubEq : G_hol s₃ t₁ t₂ = H_gram t₁ t₂ - A t₁ s₃ * star (A t₂ s₃) := by
            dsimp only [G_hol, H_gram]
            have hAdd := Finset.add_sum_erase W₂ (fun s₂ => A t₁ s₂ * star (A t₂ s₂)) hs₃
            exact eq_sub_of_add_eq' hAdd
          rw [hSubEq]
          have h2 := complex_norm_sub_sq_le_two (H_gram t₁ t₂) (A t₁ s₃ * star (A t₂ s₃))
          have hMul := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖A t₂ s₃‖)
          have hR :
              (2 * ‖H_gram t₁ t₂‖ ^ (2 : ℕ) + 2 * ‖A t₁ s₃ * star (A t₂ s₃)‖ ^ (2 : ℕ)) *
                ‖A t₂ s₃‖ ^ (2 : ℕ) =
              (2 * ‖H_gram t₁ t₂‖ ^ (2 : ℕ)) * ‖A t₂ s₃‖ ^ (2 : ℕ) +
                2 * (‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
            rw [norm_mul, norm_star]
            ring
          rwa [hR] at hMul
        calc (∑ s₃ ∈ W₂, ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ))
            ≤ ∑ s₃ ∈ W₂, ((2 * ‖H_gram t₁ t₂‖ ^ (2 : ℕ)) * ‖A t₂ s₃‖ ^ (2 : ℕ) +
                2 * (‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ))) :=
              Finset.sum_le_sum hPerS
          _ = 2 * (‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
              2 * (∑ s₃ ∈ W₂, ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
      calc (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
              ‖G_hol s₃ t₁ t₂‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (2 : ℕ))
          ≤ ∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁,
              (2 * (‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
                2 * (∑ s₃ ∈ W₂, ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ))) :=
            Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => hEach t₁ ht₁ t₂ ht₂))
        _ = 2 * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁,
              ‖H_gram t₁ t₂‖ ^ (2 : ℕ) * ∑ s₃ ∈ W₂, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
            2 * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
              ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hMulN := mul_le_mul_of_nonneg_left hRaw (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (6 : ℕ))
    linarith
  have hPinchedKill :
      2 * (N : ℝ) ^ (6 : ℕ) *
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) ≤
      (600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) := by
    have hPushN :
        (N : ℝ) ^ (6 : ℕ) *
          (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
            ‖A t₁ s₃‖ ^ (2 : ℕ) * ‖A t₂ s₃‖ ^ (4 : ℕ)) =
        ∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) * ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t₁ _ => Finset.sum_congr rfl (fun t₂ _ =>
        Finset.sum_congr rfl (fun s₃ _ => ?_)))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNPos.le]
      ring
    have hEachBnd : ∀ t₁ ∈ W₁, ∀ t₂ ∈ W₁.erase t₁, ∀ s₃ ∈ W₂,
        ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) * ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ) ≤
          (400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ) := by
      intro t₁ ht₁ t₂ ht₂ s₃ hs₃
      have ht₂' : t₂ ∈ W₁ := Finset.mem_of_mem_erase ht₂
      have h1 := hPt t₁ ht₁ s₃ hs₃
      have h2 := hPt t₂ ht₂' s₃ hs₃
      have hSq1 : ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) ≤ (400 * Real.sqrt D) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hPow2 : ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ) ≤ (400 * Real.sqrt D) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) h2 4
      have hProd := mul_le_mul hSq1 hPow2 (by positivity) (by positivity)
      have hSqrtEq : (400 * Real.sqrt D) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (4 : ℕ) =
          (400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ) := by
        calc (400 * Real.sqrt D) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (4 : ℕ)
            = (400 : ℝ) ^ (6 : ℕ) * (Real.sqrt D ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
          _ = (400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ) := by rw [Real.sq_sqrt hDNN]
      rwa [hSqrtEq] at hProd
    have hTripleSum :
        (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
          ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) * ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ)) ≤
        (W'.card : ℝ) ^ (3 : ℕ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)) := by
      calc (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
              ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) * ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ))
          ≤ ∑ t₁ ∈ W₁, ∑ _t₂ ∈ W₁.erase t₁, ∑ _s₃ ∈ W₂,
              ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)) :=
            Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ =>
              Finset.sum_le_sum (fun s₃ hs₃ => hEachBnd t₁ ht₁ t₂ ht₂ s₃ hs₃)))
        _ ≤ ∑ _t₁ ∈ W₁, ((W'.card : ℝ) * ((W'.card : ℝ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)))) := by
            refine Finset.sum_le_sum (fun t₁ _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
            have hEraseLe : ((W₁.erase t₁).card : ℝ) ≤ (W'.card : ℝ) := by
              have h1 : (W₁.erase t₁).card ≤ W₁.card := Finset.card_erase_le
              exact (by exact_mod_cast h1 : ((W₁.erase t₁).card : ℝ) ≤ (W₁.card : ℝ)).trans hCard1
            exact mul_le_mul hEraseLe
              (mul_le_mul_of_nonneg_right hCard2 (by positivity))
              (by positivity) (by positivity)
        _ = (W₁.card : ℝ) * ((W'.card : ℝ) * ((W'.card : ℝ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W'.card : ℝ) * ((W'.card : ℝ) * ((W'.card : ℝ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)))) :=
            mul_le_mul_of_nonneg_right hCard1 (by positivity)
        _ = (W'.card : ℝ) ^ (3 : ℕ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)) := by ring
    have hN15 : (1 : ℝ) ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) :=
      one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    have hRHSEq :
        (600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) =
        (600 : ℝ) ^ (6 : ℕ) * (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) *
          ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) := by
      calc (600 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ)
          = (600 : ℝ) ^ (6 : ℕ) * (Real.sqrt (W'.card : ℝ) ^ (2 : ℕ)) ^ (3 : ℕ) *
              (Real.sqrt D ^ (2 : ℕ)) ^ (3 : ℕ) * ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) := by ring
        _ = (600 : ℝ) ^ (6 : ℕ) * (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) *
              ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hDNN]
    rw [mul_assoc, hPushN, hRHSEq]
    have hCoeff : (2 : ℝ) * (400 : ℝ) ^ (6 : ℕ) ≤ (600 : ℝ) ^ (6 : ℕ) := by norm_num
    calc 2 * (∑ t₁ ∈ W₁, ∑ t₂ ∈ W₁.erase t₁, ∑ s₃ ∈ W₂,
            ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) * ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (4 : ℕ))
        ≤ 2 * ((W'.card : ℝ) ^ (3 : ℕ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ))) :=
          mul_le_mul_of_nonneg_left hTripleSum zero_le_two
      _ = (2 * (400 : ℝ) ^ (6 : ℕ)) * ((W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) := by ring
      _ ≤ (600 : ℝ) ^ (6 : ℕ) * ((W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ = ((600 : ℝ) ^ (6 : ℕ) * (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) * 1 := by ring
      _ ≤ ((600 : ℝ) ^ (6 : ℕ) * (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) *
            ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) :=
          mul_le_mul_of_nonneg_left hN15 (by positivity)
  linarith
