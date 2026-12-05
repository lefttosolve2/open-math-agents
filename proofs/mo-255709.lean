import OMAStatements.S_mo_255709
import Mathlib

/-!
Each term is `a j = q j • D (σ (e j)) (e j)` by linearity, and its norm is at most
`q j * (‖D‖ * ‖σ‖)` since the basis vectors have norm one. Summability of `q` gives absolute
summability; the identities follow termwise, and continuity of `ℓ` commutes it with the sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255709.main := by
  intro ι U H _ _ _ _ _ e Q q σ D hQ hq hs f a
  have he : ∀ j, ‖e j‖ = 1 := fun j => e.orthonormal.1 j
  have key : ∀ j, a j = q j • D (σ (e j)) (e j) := by
    intro j
    simp only [a, f, map_smul, smul_apply, smul_smul, Real.mul_self_sqrt (hq j)]
  have bound0 : ∀ j, ‖D (σ (e j)) (e j)‖ ≤ ‖D‖ * ‖σ‖ := by
    intro j
    calc ‖D (σ (e j)) (e j)‖ ≤ ‖D (σ (e j))‖ * ‖e j‖ := (D (σ (e j))).le_opNorm (e j)
      _ = ‖D (σ (e j))‖ := by rw [he j, mul_one]
      _ ≤ ‖D‖ * ‖σ (e j)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * (‖σ‖ * ‖e j‖) := mul_le_mul_of_nonneg_left (σ.le_opNorm _) D.opNorm_nonneg
      _ = ‖D‖ * ‖σ‖ := by rw [he j, mul_one]
  have bound : ∀ j, ‖a j‖ ≤ q j * (‖D‖ * ‖σ‖) := by
    intro j
    rw [key j, norm_smul, Real.norm_of_nonneg (hq j)]
    exact mul_le_mul_of_nonneg_left (bound0 j) (hq j)
  have hsn : Summable (fun j => ‖a j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) bound (hs.mul_right _)
  have hsa : Summable a := hsn.of_norm
  refine ⟨hsn, ?_, ?_, ?_⟩
  · congr 1
    exact tsum_congr fun j => by
      rw [key j, hQ j]
      simp only [map_smul, smul_apply]
  · have h1 := norm_tsum_le_tsum_norm hsn
    have h2 : ∑' j, ‖a j‖ ≤ ∑' j, q j * (‖D‖ * ‖σ‖) :=
      hsn.tsum_le_tsum bound (hs.mul_right _)
    rw [tsum_mul_right] at h2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · intro ℓ
    rw [map_smul, smul_eq_mul, ℓ.map_tsum hsa]
    congr 1
    exact tsum_congr fun j => by rw [key j, map_smul, smul_eq_mul]
