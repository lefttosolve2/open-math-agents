import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of the Two-Level Discrete Oscillatory Summation-by-Parts Pincher

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Proves the exact single-level discrete integrating-factor identity
   `∑_{k < K} f_k (z_{k+1} - z_k) = f_{K-1} z_K - f_0 z_0 - ∑_{k < K-1} (f_{k+1} - f_k) z_{k+1}`.
2. Applies it first to `f_k = W_k q_k` on `range M` and a second time to
   `f_k = (W_{k+1} q_{k+1} - W_k q_k) q_{k+1}` on `range (M - 1)`.
3. Applies the exact discrete first and second Leibniz identities to bound all boundary and
   interior difference terms.
-/

open Finset
open scoped BigOperators

private lemma discrete_ibp_diff (f z : ℕ → ℂ) :
    ∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, f k * (z (k + 1) - z k)) =
        f (K - 1) * z K - f 0 * z 0 -
          ∑ k ∈ Finset.range (K - 1), (f (k + 1) - f k) * z (k + 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty]
    ring
  | succ m hm ih =>
    have hSub : m + 1 - 1 = m := by omega
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hSub, Finset.sum_range_succ (f := fun k => f k * (z (k + 1) - z k)) m, ih]
    conv_rhs =>
      rw [hm1, Finset.sum_range_succ (f := fun k => (f (k + 1) - f k) * z (k + 1)) (m - 1)]
    rw [← hm1]
    ring

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M W z q E_W B_W D₁W D₂W B_q D₁q D₂q hM2
    _hEW _hBW _hD₁W _hD₂W hBq hD₁q _hD₂q
    hzNorm hzStep hW0 hWM1 hWBnd hWD1 hWD2 hqBnd hqD1 hqD2
  -- First-level decomposition
  let F : ℕ → ℂ := fun k => W k * q k
  let G : ℕ → ℂ := fun k => F (k + 1) - F k
  have hStep1Eq : (∑ k ∈ Finset.range M, W k * z k) =
      ∑ k ∈ Finset.range M, F k * (z (k + 1) - z k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkLt : k < M := Finset.mem_range.mp hk
    dsimp [F]
    rw [mul_assoc, ← hzStep k hkLt]
  have hIBP1 := discrete_ibp_diff F z M (by omega)
  -- Second-level decomposition on `∑_{k < M - 1} G k * z (k + 1)`
  let H : ℕ → ℂ := fun k => G k * q (k + 1)
  have hStep2Eq : (∑ k ∈ Finset.range (M - 1), G k * z (k + 1)) =
      ∑ k ∈ Finset.range (M - 1), H k * (z (k + 2) - z (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1Lt : k + 1 < M := by have := Finset.mem_range.mp hk; omega
    dsimp [H]
    rw [mul_assoc, ← hzStep (k + 1) hk1Lt]
  have hIBP2 := discrete_ibp_diff H (fun k => z (k + 1)) (M - 1) (by omega)
  have hSubM1 : M - 1 - 1 = M - 2 := by omega
  have hAddM1 : M - 1 + 1 = M := by omega
  rw [hSubM1, hAddM1] at hIBP2
  -- Combine `hIBP1` and `hIBP2`
  have hFullId :
      (∑ k ∈ Finset.range M, W k * z k) =
        (F (M - 1) * z M - F 0 * z 0) -
          (H (M - 2) * z M - H 0 * z 1) +
          ∑ k ∈ Finset.range (M - 2), (H (k + 1) - H k) * z (k + 2) := by
    rw [hStep1Eq, hIBP1]
    change F (M - 1) * z M - F 0 * z 0 - (∑ k ∈ Finset.range (M - 1), G k * z (k + 1)) = _
    rw [hStep2Eq, hIBP2]
    ring
  -- Bound `‖G k‖ ≤ D₁W * B_q + B_W * D₁q` for all `k < M - 1`
  have hGBnd : ∀ k < M - 1, ‖G k‖ ≤ D₁W * B_q + B_W * D₁q := by
    intro k hk
    have hLeib1 : G k = (W (k + 1) - W k) * q (k + 1) + W k * (q (k + 1) - q k) := by
      dsimp [G, F]; ring
    rw [hLeib1]
    have t1 : ‖(W (k + 1) - W k) * q (k + 1)‖ ≤ D₁W * B_q := by
      rw [norm_mul]
      exact mul_le_mul (hWD1 k hk) (hqBnd (k + 1) (by omega)) (norm_nonneg _) (by linarith)
    have t2 : ‖W k * (q (k + 1) - q k)‖ ≤ B_W * D₁q := by
      rw [norm_mul]
      exact mul_le_mul (hWBnd k (by omega)) (hqD1 k hk) (norm_nonneg _) (by linarith)
    exact (norm_add_le _ _).trans (add_le_add t1 t2)
  -- Bound `‖G (k + 1) - G k‖ ≤ D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q` for all `k < M - 2`
  have hGDiffBnd : ∀ k < M - 2,
      ‖G (k + 1) - G k‖ ≤ D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q := by
    intro k hk
    have hLeib2 : G (k + 1) - G k =
        (W (k + 2) - 2 * W (k + 1) + W k) * q (k + 2) +
          2 * (W (k + 1) - W k) * (q (k + 2) - q (k + 1)) +
          W k * (q (k + 2) - 2 * q (k + 1) + q k) := by
      dsimp [G, F]; ring
    rw [hLeib2]
    have s1 : ‖(W (k + 2) - 2 * W (k + 1) + W k) * q (k + 2)‖ ≤ D₂W * B_q := by
      rw [norm_mul]
      exact mul_le_mul (hWD2 k hk) (hqBnd (k + 2) (by omega)) (norm_nonneg _) (by linarith)
    have s2 : ‖2 * (W (k + 1) - W k) * (q (k + 2) - q (k + 1))‖ ≤ 2 * D₁W * D₁q := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hProd : ‖W (k + 1) - W k‖ * ‖q (k + 2) - q (k + 1)‖ ≤ D₁W * D₁q :=
        mul_le_mul (hWD1 k (by omega)) (hqD1 (k + 1) (by omega)) (norm_nonneg _) (by linarith)
      linarith
    have s3 : ‖W k * (q (k + 2) - 2 * q (k + 1) + q k)‖ ≤ B_W * D₂q := by
      rw [norm_mul]
      exact mul_le_mul (hWBnd k (by omega)) (hqD2 k hk) (norm_nonneg _) (by linarith)
    have hTri1 := norm_add_le
      ((W (k + 2) - 2 * W (k + 1) + W k) * q (k + 2) +
        2 * (W (k + 1) - W k) * (q (k + 2) - q (k + 1)))
      (W k * (q (k + 2) - 2 * q (k + 1) + q k))
    have hTri2 := norm_add_le
      ((W (k + 2) - 2 * W (k + 1) + W k) * q (k + 2))
      (2 * (W (k + 1) - W k) * (q (k + 2) - q (k + 1)))
    linarith
  -- Bound each interior term `‖(H (k + 1) - H k) * z (k + 2)‖` for `k < M - 2`
  have hHDiffBnd : ∀ k ∈ Finset.range (M - 2),
      ‖(H (k + 1) - H k) * z (k + 2)‖ ≤
        (D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q +
          (D₁W * B_q + B_W * D₁q) * D₁q := by
    intro k hk
    have hkLt : k < M - 2 := Finset.mem_range.mp hk
    have hSplitH : H (k + 1) - H k =
        (G (k + 1) - G k) * q (k + 2) + G k * (q (k + 2) - q (k + 1)) := by
      dsimp [H]; ring
    have hz1 : ‖z (k + 2)‖ ≤ 1 := hzNorm (k + 2) (by omega)
    have u1 : ‖(G (k + 1) - G k) * q (k + 2)‖ ≤
        (D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q := by
      rw [norm_mul]
      exact mul_le_mul (hGDiffBnd k hkLt) (hqBnd (k + 2) (by omega)) (norm_nonneg _) (by positivity)
    have u2 : ‖G k * (q (k + 2) - q (k + 1))‖ ≤ (D₁W * B_q + B_W * D₁q) * D₁q := by
      rw [norm_mul]
      exact mul_le_mul (hGBnd k (by omega)) (hqD1 (k + 1) (by omega)) (norm_nonneg _) (by positivity)
    have hHNorm : ‖H (k + 1) - H k‖ ≤
        (D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q +
          (D₁W * B_q + B_W * D₁q) * D₁q := by
      rw [hSplitH]
      exact (norm_add_le _ _).trans (add_le_add u1 u2)
    rw [norm_mul]
    calc
      ‖H (k + 1) - H k‖ * ‖z (k + 2)‖ ≤ ‖H (k + 1) - H k‖ * 1 :=
        mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
      _ = ‖H (k + 1) - H k‖ := mul_one _
      _ ≤ _ := hHNorm
  -- Bound the four boundary terms
  have bF_hi : ‖F (M - 1) * z M‖ ≤ E_W * B_q := by
    dsimp [F]; rw [norm_mul, norm_mul]
    have h1 : ‖W (M - 1)‖ * ‖q (M - 1)‖ ≤ E_W * B_q :=
      mul_le_mul hWM1 (hqBnd (M - 1) (by omega)) (norm_nonneg _) _hEW
    exact (mul_le_of_le_one_right (by positivity) (hzNorm M le_rfl)).trans h1
  have bF_lo : ‖F 0 * z 0‖ ≤ E_W * B_q := by
    dsimp [F]; rw [norm_mul, norm_mul]
    have h1 : ‖W 0‖ * ‖q 0‖ ≤ E_W * B_q :=
      mul_le_mul hW0 (hqBnd 0 (by omega)) (norm_nonneg _) _hEW
    exact (mul_le_of_le_one_right (by positivity) (hzNorm 0 (by omega))).trans h1
  have bH_hi : ‖H (M - 2) * z M‖ ≤ (D₁W * B_q + B_W * D₁q) * B_q := by
    dsimp [H]; rw [norm_mul, norm_mul]
    have h1 : ‖G (M - 2)‖ * ‖q (M - 2 + 1)‖ ≤ (D₁W * B_q + B_W * D₁q) * B_q :=
      mul_le_mul (hGBnd (M - 2) (by omega)) (hqBnd (M - 2 + 1) (by omega))
        (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (hzNorm M le_rfl)).trans h1
  have bH_lo : ‖H 0 * z 1‖ ≤ (D₁W * B_q + B_W * D₁q) * B_q := by
    dsimp [H]; rw [norm_mul, norm_mul]
    have h1 : ‖G 0‖ * ‖q 1‖ ≤ (D₁W * B_q + B_W * D₁q) * B_q :=
      mul_le_mul (hGBnd 0 (by omega)) (hqBnd 1 (by omega))
        (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (hzNorm 1 (by omega))).trans h1
  have hSumInt :
      ‖∑ k ∈ Finset.range (M - 2), (H (k + 1) - H k) * z (k + 2)‖ ≤
        ((M - 2 : ℕ) : ℝ) *
          ((D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q +
            (D₁W * B_q + B_W * D₁q) * D₁q) := by
    calc
      ‖∑ k ∈ Finset.range (M - 2), (H (k + 1) - H k) * z (k + 2)‖
        ≤ ∑ k ∈ Finset.range (M - 2), ‖(H (k + 1) - H k) * z (k + 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (M - 2),
            ((D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q +
              (D₁W * B_q + B_W * D₁q) * D₁q) := Finset.sum_le_sum hHDiffBnd
      _ = ((M - 2 : ℕ) : ℝ) *
            ((D₂W * B_q + 2 * D₁W * D₁q + B_W * D₂q) * B_q +
              (D₁W * B_q + B_W * D₁q) * D₁q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hFullId]
  have tA := norm_add_le
    ((F (M - 1) * z M - F 0 * z 0) - (H (M - 2) * z M - H 0 * z 1))
    (∑ k ∈ Finset.range (M - 2), (H (k + 1) - H k) * z (k + 2))
  have tB := norm_sub_le (F (M - 1) * z M - F 0 * z 0) (H (M - 2) * z M - H 0 * z 1)
  have tC := norm_sub_le (F (M - 1) * z M) (F 0 * z 0)
  have tD := norm_sub_le (H (M - 2) * z M) (H 0 * z 1)
  have hLin1 : E_W * B_q + E_W * B_q = 2 * E_W * B_q := by ring
  have hLin2 : (D₁W * B_q + B_W * D₁q) * B_q + (D₁W * B_q + B_W * D₁q) * B_q =
      2 * (D₁W * B_q + B_W * D₁q) * B_q := by ring
  linarith [tA, tB, tC, tD, bF_hi, bF_lo, bH_hi, bH_lo, hSumInt, hLin1, hLin2]
