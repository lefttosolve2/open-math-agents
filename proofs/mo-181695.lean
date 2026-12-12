import OMAStatements.S_mo_181695
import Mathlib

/-!
By symmetry of R, the i-th coordinate of (R - S) v is (eig i - μ) times the i-th coordinate of v.
So δ² times the sum of squares over t is at most the full sum of squared coordinates of
(R - S) v, which is ‖(R - S) v‖² ≤ ‖R - S‖² by Parseval and ‖v‖ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  have key : ∀ i, inner ℝ (b i) ((R - S) v) = (eig i - μ) * inner ℝ (b i) v := by
    intro i
    have h1 : inner ℝ (R (b i)) v = inner ℝ (b i) (R v) := hs (b i) v
    rw [sub_apply, hS, inner_sub_right, ← h1, he i, real_inner_smul_left, real_inner_smul_right]
    ring
  have hop : ‖(R - S) v‖ ≤ ‖R - S‖ := by
    have := (R - S).le_opNorm v
    rw [hv, mul_one] at this
    exact this
  have hsum : δ ^ 2 * ∑ i ∈ t, inner ℝ (b i) v ^ 2 ≤ ‖R - S‖ ^ 2 := by
    calc δ ^ 2 * ∑ i ∈ t, inner ℝ (b i) v ^ 2 = ∑ i ∈ t, δ ^ 2 * inner ℝ (b i) v ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ t, inner ℝ (b i) ((R - S) v) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [key i, mul_pow]
          have h2 := hg i hi
          have h3 : δ ^ 2 ≤ (eig i - μ) ^ 2 := by
            nlinarith [sq_abs (eig i - μ), abs_nonneg (eig i - μ)]
          exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ ∑ i, inner ℝ (b i) ((R - S) v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
            (fun _ _ _ => sq_nonneg _)
      _ = ‖(R - S) v‖ ^ 2 := b.sum_sq_inner_right _
      _ ≤ ‖R - S‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [show ‖R - S‖ / δ = Real.sqrt ((‖R - S‖ / δ) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith [hsum]
