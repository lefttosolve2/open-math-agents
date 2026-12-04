import OMAStatements.S_mo_491005
import Mathlib

/-!
Write L = α • 1 - S with α = 1 + c d and S = (a d / h^2) • X^2 + (b d / h) • X, so that
‖S‖ ≤ |α| - δ. For every matrix M, ‖L * M‖ ≥ |α| ‖M‖ - ‖S‖ ‖M‖ ≥ δ ‖M‖. A null vector v of L
would give the nonzero matrix with all columns v and L * M = 0, so det L ≠ 0 and L is a unit;
applied to M = L⁻¹ the bound gives δ ‖L⁻¹‖ ≤ ‖1‖ = 1.
-/

open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_491005.main := by
  intro n A B a b c d h δ _ hδ X L hyp
  have hL : L = (1 + c * d) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      ((a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X) := sub_sub _ _ _
  have hS : ‖(a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X‖ ≤
      |a * d / h ^ 2| * ‖X‖ ^ 2 + |b * d / h| * ‖X‖ := by
    calc ‖(a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X‖
        ≤ ‖(a * d / h ^ 2) • (X ^ 2)‖ + ‖(b * d / h) • X‖ := norm_add_le _ _
      _ ≤ |a * d / h ^ 2| * ‖X‖ ^ 2 + |b * d / h| * ‖X‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exact norm_pow_le X 2
  generalize (a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X = S at hL hS
  have hSα : ‖S‖ ≤ |1 + c * d| - δ := by linarith
  have hkey : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, δ * ‖M‖ ≤ ‖L * M‖ := by
    intro M
    have e : L * M = (1 + c * d) • M - S * M := by rw [hL, sub_mul, smul_one_mul]
    rw [e]
    have h1 := norm_sub_norm_le ((1 + c * d) • M) (S * M)
    have h2 : ‖S * M‖ ≤ ‖S‖ * ‖M‖ := norm_mul_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h3 : ‖S‖ * ‖M‖ ≤ (|1 + c * d| - δ) * ‖M‖ :=
      mul_le_mul_of_nonneg_right hSα (norm_nonneg M)
    linarith
  have hdet : L.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i _ => v i
    have hLM : L * M = 0 := by
      ext i j
      exact congrFun hv i
    have hM : M ≠ 0 := by
      intro hM
      apply hv0
      funext i
      exact congrFun (congrFun hM i) 0
    have h4 := hkey M
    rw [hLM, norm_zero] at h4
    have hMpos : 0 < ‖M‖ := norm_pos_iff.2 hM
    linarith [mul_pos hδ hMpos]
  have hU : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).2 (isUnit_iff_ne_zero.2 hdet)
  refine ⟨hU, ?_⟩
  have h1 : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).1 hU)
  have h5 := hkey L⁻¹
  rw [h1, norm_one] at h5
  rw [le_div_iff₀ hδ]
  linarith
