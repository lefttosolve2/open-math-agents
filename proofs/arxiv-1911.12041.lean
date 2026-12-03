import OMAStatements.S_arxiv_1911_12041
import Mathlib

/-!
The Landweber operator L x = x - γ A† (A x - T (A x)) fixes any w0 with T (A w0) = A w0.
Every fixed point z of L has A† r = 0 for r = A z - T (A z), and the cutter inequality of T at
(A z, A w0) then forces ‖r‖ = 0. For the cutter inequality of L, expand the inner product and use
the cutter inequality of T at (A x, A z), the bound ‖A† r‖ ≤ ‖A‖ ‖r‖ and γ ‖A‖² < 1.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT hw
  obtain ⟨_, hcut⟩ := hT
  obtain ⟨w0, hw0⟩ := hw
  have hA : ‖A‖ ≠ 0 := by
    intro h
    rw [h] at hγA
    norm_num at hγA
    linarith
  have hApos : 0 < ‖A‖ ^ 2 := by positivity
  have hγc : γ * ‖A‖ ^ 2 < 1 := by
    rw [lt_div_iff₀ hApos] at hγA
    exact hγA
  have hadj : ∀ y : K, ‖A.adjoint y‖ ≤ ‖A‖ * ‖y‖ := by
    intro y
    have := (A.adjoint).le_opNorm y
    rwa [ContinuousLinearMap.adjoint.norm_map A] at this
  have hfixed : ∀ z, z - γ • A.adjoint (A z - T (A z)) = z → T (A z) = A z := by
    intro z hz
    have h1 : γ • A.adjoint (A z - T (A z)) = 0 := by
      have : z - γ • A.adjoint (A z - T (A z)) - z = 0 := by rw [hz, sub_self]
      rw [sub_sub_cancel_left, neg_eq_zero] at this
      exact this
    have h2 : A.adjoint (A z - T (A z)) = 0 := (smul_eq_zero.mp h1).resolve_left hγ.ne'
    have h3 : ⟪A z - T (A z), A z - A w0⟫_ℝ = 0 := by
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, h2, inner_zero_left]
    have h4 := hcut (A z) (A w0) hw0
    have h5 := real_inner_self_eq_norm_sq (A z - T (A z))
    simp only [inner_sub_left, inner_sub_right] at h3 h4 h5
    have hc := real_inner_comm (A z) (T (A z))
    have hr : ‖A z - T (A z)‖ ^ 2 ≤ 0 := by linarith
    have h6 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hr (sq_nonneg _)))
    exact (sub_eq_zero.mp h6).symm
  refine ⟨⟨w0, ?_⟩, ?_⟩
  · show w0 - γ • A.adjoint (A w0 - T (A w0)) = w0
    rw [hw0, sub_self, map_zero, smul_zero, sub_zero]
  · intro x z hz
    have hTz := hfixed z hz
    show ⟪(x - γ • A.adjoint (A x - T (A x))) - x,
      (x - γ • A.adjoint (A x - T (A x))) - z⟫_ℝ ≤ 0
    have e1 : x - γ • A.adjoint (A x - T (A x)) - x = -(γ • A.adjoint (A x - T (A x))) := by
      abel
    have e2 : x - γ • A.adjoint (A x - T (A x)) - z
        = (x - z) - γ • A.adjoint (A x - T (A x)) := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left A (x - z),
      real_inner_self_eq_norm_sq, map_sub]
    have hp : ‖A x - T (A x)‖ ^ 2 ≤ ⟪A x - T (A x), A x - A z⟫_ℝ := by
      have h4 := hcut (A x) (A z) hTz
      have h5 := real_inner_self_eq_norm_sq (A x - T (A x))
      simp only [inner_sub_left, inner_sub_right] at h4 h5 ⊢
      have hc := real_inner_comm (A x) (T (A x))
      linarith
    have hq2 := pow_le_pow_left₀ (norm_nonneg _) (hadj (A x - T (A x))) 2
    have h6 : γ * ‖A.adjoint (A x - T (A x))‖ ^ 2 ≤ ‖A x - T (A x)‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hq2 hγ.le,
        mul_nonneg (sub_nonneg.2 hγc.le) (sq_nonneg ‖A x - T (A x)‖)]
    nlinarith [mul_le_mul_of_nonneg_left h6 hγ.le, mul_le_mul_of_nonneg_left hp hγ.le]
