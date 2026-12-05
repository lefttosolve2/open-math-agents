import OMAStatements.S_arxiv_1911_12041
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT hfix
  obtain ⟨w0, hw0⟩ := hfix
  unfold OMA.S_arxiv_1911_12041.Cutter at hT ⊢
  obtain ⟨_, hcut⟩ := hT
  have hApos : 0 < ‖A‖ ^ 2 := by
    by_contra h
    have h0 : ‖A‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
    rw [h0, div_zero] at hγA
    linarith
  have hA : γ * ‖A‖ ^ 2 < 1 := by rwa [lt_div_iff₀ hApos] at hγA
  have hb : ∀ u z : K, T z = z → ‖u - T u‖ ^ 2 ≤ ⟪u - T u, u - z⟫_ℝ := by
    intro u z hz
    have h := hcut u z hz
    have e1 : T u - u = -(u - T u) := by abel
    have e2 : T u - z = (u - z) - (u - T u) := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hc : ∀ w : H, w - γ • A.adjoint (A w - T (A w)) = w → T (A w) = A w := by
    intro w hw
    have h0 : γ • A.adjoint (A w - T (A w)) = 0 := sub_eq_self.mp hw
    have h1 : A.adjoint (A w - T (A w)) = 0 := (smul_eq_zero.mp h0).resolve_left hγ.ne'
    have h2 := hb (A w) (A w0) hw0
    have h3 : ⟪A w - T (A w), A w - A w0⟫_ℝ = 0 := by
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
    rw [h3] at h2
    have h4 : ‖A w - T (A w)‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    have h5 : A w - T (A w) = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h4)
    exact (sub_eq_zero.mp h5).symm
  refine ⟨⟨w0, ?_⟩, ?_⟩
  · dsimp only
    rw [hw0, sub_self, map_zero, smul_zero, sub_zero]
  · intro x w hw
    dsimp only at hw ⊢
    have hTw := hc w hw
    have h1 := hb (A x) (A w) hTw
    obtain ⟨r, hr⟩ : ∃ r, r = A x - T (A x) := ⟨_, rfl⟩
    rw [← hr] at h1 ⊢
    have h2 : ⟪A.adjoint r, x - w⟫_ℝ = ⟪r, A x - A w⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
    have hnorm : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
    have h3 : ‖A.adjoint r‖ ≤ ‖A‖ * ‖r‖ := by
      have h := A.adjoint.le_opNorm r
      rwa [hnorm] at h
    have h4 : ‖A.adjoint r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rwa [mul_pow] at h
    have e1 : x - γ • A.adjoint r - x = -(γ • A.adjoint r) := by abel
    have e2 : x - γ • A.adjoint r - w = (x - w) - γ • A.adjoint r := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ.le,
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hγ.le hγ.le),
      mul_nonneg (mul_nonneg hγ.le (sq_nonneg ‖r‖)) (sub_nonneg.mpr hA.le)]
