import OMAStatements.S_arxiv_1911_12041
import Mathlib

namespace Ax191112041

open OMA.S_arxiv_1911_12041
open scoped InnerProductSpace

theorem main' (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : H →L[ℝ] K) (T : K → K) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 1 / ‖A‖ ^ 2) (hT : Cutter T)
    (hw : ∃ w, T (A w) = A w) : Cutter (fun x => x - γ • A.adjoint (A x - T (A x))) := by
  obtain ⟨_, hTcut⟩ := hT
  obtain ⟨z, hz⟩ := hw
  have hA0 : 0 < ‖A‖ := by
    by_contra h
    have h0 : ‖A‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg A)
    rw [h0] at hγ2
    norm_num at hγ2
    linarith
  have hγA : γ * ‖A‖ ^ 2 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hγ2
    exact hγ2
  have hkey : ∀ x w : H, T (A w) = A w →
      ‖A x - T (A x)‖ ^ 2 ≤ ⟪A x - T (A x), A x - A w⟫_ℝ := by
    intro x w hw
    have h := hTcut (A x) (A w) hw
    have e : ⟪T (A x) - A x, T (A x) - A w⟫_ℝ
        = ‖A x - T (A x)‖ ^ 2 - ⟪A x - T (A x), A x - A w⟫_ℝ := by
      have e1 : T (A x) - A x = -(A x - T (A x)) := by abel
      have e2 : T (A x) - A w = (A x - A w) - (A x - T (A x)) := by abel
      rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hfix : ∀ w : H, w - γ • A.adjoint (A w - T (A w)) = w → T (A w) = A w := by
    intro w hw
    have h1 : γ • A.adjoint (A w - T (A w)) = 0 := sub_eq_self.mp hw
    have h2 : A.adjoint (A w - T (A w)) = 0 := by
      rcases smul_eq_zero.mp h1 with h | h
      · exact absurd h hγ.ne'
      · exact h
    have h3 := hkey w z hz
    have h4 : ⟪A w - T (A w), A w - A z⟫_ℝ = 0 := by
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, h2, inner_zero_left]
    rw [h4] at h3
    have h5 : ‖A w - T (A w)‖ = 0 := by nlinarith [norm_nonneg (A w - T (A w))]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h5)).symm
  refine ⟨⟨z, ?_⟩, ?_⟩
  · show z - γ • A.adjoint (A z - T (A z)) = z
    rw [hz, sub_self, map_zero, smul_zero, sub_zero]
  · intro x w hw
    have hw' := hfix w hw
    show ⟪(x - γ • A.adjoint (A x - T (A x))) - x,
      (x - γ • A.adjoint (A x - T (A x))) - w⟫_ℝ ≤ 0
    have h3 := hkey x w hw'
    obtain ⟨r, hr⟩ : ∃ r, r = A x - T (A x) := ⟨_, rfl⟩
    rw [← hr] at h3 ⊢
    have e1 : (x - γ • A.adjoint r) - x = -(γ • A.adjoint r) := by abel
    have e2 : (x - γ • A.adjoint r) - w = (x - w) - γ • A.adjoint r := by abel
    have p1 : ⟪A.adjoint r, x - w⟫_ℝ = ⟪r, A x - A w⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
    have hval : ⟪-(γ • A.adjoint r), (x - w) - γ • A.adjoint r⟫_ℝ
        = -(γ * ⟪r, A x - A w⟫_ℝ) + γ ^ 2 * ‖A.adjoint r‖ ^ 2 := by
      rw [inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, p1, real_inner_self_eq_norm_sq]
      ring
    rw [e1, e2, hval]
    have h7 : ‖A.adjoint r‖ ≤ ‖A‖ * ‖r‖ := by
      have h9 := (ContinuousLinearMap.adjoint A).le_opNorm r
      rw [LinearIsometryEquiv.norm_map] at h9
      exact h9
    have h8 : ‖A.adjoint r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
      have h10 := pow_le_pow_left₀ (norm_nonneg _) h7 2
      rw [mul_pow] at h10
      exact h10
    have a1 : γ ^ 2 * ‖A.adjoint r‖ ^ 2 ≤ γ ^ 2 * (‖A‖ ^ 2 * ‖r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h8 (sq_nonneg γ)
    have a2 : 0 ≤ γ * ‖r‖ ^ 2 * (1 - γ * ‖A‖ ^ 2) :=
      mul_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (by linarith)
    have a3 : γ * ‖r‖ ^ 2 ≤ γ * ⟪r, A x - A w⟫_ℝ := mul_le_mul_of_nonneg_left h3 hγ.le
    nlinarith [a1, a2, a3]

end Ax191112041

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := fun H K _ _ _ _ _ _ A T γ hγ hγ2 hT hw => Ax191112041.main' H K A T γ hγ hγ2 hT hw
