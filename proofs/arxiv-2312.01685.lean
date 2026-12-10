import OMAStatements.S_arxiv_2312_01685
import Mathlib

/-!
With P the orthogonal projection onto K = ker (A - λ id), λ = μ⁻¹, we show P (A x) = λ • P x:
λ • P x lies in K, and for w ∈ K, A w = λ • w, so by symmetry
⟪A x - λ • P x, w⟫ = λ ⟪x - P x, w⟫ = 0. Then μ • P (A x) = P x.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685.main := by
  intro H _ _ _ A μ hA hμ
  have : CompleteSpace (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker :=
    (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).isComplete_ker.completeSpace_coe
  have hP : ∀ x, OMA.S_arxiv_2312_01685.eigenspaceProjection A μ⁻¹ x =
      (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker.starProjection x := fun x => rfl
  have hK : ∀ w ∈ (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker, A w = μ⁻¹ • w := by
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : A w - μ⁻¹ • w = 0 := hw
    exact sub_eq_zero.mp hw'
  have key : ∀ x, (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker.starProjection (A x) =
      μ⁻¹ • (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker.starProjection x := by
    intro x
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ x)
    · intro w hw
      have h0 := Submodule.starProjection_inner_eq_zero x w hw
      have h1 : inner ℝ (A x) w = inner ℝ x (A w) := hA x w
      rw [hK w hw, real_inner_smul_right] at h1
      rw [inner_sub_left, real_inner_smul_left, h1]
      rw [inner_sub_left] at h0
      linear_combination μ⁻¹ * h0
  ext x
  change _ = μ • OMA.S_arxiv_2312_01685.eigenspaceProjection A μ⁻¹ (A x)
  rw [hP, hP, key, smul_smul,
    mul_inv_cancel₀ hμ.ne', one_smul]
