import OMAStatements.S_arxiv_1901_03883

/-!
The remaining amplification estimate is separated from Paulsen's similarity theorem
and the contractive case of Uchiyama's criterion. The matrix estimates use squared
Hilbert norms, so the same constant must work in every matrix dimension.
-/

namespace OMA.R_arxiv_1901_03883_R1

open OMA.S_arxiv_1901_03883
open scoped BigOperators

private theorem transport_kernel_bound {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (X : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (V : H ≃L[ℂ] H)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n : ℕ, X x n * l ^ n‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ y : H, ‖y‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤
        ‖∑' n : ℕ, (X.comp V.toContinuousLinearMap) y n * l ^ n‖ := by
  obtain ⟨c, hc, h⟩ := h
  let M : ℝ := max 1 ‖V.symm.toContinuousLinearMap‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c / M, div_pos hc hM, ?_⟩
  intro l hl
  obtain ⟨x, hx, hLower⟩ := h l hl
  let y : H := ((M : ℂ)⁻¹) • V.symm x
  have hInvNorm : ‖(M : ℂ)⁻¹‖ = M⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  refine ⟨y, ?_, ?_⟩
  · have hBound : ‖V.symm x‖ ≤ M :=
      (V.symm.toContinuousLinearMap.unit_le_opNorm x hx).trans (le_max_right _ _)
    calc
      ‖y‖ = M⁻¹ * ‖V.symm x‖ := by
        change ‖((M : ℂ)⁻¹) • V.symm x‖ = M⁻¹ * ‖V.symm x‖
        rw [norm_smul, hInvNorm]
      _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  · have hTerm (n : ℕ) : (X.comp V.toContinuousLinearMap) y n * l ^ n =
        (M : ℂ)⁻¹ * (X x n * l ^ n) := by
      simp [y, smul_eq_mul, mul_assoc]
    calc
      (c / M) / Real.sqrt (1 - ‖l‖ ^ 2) = M⁻¹ * (c / Real.sqrt (1 - ‖l‖ ^ 2)) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ M⁻¹ * ‖∑' n : ℕ, X x n * l ^ n‖ :=
        mul_le_mul_of_nonneg_left hLower (inv_nonneg.mpr hM.le)
      _ = ‖∑' n : ℕ, (X.comp V.toContinuousLinearMap) y n * l ^ n‖ := by
        simp_rw [hTerm, tsum_mul_left, norm_mul, hInvNorm]

/-- Upgrade to complete polynomial boundedness in the presence of the kernel bound. -/
def H1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (X : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
    PolyBounded T → Function.Injective X → DenseRange X → ShiftIntertwines T X →
    (∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n : ℕ, X x n * l ^ n‖) →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) (Polynomial ℂ))
      (B : ℝ), 0 ≤ B →
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∀ v : Fin n → ℂ,
        (∑ i, ‖∑ j, (P i j).eval z * v j‖ ^ 2) ≤ B ^ 2 * ∑ j, ‖v j‖ ^ 2) →
      ∀ x : Fin n → H,
        (∑ i, ‖∑ j, Polynomial.aeval T (P i j) (x j)‖ ^ 2) ≤
          (C * B) ^ 2 * ∑ j, ‖x j‖ ^ 2

/-- Paulsen's similarity theorem for the disk polynomial calculus. -/
def H2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) (Polynomial ℂ))
      (B : ℝ), 0 ≤ B →
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∀ v : Fin n → ℂ,
        (∑ i, ‖∑ j, (P i j).eval z * v j‖ ^ 2) ≤ B ^ 2 * ∑ j, ‖v j‖ ^ 2) →
      ∀ x : Fin n → H,
        (∑ i, ‖∑ j, Polynomial.aeval T (P i j) (x j)‖ ^ 2) ≤
          (C * B) ^ 2 * ∑ j, ‖x j‖ ^ 2) →
    ∃ (S : H →L[ℂ] H) (V : H ≃L[ℂ] H), ‖S‖ ≤ 1 ∧ ∀ x, T (V x) = V (S x)

/-- Uchiyama's criterion for a contraction with a Hardy-space quasiaffinity. -/
def H3 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (A : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
    ‖S‖ ≤ 1 → Function.Injective A → DenseRange A → ShiftIntertwines S A →
    (∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n : ℕ, A x n * l ^ n‖) →
    ∃ Y : H ≃L[ℂ] lp (fun _ : ℕ => ℂ) 2, ShiftIntertwines S Y

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1901_03883.main := by
  intro h1 h2 h3 H _ _ _ T X hPoly hInj hDense hInter hKernel
  obtain ⟨S, V, hS, hV⟩ := h2 H T (h1 H T X hPoly hInj hDense hInter hKernel)
  let A := X.comp V.toContinuousLinearMap
  have hAInj : Function.Injective A := hInj.comp V.injective
  have hADense : DenseRange A := by
    intro y
    suffices Set.range A = Set.range X by rw [this]; exact hDense y
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨V x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨V.symm x, by simp [A]⟩
  have hAInter : ShiftIntertwines S A := by
    intro x
    simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hV] using
      hInter (V x)
  obtain ⟨Y, hY⟩ := h3 H S A hS hAInj hADense hAInter (transport_kernel_bound X V hKernel)
  refine ⟨V.symm.trans Y, ?_⟩
  intro x
  have hx : V.symm (T x) = S (V.symm x) := by
    simpa using congrArg V.symm (hV (V.symm x))
  simpa only [ContinuousLinearEquiv.trans_apply, hx] using hY (V.symm x)

end OMA.R_arxiv_1901_03883_R1
