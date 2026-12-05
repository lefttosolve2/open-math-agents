import OMAStatements.S_arxiv_1912_06327
import Mathlib

/-!
If f(x) = c > 0 and P(y) = a + L y is a polynomial of degree at most one with P(x) = c, then
F(y) = c (1 + sin((L y - L x) / c)) is nonnegative, bounded, C^1 with derivative cos(...) L of norm
at most the norm of L, and its first order jet at x is c + L (y - x) = P. If f(x) = 0 and P is the
jet at x of a nonnegative C^1 function F with P(x) = 0, then F(x) = 0 is a minimum of F, so the
derivative of F at x vanishes and P = 0; conversely 0 is the jet of the zero function.
-/

private lemma arxiv_1912_06327_hd {n : ℕ} (c : ℝ) (hc : 0 < c)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c * (1 + Real.sin (c⁻¹ * (L y - L x))))
      (Real.cos (c⁻¹ * (L y - L x)) • L) y := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c⁻¹ * (L y - L x)) (c⁻¹ • L) y :=
    (L.hasFDerivAt.sub_const (L x)).const_mul c⁻¹
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      c * (1 + Real.sin (c⁻¹ * (L y - L x))))
      (c • (Real.cos (c⁻¹ * (L y - L x)) • c⁻¹ • L)) y :=
    ((h1.sin).const_add 1).const_mul c
  have e : c • (Real.cos (c⁻¹ * (L y - L x)) • c⁻¹ • L) = Real.cos (c⁻¹ * (L y - L x)) • L := by
    rw [smul_smul, smul_smul, mul_comm c, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [e] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hpos
    apply Set.Subset.antisymm
    · intro P hP
      obtain ⟨h1, _⟩ := hP
      exact h1
    · intro P hP
      obtain ⟨⟨a, L, hPL⟩, hPx⟩ := hP
      have hax : a + L x = f x := by rw [← hPL x, hPx]
      show P ∈ OMA.S_arxiv_1912_06327.H f x ∧
        ∃ F ∈ OMA.S_arxiv_1912_06327.C1plus n, OMA.S_arxiv_1912_06327.jet1 F x = P
      refine ⟨⟨⟨a, L, hPL⟩, hPx⟩,
        fun y => f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x))), ?_, ?_⟩
      · show ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) =>
            f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x)))) ∧
          (∃ C : ℝ, ∀ y, |f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x)))| ≤ C) ∧
          (∃ C : ℝ, ∀ y, ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x)))) y‖ ≤ C) ∧
          ∀ y, 0 ≤ f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x)))
        refine ⟨?_, ⟨2 * f x, ?_⟩, ⟨‖L‖, ?_⟩, ?_⟩
        · exact contDiff_const.mul (contDiff_const.add
            (Real.contDiff_sin.comp (contDiff_const.mul (L.contDiff.sub contDiff_const))))
        · intro y
          have hs1 := Real.sin_le_one ((f x)⁻¹ * (L y - L x))
          have hs2 := Real.neg_one_le_sin ((f x)⁻¹ * (L y - L x))
          have hA : 0 ≤ f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x))) :=
            mul_nonneg hpos.le (by linarith)
          have hB : 0 ≤ f x * (1 - Real.sin ((f x)⁻¹ * (L y - L x))) :=
            mul_nonneg hpos.le (by linarith)
          rw [abs_le]
          constructor <;> nlinarith
        · intro y
          rw [(arxiv_1912_06327_hd (f x) hpos L x y).fderiv, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg L) (Real.abs_cos_le_one _)
        · intro y
          have hs2 := Real.neg_one_le_sin ((f x)⁻¹ * (L y - L x))
          exact mul_nonneg hpos.le (by linarith)
      · funext y
        show f x * (1 + Real.sin ((f x)⁻¹ * (L x - L x))) +
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            f x * (1 + Real.sin ((f x)⁻¹ * (L y - L x)))) x (y - x) = P y
        have hs : (f x)⁻¹ * (L x - L x) = 0 := by rw [sub_self, mul_zero]
        rw [(arxiv_1912_06327_hd (f x) hpos L x x).fderiv, hs, Real.sin_zero, Real.cos_zero,
          one_smul, add_zero, mul_one, map_sub, hPL y]
        linarith
  · intro hzero
    apply Set.Subset.antisymm
    · intro P hP
      obtain ⟨⟨_, hPx⟩, F, ⟨_, _, _, hnn⟩, hj⟩ := hP
      rw [Set.mem_singleton_iff]
      have hjy : ∀ y, F x + fderiv ℝ F x (y - x) = P y := fun y => congrFun hj y
      have hFx : F x = 0 := by
        have h2 := hjy x
        rw [sub_self, map_zero, add_zero] at h2
        rw [h2, hPx, hzero]
      have hmin : IsLocalMin F x := by
        apply Filter.Eventually.of_forall
        intro y
        show F x ≤ F y
        rw [hFx]
        exact hnn y
      have hd : fderiv ℝ F x = 0 := hmin.fderiv_eq_zero
      funext y
      rw [← hjy y, hFx, hd]
      simp
    · intro P hP
      rw [Set.mem_singleton_iff] at hP
      subst hP
      show (0 : EuclideanSpace ℝ (Fin n) → ℝ) ∈ OMA.S_arxiv_1912_06327.H f x ∧
        ∃ F ∈ OMA.S_arxiv_1912_06327.C1plus n, OMA.S_arxiv_1912_06327.jet1 F x = 0
      refine ⟨?_, fun _ => 0, ?_, ?_⟩
      · show (∃ (a : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
            ∀ y, (0 : EuclideanSpace ℝ (Fin n) → ℝ) y = a + L y) ∧
          (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = f x
        refine ⟨⟨0, 0, fun y => ?_⟩, ?_⟩
        · simp
        · rw [hzero]
          rfl
      · show ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) ∧
          (∃ C : ℝ, ∀ _ : EuclideanSpace ℝ (Fin n), |(0 : ℝ)| ≤ C) ∧
          (∃ C : ℝ, ∀ y, ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) y‖ ≤ C) ∧
          ∀ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ≤ 0
        refine ⟨contDiff_const, ⟨0, fun _ => ?_⟩, ⟨0, fun y => ?_⟩, fun _ => le_refl _⟩
        · exact le_of_eq abs_zero
        · exact le_of_eq (by rw [(hasFDerivAt_const (0 : ℝ) y).fderiv, norm_zero])
      · funext y
        show (0 : ℝ) + fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x (y - x) = 0
        rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
        simp
