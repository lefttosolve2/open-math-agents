import OMAStatements.S_mo_209778

/-!
Take `A = [[0, t], [0, 0]]`, `u = e₂`, `v = e₁`. Then `A` is nilpotent, so
`ρ(A) = 0`, while `A + u vᵀ = [[0, t], [1, 0]]` has the eigenvalue `√t`.
-/

namespace MO209778Proof

open OMA.S_mo_209778

lemma eig_A (t : ℂ) (μ : ℂ) (h : IsEigenvalue !![0, t; 0, 0] μ) : μ = 0 := by
  obtain ⟨x, hx, hM⟩ := h
  have h0 := congrFun hM 0
  have h1 := congrFun hM 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_contra hμ
  have hx1 : x 1 = 0 := by
    rcases h1 with h1 | h1
    · exact absurd h1 hμ
    · exact h1
  have hx0 : x 0 = 0 := by
    rw [hx1, mul_zero] at h0
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hμ
    · exact h
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])

lemma specRad_A (t : ℂ) : specRad !![0, t; 0, 0] = 0 := by
  have hS : {r : ℝ | ∃ μ : ℂ, IsEigenvalue !![0, t; 0, 0] μ ∧ r = ‖μ‖} = {0} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [eig_A t μ hμ, norm_zero]
    · rintro rfl
      refine ⟨0, ⟨![1, 0], ?_, ?_⟩, by simp⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold specRad
  rw [hS, csSup_singleton]

lemma perturbed (t : ℂ) :
    !![0, t; 0, 0] + Matrix.vecMulVec ![0, 1] ![1, 0] = !![0, t; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]

lemma eig_B (s : ℝ) (μ : ℂ) (h : IsEigenvalue !![0, ((s ^ 2 : ℝ) : ℂ); 1, 0] μ) : ‖μ‖ ≤ |s| := by
  obtain ⟨x, hx, hM⟩ := h
  have h0 := congrFun hM 0
  have h1 := congrFun hM 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hx1 : x 1 ≠ 0 := by
    intro hx1
    apply hx
    ext i; fin_cases i
    · simpa [hx1] using h1
    · simpa using hx1
  have hsq : μ ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by
    have : ((s ^ 2 : ℝ) : ℂ) * x 1 = μ ^ 2 * x 1 := by
      push_cast
      linear_combination h0 + μ * h1
    exact (mul_right_cancel₀ hx1 this).symm
  have hn : ‖μ‖ ^ 2 = |s| ^ 2 := by
    rw [← norm_pow, hsq, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg s)]
  have h2 : 0 ≤ |s| := abs_nonneg s
  nlinarith [norm_nonneg μ]

lemma specRad_B (s : ℝ) (hs : 0 ≤ s) : s ≤ specRad !![0, ((s ^ 2 : ℝ) : ℂ); 1, 0] := by
  apply le_csSup
  · refine ⟨|s|, ?_⟩
    rintro r ⟨μ, hμ, rfl⟩
    exact eig_B s μ hμ
  · refine ⟨(s : ℂ), ⟨![(s : ℂ), 1], ?_, ?_⟩, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> push_cast <;> ring
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

theorem no_bound : ¬ ∃ F : ℝ → ℝ → ℝ → ℝ, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
    specRad (A + Matrix.vecMulVec u v) ≤ F (specRad A) (euclNorm u) (euclNorm v) := by
  rintro ⟨F, hF⟩
  set s : ℝ := |F 0 1 1| + 1 with hsdef
  have hs : 0 ≤ s := by positivity
  have h := hF 2 !![0, ((s ^ 2 : ℝ) : ℂ); 0, 0] ![0, 1] ![1, 0]
  rw [perturbed, specRad_A] at h
  have hu : euclNorm ![(0 : ℂ), 1] = 1 := by simp [euclNorm, Fin.sum_univ_two]
  have hv : euclNorm ![(1 : ℂ), 0] = 1 := by simp [euclNorm, Fin.sum_univ_two]
  rw [hu, hv] at h
  have h2 := specRad_B s hs
  have h3 : F 0 1 1 < s := by
    rw [hsdef]; linarith [le_abs_self (F 0 1 1)]
  linarith

end MO209778Proof

theorem OMA.solution : type_of% @OMA.S_mo_209778.main := MO209778Proof.no_bound
