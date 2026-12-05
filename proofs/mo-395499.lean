import OMAStatements.S_mo_395499
open OMA.S_mo_395499
open scoped NNReal ENNReal Matrix.Norms.Frobenius
namespace OMAAux_S_mo_395499

theorem main_aux : ¬ (∃ c : ℝ≥0, ∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
    intrinsic (σ.permMatrix ℝ) (τ.permMatrix ℝ) ≤ (cayley σ τ : ℝ≥0∞) ∧
      (cayley σ τ : ℝ≥0∞) ≤ (c : ℝ≥0∞) * intrinsic (σ.permMatrix ℝ) (τ.permMatrix ℝ)) := by
  rintro ⟨c, H⟩
  have h := (H 2 1 (Equiv.swap 0 1)).1
  have hint : intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold intrinsic
    have : IsEmpty { f : ℝ → Mat 2 // ContinuousOn f (Set.Icc 0 1) ∧
        f 0 = (1 : Equiv.Perm (Fin 2)).permMatrix ℝ ∧
        f 1 = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 } := by
      refine ⟨fun ⟨f, hc, h0, h1, ho⟩ => ?_⟩
      have hd : ContinuousOn (fun t => (f t).det) (Set.Icc 0 1) :=
        (Continuous.matrix_det continuous_id).comp_continuousOn hc
      have d0 : (f 0).det = 1 := by
        rw [h0, Matrix.det_permutation]
        simp
      have d1 : (f 1).det = -1 := by
        rw [h1, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        simp
      have : (0 : ℝ) ∈ (fun t => (f t).det) '' Set.Icc 0 1 := by
        apply intermediate_value_Icc' (zero_le_one) hd
        simp only [d0, d1]
        constructor <;> norm_num
      obtain ⟨t, ht, h2⟩ := this
      have h3 := congrArg Matrix.det (ho t ht)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
      simp only at h2
      rw [h2, mul_zero] at h3
      exact zero_ne_one h3
    exact iInf_of_empty _
  rw [hint, top_le_iff] at h
  exact ENNReal.natCast_ne_top _ h
end OMAAux_S_mo_395499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by exact @OMAAux_S_mo_395499.main_aux
