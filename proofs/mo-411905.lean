import OMAStatements.S_mo_411905
import Mathlib

open OMA.S_mo_411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · intro n A _ ⟨w, hw, hdom⟩ μ hμ
    let B : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => (A i j : ℂ) * w j / w i
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨heq, hvne⟩ := hv
    rw [Module.End.mem_eigenspace_iff] at heq
    let u : Fin n → ℂ := fun i => v i / w i
    have hwc (i : Fin n) : (w i : ℂ) ≠ 0 := by exact_mod_cast (hw i).ne'
    have hu : Module.End.HasEigenvalue (Matrix.toLin' B) μ := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
      constructor
      · rw [Module.End.mem_eigenspace_iff]
        ext i
        change (∑ j, B i j * u j) = μ * u i
        have hi := congrFun heq i
        change (∑ j, (A i j : ℂ) * v j) = μ * v i at hi
        calc
          _ = (∑ j, (A i j : ℂ) * v j) / w i := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j _
            dsimp [B, u]
            field_simp [hwc i, hwc j]
          _ = _ := by rw [hi]; dsimp [u]; ring
      · intro hz
        apply hvne
        ext i
        have hi := congrFun hz i
        exact (div_eq_zero_iff.mp hi).resolve_right (hwc i)
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball hu
    rw [mem_closedBall_iff_norm'] at hi
    have hii : B i i = (A i i : ℂ) := by
      dsimp [B]
      field_simp [hwc i]
    rw [hii] at hi
    have hrad : (∑ j ∈ Finset.univ.erase i, ‖B i j‖) < A i i := by
      have hnorm (j : Fin n) : ‖B i j‖ = |A i j| * w j / w i := by
        simp [B, Complex.norm_real, abs_of_pos (hw i),
          abs_of_pos (hw j)]
      simp_rw [hnorm, ← Finset.sum_div]
      exact (div_lt_iff₀ (hw i)).2 (hdom i)
    have hre' := (Complex.abs_re_le_norm ((A i i : ℂ) - μ)).trans_lt (hi.trans_lt hrad)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre'
    linarith [le_abs_self (A i i - μ.re)]
  · refine ⟨!![1, 2; 2, 5], ?_, ?_, ⟨0, ?_⟩, ![9, 4], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> norm_num [Matrix.of_apply]
    · change (1 : ℝ) < rowRadius !![1, 2; 2, 5] 0
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      simp [rowRadius, he]
    · intro i
      fin_cases i <;> norm_num
    · intro i
      have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      fin_cases i
      · change (∑ j ∈ Finset.univ.erase (0 : Fin 2),
          |(!![1, 2; 2, 5] : Matrix (Fin 2) (Fin 2) ℝ) 0 j| * ![9, 4] j) < 1 * 9
        norm_num [h0]
      · change (∑ j ∈ Finset.univ.erase (1 : Fin 2),
          |(!![1, 2; 2, 5] : Matrix (Fin 2) (Fin 2) ℝ) 1 j| * ![9, 4] j) < 5 * 4
        norm_num [h1]
