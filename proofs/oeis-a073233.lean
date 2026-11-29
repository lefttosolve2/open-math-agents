import OMAStatements.S_oeis_a073233
import Mathlib

open OMA.S_oeis_a073233

theorem OMA.solution : type_of% @OMA.S_oeis_a073233.main := by
  intro hS
  let z : Fin 3 → ℂ := ![Complex.I * Real.pi, Real.log Real.pi, Real.pi * Real.log Real.pi]
  let b : Fin 3 → ℂ := ![Complex.I * Real.pi, Real.log Real.pi, (Real.pi : ℂ) ^ (Real.pi : ℂ)]
  have hpi_gt_one : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos hpi_gt_one
  have hz_li : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have him := congrArg Complex.im hc
    have him' : (c 0 : ℝ) * Real.pi = 0 := by
      simpa [z, Fin.sum_univ_three, Algebra.smul_def] using him
    have hc0 : c 0 = 0 := by
      exact_mod_cast (mul_eq_zero.mp him').resolve_right Real.pi_ne_zero
    have hre := congrArg Complex.re hc
    have hre' : ((c 1 : ℝ) + (c 2 : ℝ) * Real.pi) * Real.log Real.pi = 0 := by
      simp [z, Fin.sum_univ_three, Algebra.smul_def, hc0] at hre
      linear_combination hre
    have hlin : (c 1 : ℝ) + (c 2 : ℝ) * Real.pi = 0 :=
      (mul_eq_zero.mp hre').resolve_right hlog_pos.ne'
    have hc2 : c 2 = 0 := by
      by_contra hne
      have hpi_eq : Real.pi = ((-c 1 / c 2 : ℚ) : ℝ) := by
        have h2 : (c 2 : ℝ) ≠ 0 := by exact_mod_cast hne
        push_cast
        field_simp
        linarith
      exact irrational_pi.ne_rat (-c 1 / c 2) hpi_eq
    have hc1 : c 1 = 0 := by
      simp only [hc2, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact_mod_cast hlin
    fin_cases i <;> assumption
  have hlog_lt_pow : Real.log Real.pi < Real.pi ^ Real.pi := by
    have h1 : Real.log Real.pi < Real.pi :=
      (Real.log_le_sub_one_of_pos Real.pi_pos).trans_lt (by linarith)
    have h2 : Real.pi < Real.pi ^ Real.pi := by
      conv_lhs => rw [← Real.rpow_one Real.pi]
      exact Real.rpow_lt_rpow_of_exponent_lt hpi_gt_one hpi_gt_one
    exact h1.trans h2
  have hb_inj : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [b] at hij
    all_goals try rw [← Complex.ofReal_cpow Real.pi_pos.le] at hij
    all_goals first
      | rfl
      | (exfalso
         have him := congrArg Complex.im hij
         simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
           Complex.ofReal_im, mul_zero, one_mul, zero_add] at him
         linarith [Real.pi_pos])
      | (exfalso; have heq := Complex.ofReal_injective hij; linarith)
  have hexp0 : Complex.exp (z 0) = -1 := by
    simp [z, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hexp1 : Complex.exp (z 1) = (Real.pi : ℂ) := by
    simp [z, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have hexp2 : Complex.exp (z 2) = b 2 := by
    simp only [z, b, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le]
    ring_nf
  have hsub1 : Set.range b ⊆ Set.range z ∪ Set.range (Complex.exp ∘ z) := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨2, hexp2⟩
  let K := IntermediateField.adjoin (algebraicClosure ℚ ℂ) (Set.range b)
  have hI_mem : Complex.I ∈ K := by
    have hI_int : IsIntegral ℚ Complex.I :=
      ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C _ (by norm_num), by simp⟩
    exact K.algebraMap_mem ⟨Complex.I, mem_algebraicClosure_iff'.mpr hI_int⟩
  have hpi_mem : (Real.pi : ℂ) ∈ K := by
    have hb0 : b 0 ∈ K := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    have heq : (Real.pi : ℂ) = (-Complex.I) * b 0 := by
      simp [b]; ring_nf; simp
    rw [heq]
    exact K.mul_mem (K.neg_mem hI_mem) hb0
  have hsub2 : Set.range z ∪ Set.range (Complex.exp ∘ z) ⊆ K := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
      · exact K.mul_mem hpi_mem (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)
    · fin_cases i
      · change Complex.exp (z 0) ∈ K; rw [hexp0]; exact K.neg_mem (K.one_mem)
      · change Complex.exp (z 1) ∈ K; rw [hexp1]; exact hpi_mem
      · change Complex.exp (z 2) ∈ K; rw [hexp2]; exact IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
  have hind := hS 3 z b hz_li hb_inj hsub1 hsub2
  have htr : Transcendental ℚ (b 2) := hind.transcendental 2
  have hb2 : b 2 = algebraMap ℝ ℂ (Real.pi ^ Real.pi) := by
    simp [b, Complex.ofReal_cpow Real.pi_pos.le]
  rw [hb2, transcendental_algebraMap_iff Complex.ofReal_injective] at htr
  exact htr
