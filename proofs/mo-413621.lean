import OMAStatements.S_mo_413621
import Mathlib

private noncomputable def Amat413621 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (r : ℂ), 0; 0, (r : ℂ) ^ 2, (r : ℂ); 0, 0, (r : ℂ) ^ 2 * (1 + Complex.I)]

private noncomputable def Bmat413621 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (r : ℂ), -1 + Complex.I; 0, (r : ℂ) ^ 2, -(r : ℂ); 0, 0, (r : ℂ) ^ 2 * (1 - Complex.I)]

private noncomputable def Pmat413621 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1; 0, (r : ℂ), (r : ℂ) * (1 + Complex.I); 0, 0, (r : ℂ) ^ 2 * (Complex.I - 1)]

private noncomputable def dvec413621 (r : ℝ) : Fin 3 → ℂ :=
  ![0, (r : ℂ) ^ 2, (r : ℂ) ^ 2 * (1 + Complex.I)]

private lemma conj_413621 (r : ℝ) (hr : r ≠ 0) :
    OMA.S_mo_413621.ConjImage (Amat413621 r) (Bmat413621 r) := by
  refine ⟨Pmat413621 r, dvec413621 r, ?_, ?_, ?_⟩
  · have hdet : (Pmat413621 r).det = (r : ℂ) ^ 3 * (Complex.I - 1) := by
      rw [Matrix.det_fin_three]
      simp [Pmat413621]
      ring
    rw [hdet]
    refine mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hr)) ?_
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Amat413621, Pmat413621, dvec413621, Matrix.mul_apply, Fin.sum_univ_three,
        Complex.ext_iff, pow_two, pow_succ] <;>
      (try constructor) <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bmat413621, Pmat413621, dvec413621, Matrix.mul_apply, Fin.sum_univ_three,
        Complex.ext_iff, pow_two, pow_succ] <;>
      (try constructor) <;> ring

private lemma contA_413621 : Continuous Amat413621 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Amat413621] <;> fun_prop

private lemma contB_413621 : Continuous Bmat413621 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Bmat413621] <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  have hs : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hA0 : Amat413621 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Amat413621]
  refine ⟨fun b n => if b = true then Amat413621 (1 / ((n : ℝ) + 1)) else 0,
    fun b n => if b = true then Bmat413621 (1 / ((n : ℝ) + 1)) else 0,
    fun b => if b = true then Bmat413621 0 else 0, ?_, ?_⟩
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [Bmat413621, Complex.ext_iff] at h02
  · intro b
    cases b
    · refine ⟨fun n => ⟨1, 0, by simp, by simp, by simp⟩, ?_, ?_⟩
      · simp only [Bool.false_eq_true, if_false]
        exact tendsto_const_nhds
      · simp only [Bool.false_eq_true, if_false]
        exact tendsto_const_nhds
    · refine ⟨fun n => ?_, ?_, ?_⟩
      · show OMA.S_mo_413621.ConjImage (Amat413621 (1 / ((n : ℝ) + 1)))
          (Bmat413621 (1 / ((n : ℝ) + 1)))
        exact conj_413621 _ (by positivity)
      · have ht := (contA_413621.tendsto 0).comp hs
        rw [hA0] at ht
        show Filter.Tendsto (fun n : ℕ => Amat413621 (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0)
        exact ht
      · have ht := (contB_413621.tendsto 0).comp hs
        show Filter.Tendsto (fun n : ℕ => Bmat413621 (1 / ((n : ℝ) + 1))) Filter.atTop
          (nhds (Bmat413621 0))
        exact ht
