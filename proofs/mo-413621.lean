import OMAStatements.S_mo_413621

/-!
With `e = 1/(n+1)`, `a = (1 + i)/2`, `P = [[1,1,1],[0,e,a e],[0,0,e²]]` and `d = (e², i e², 0)`,
`A = P diag(d) P⁻¹ = [[e², (i-1)e, 0],[0, i e², (1-i)e/2],[0,0,0]] → 0`, while
`B = P diag(conj d) P⁻¹ = [[e², -(1+i)e, i-1],[0, -i e², -(1-i)e/2],[0,0,0]]` tends to the
nonzero matrix with `i - 1` in the corner. The other pair of sequences is constantly `0`.
-/

namespace OMA.P413621

open OMA.S_mo_413621 Matrix Filter
open scoped Topology

noncomputable def ε (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem ε_tendsto : Tendsto ε atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at h
  exact h

theorem ε_ne (n : ℕ) : ε n ≠ 0 := by
  unfold ε
  rw [Complex.ofReal_ne_zero]
  positivity

theorem star_ε (n : ℕ) : star (ε n) = ε n := Complex.conj_ofReal _

noncomputable def FA (z : ℂ) : M :=
  !![z ^ 2, (-1 + Complex.I) * z, 0; 0, Complex.I * z ^ 2, (1 - Complex.I) / 2 * z; 0, 0, 0]

noncomputable def FB (z : ℂ) : M :=
  !![z ^ 2, (-1 - Complex.I) * z, -1 + Complex.I; 0, -Complex.I * z ^ 2,
    -((1 - Complex.I) / 2 * z); 0, 0, 0]

noncomputable def FP (z : ℂ) : M :=
  !![1, 1, 1; 0, z, (1 + Complex.I) / 2 * z; 0, 0, z ^ 2]

theorem FA_cont : Continuous FA := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [FA] <;> fun_prop

theorem FB_cont : Continuous FB := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [FB] <;> fun_prop

noncomputable def Lt : M := !![0, 0, -1 + Complex.I; 0, 0, 0; 0, 0, 0]

theorem FA_zero : FA 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FA]

theorem FB_zero : FB 0 = Lt := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FB, Lt]

theorem Lt_ne : (0 : M) ≠ Lt := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [Lt, Complex.ext_iff] at this

theorem conj_image (z : ℂ) (hz : z ≠ 0) (hs : star z = z) : ConjImage (FA z) (FB z) := by
  refine ⟨FP z, ![z ^ 2, Complex.I * z ^ 2, 0], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [FP]
    exact hz
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FA, FP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring_nf
  · have hd : (fun j => star (![z ^ 2, Complex.I * z ^ 2, 0] j)) =
        ![z ^ 2, -Complex.I * z ^ 2, 0] := by
      funext j
      fin_cases j <;> simp [hs]
    rw [hd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FB, FP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring_nf

end OMA.P413621

open OMA.S_mo_413621 OMA.P413621 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨fun b n => if b then FA (ε n) else 0, fun b n => if b then FB (ε n) else 0,
    fun b => if b then Lt else 0, by simpa using Lt_ne, fun b => ?_⟩
  cases b
  · refine ⟨fun n => ⟨1, 0, by simp, by simp, by simp⟩, by simp, by simp⟩
  · refine ⟨fun n => by simpa using conj_image (ε n) (ε_ne n) (star_ε n), ?_, ?_⟩
    · have := (FA_cont.tendsto 0).comp ε_tendsto
      rw [FA_zero] at this
      simpa [Function.comp_def] using this
    · have := (FB_cont.tendsto 0).comp ε_tendsto
      rw [FB_zero] at this
      simpa [Function.comp_def] using this
