import OMAStatements.S_mo_297087

open OMA.S_mo_297087

namespace OMA.P_mo_297087

@[local simp] theorem base_conn (q : Coordinates 2) (i j k : Fin 2) :
    connectionCoefficient baseLengths q i j k = 0 := by
  simp [connectionCoefficient, frameBracket, partialDerivative, baseLengths]

@[local simp] theorem length_zero (i : Fin 3) : totalLengths i 0 = 1 := by
  simp [totalLengths]

@[local simp] theorem pd_zero (i j : Fin 3) :
    partialDerivative (totalLengths i) j 0 = if i = 2 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [partialDerivative, totalLengths, Function.update, Real.deriv_exp]

@[local simp] theorem conn_zero (i j k : Fin 3) :
    connectionCoefficient totalLengths 0 i j k =
      if i = 2 ∧ j = 2 ∧ k = 0 then -1 else
      if i = 2 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) [connectionCoefficient, frameBracket] <;> norm_num

def spin : Spinor := ![1, 0]

theorem base_harmonic (q : Coordinates 2) :
    dirac baseLengths baseGamma (fun _ => spin) q = 0 := by
  simp [dirac, base_conn, show (fun _ : Fin 2 => (0 : ℂ)) = 0 from rfl]

theorem total_nonzero : dirac totalLengths gamma (fun _ => spin) 0 ≠ 0 := by
  intro h
  have he := congrArg (fun v : Spinor => (v 0).im) h
  simp (disch := decide) [dirac, conn_zero, Fin.sum_univ_three,
    show (fun _ : Fin 2 => (0 : ℂ)) = 0 from rfl] at he
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gamma, spin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.div_re, Complex.div_im] at he

end OMA.P_mo_297087

theorem OMA.solution : type_of% @OMA.S_mo_297087.main := by
  open OMA.P_mo_297087 in
  refine ⟨?_, ?_, fun _ => spin, contDiff_const, base_harmonic, 0, ?_⟩
  · intro q
    funext i
    fin_cases i <;> rfl
  · intro p
    have h0 : (0 : Fin 3) ≠ 2 := by decide
    have h1 : (1 : Fin 3) ≠ 2 := by decide
    simp [totalLengths, baseLengths, h0, h1, Real.exp_pos]
  · exact total_nonzero
