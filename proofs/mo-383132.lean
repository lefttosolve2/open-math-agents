import OMAStatements.S_mo_383132

open Matrix Unitary OMA.S_mo_383132

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  let d := pooled s h.eigenvalues
  let C := conjStarAlgAut ℝ _ U
  let B := C (diagonal d)
  change B.PosDef ∧ (∀ i ∈ s, ∀ j ∈ s, d i = d j) ∧
    ((B - A) * (B - A)).trace = ∑ i, (d i - h.eigenvalues i)^2
  have hd (i : Fin n) : 0 < d i := by
    by_cases hi : i ∈ s
    · have hsum : 0 < ∑ j ∈ s, h.eigenvalues j :=
        Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs
      simpa [d, pooled, hi] using div_pos hsum (by exact_mod_cast hs.card_pos)
    · simpa [d, pooled, hi] using hA.eigenvalues_pos i
  have hB : B.PosDef := by
    have hdiag : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
    simpa [B, C, isUnit_coe.posDef_star_right_conjugate_iff] using hdiag
  have hA' : C (diagonal h.eigenvalues) = A := by
    simpa [C, U, Function.comp_def] using h.spectral_theorem.symm
  refine ⟨hB, fun i hi j hj => by simp [d, pooled, hi, hj], ?_⟩
  change ((C (diagonal d) - A) * (C (diagonal d) - A)).trace = _
  calc
    _ = ((C (diagonal d) - C (diagonal h.eigenvalues)) *
      (C (diagonal d) - C (diagonal h.eigenvalues))).trace :=
      congrArg (fun M => ((C (diagonal d) - M) * (C (diagonal d) - M)).trace) hA'.symm
    _ = _ := ?_
  rw [← map_sub, ← map_mul, diagonal_sub, diagonal_mul_diagonal]
  change (C (diagonal fun i => (d i - h.eigenvalues i) * (d i - h.eigenvalues i))).trace = _
  rw [show ∀ M : Matrix (Fin n) (Fin n) ℝ, (C M).trace = M.trace from by
    intro M
    rw [show C M = (↑U : Matrix (Fin n) (Fin n) ℝ) * M * star (↑U : Matrix (Fin n) (Fin n) ℝ) by
      simp [C, conjStarAlgAut_apply], trace_mul_cycle]
    simp]
  simp [trace_diagonal, pow_two]
