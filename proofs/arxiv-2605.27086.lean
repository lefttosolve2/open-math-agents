import OMAStatements.S_arxiv_2605_27086

open BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_27086.main := by
  intro d hd r hr A hA hdet
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let w : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
  let z : Fin d → ℝ := hA.isHermitian.eigenvalues
  have hw (i : Fin d) (_ : i ∈ Finset.univ) : 0 < w i := inv_pos.mpr hd'
  have hw_sum : ∑ i, w i = 1 := by
    simp [w, nsmul_eq_mul, hd'.ne']
  have hz (i : Fin d) (_ : i ∈ Finset.univ) : 0 ≤ z i := (hA.eigenvalues_pos i).le
  have hprod : A.det = ∏ i, z i := hA.isHermitian.det_eq_prod_eigenvalues
  have hsum : A.trace = ∑ i, z i := hA.isHermitian.trace_eq_sum_eigenvalues
  have hgeom : ∏ i, z i ^ w i = r ^ (2 / (d : ℝ)) := by
    change (∏ i, z i ^ (d : ℝ)⁻¹) = _
    rw [Real.finsetProd_rpow _ _ hz, ← hprod, hdet,
      ← Real.rpow_natCast_mul hr.le, div_eq_mul_inv]
    norm_num
  have harith : ∑ i, w i * z i = A.trace / (d : ℝ) := by
    change (∑ i, (d : ℝ)⁻¹ * z i) = _
    rw [← Finset.mul_sum, ← hsum, div_eq_mul_inv, mul_comm]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z
    (fun i hi => (hw i hi).le) hw_sum hz
  rw [hgeom, harith, le_div_iff₀ hd', mul_comm] at hamgm
  refine ⟨hamgm, ?_⟩
  constructor
  · intro htrace
    have havg : ∑ i, w i * z i = r ^ (2 / (d : ℝ)) := by
      rw [harith, div_eq_iff hd'.ne', htrace, mul_comm]
    have heq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos'
      Finset.univ w z hw hw_sum hz).mp (hgeom.trans havg.symm)
    have hz_const : z = fun _ => r ^ (2 / (d : ℝ)) := by
      funext i
      rw [heq i (Finset.mem_univ i), havg]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
        r ^ (2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.smul_one_eq_diagonal, RCLike.ofReal_real_eq_id]
      exact congrArg Matrix.diagonal hz_const
    calc
      A = _ := hA.isHermitian.spectral_theorem
      _ = _ := by rw [hdiag, map_smul, map_one]
  · intro h
    rw [h, Matrix.trace_smul, Matrix.trace_one]
    simp [mul_comm]
