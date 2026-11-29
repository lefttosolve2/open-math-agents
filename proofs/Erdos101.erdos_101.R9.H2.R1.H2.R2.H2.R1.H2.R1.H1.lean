import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro S hcard hbound
  let E := Pi.basisFun ℝ (Fin 3)
  have pairing (B : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ))
      (f : Module.Dual ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
      (B.dualBasis.equivFun f) 0 * (B.equivFun v) 0 +
      (B.dualBasis.equivFun f) 1 * (B.equivFun v) 1 +
      (B.dualBasis.equivFun f) 2 * (B.equivFun v) 2 = f v := by
    have h := congrArg f (B.sum_equivFun v)
    simpa only [map_add, map_sum, map_smul, smul_eq_mul, Fin.sum_univ_three, B.dualBasis_equivFun, mul_comm] using h
  have standard (f : Module.Dual ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :=
    pairing E f v
  simp only [E, Pi.basisFun_equivFun, LinearEquiv.refl_apply] at standard
  have hs : ⊤ ≤ Submodule.span ℝ (S : Set (Fin 3 → ℝ)) := by
    by_contra h
    obtain ⟨f, hf, hk⟩ := (Submodule.span ℝ (S : Set (Fin 3 → ℝ))).exists_le_ker_of_lt_top
      (lt_of_le_not_ge le_top h)
    let w := E.dualBasis.equivFun f
    have hw : w ≠ 0 := E.dualBasis.equivFun.map_ne_zero_iff.mpr hf
    have bound := hbound w hw
    have heq : (S.filter fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) = S := by
      apply Finset.filter_true_of_mem
      intro v hv
      exact (standard f v).trans (hk (Submodule.subset_span hv))
    rw [heq, hcard] at bound
    omega
  let A := Module.Basis.ofSpan hs
  let e := A.indexEquiv E
  let B := A.reindex e
  refine ⟨B.equivFun, E.dualBasis.equivFun.symm.trans B.dualBasis.equivFun, ?_, ?_⟩
  · intro w v
    let f := E.dualBasis.equivFun.symm w
    exact (pairing B f v).trans (by simpa only [f, E, LinearEquiv.apply_symm_apply] using (standard f v).symm)
  · intro i
    refine Finset.mem_image.mpr ⟨B i, ?_, ?_⟩
    · exact Module.Basis.ofSpan_subset hs ⟨e.symm i, (A.reindex_apply e i).symm⟩
    · ext j
      simp [Pi.single_apply, eq_comm]
