import OMAStatements.S_mo_293228

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial OMA.S_mo_293228
open scoped NNReal ENNReal

namespace OMA.P_mo_293228

noncomputable section

private def M (x : ℝ) : Mat := base + x • slopeMatrix

private lemma matrix_entries (x : ℝ) : M x = !![2, 4 * (x : ℂ); 4 * (x : ℂ), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, base, slopeMatrix, Complex.real_smul, mul_comm]

private lemma F_coords (x : ℝ) : (F x).toLinearMap = coord (M x) := by
  change coord base + x • coord slopeMatrix = coord (base + x • slopeMatrix)
  rw [map_add]
  congr 1
  exact ((coord.toLinearMap.restrictScalars ℝ).map_smul x slopeMatrix).symm

private lemma product_poly (x y : ℝ) : poly (F x * F y) = (M x * M y).charpoly := by
  change ((F x).toLinearMap * (F y).toLinearMap).charpoly = _
  rw [F_coords, F_coords, ← map_mul]
  apply Matrix.charpoly_toLin

private lemma F_mixed (x : ℝ) : SpinOne (F x) := by
  have hh : (M x).IsHermitian := by
    rw [matrix_entries]
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hdet : (M x).det = ((-2 - 16 * x^2 : ℝ) : ℂ) := by
    rw [matrix_entries, Matrix.det_fin_two]
    norm_num
    ring
  have hnegative : hh.eigenvalues 0 * hh.eigenvalues 1 < 0 := by
    have hd := hh.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two, hdet] at hd
    change ((-2 - 16 * x^2 : ℝ) : ℂ) = (hh.eigenvalues 0 : ℂ) * (hh.eigenvalues 1 : ℂ) at hd
    have hr : -2 - 16 * x^2 = hh.eigenvalues 0 * hh.eigenvalues 1 := by exact_mod_cast hd
    rw [← hr]
    nlinarith [sq_nonneg x]
  have hp : poly (F x) = (X - C (hh.eigenvalues 0 : ℂ)) * (X - C (hh.eigenvalues 1 : ℂ)) := by
    unfold poly
    rw [F_coords, show (coord (M x)).charpoly = (M x).charpoly from Matrix.charpoly_toLin _ _,
      hh.charpoly_eq, Fin.prod_univ_two]
    rfl
  refine ⟨?_, ?_⟩
  · rw [F_coords]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
  · rcases mul_neg_iff.mp hnegative with h | h
    · exact ⟨_, _, h.1, h.2, hp⟩
    · exact ⟨_, _, h.2, h.1, hp.trans (mul_comm _ _)⟩

private lemma F_admissible (x : ℝ) : Admissible (F x) := by
  obtain ⟨hs, p, q, hp, hq, hpoly⟩ := F_mixed x
  exact ⟨hs, p, q, hp.le, hq.le, hpoly⟩

private lemma slope_norm_pos : 0 < ‖matrixOperator slopeMatrix‖ := by
  rw [norm_pos_iff]
  intro h
  have hh : coord slopeMatrix = coord (0 : Mat) := by
    change (matrixOperator slopeMatrix).toLinearMap = _
    rw [h, map_zero]
    rfl
  have hn := congrFun (congrFun (coord.injective hh) (0 : Fin 2)) (1 : Fin 2)
  norm_num [slopeMatrix] at hn

private lemma F_scaled (x y : ℝ) :
    dist (F x) (F y) = ‖matrixOperator slopeMatrix‖ * dist x y := by
  rw [dist_eq_norm, Real.dist_eq]
  unfold F
  rw [add_sub_add_left_eq_sub, ← sub_smul x y (matrixOperator slopeMatrix), norm_smul,
    Real.norm_eq_abs, mul_comm]

private lemma F_lipschitz : LipschitzWith ‖matrixOperator slopeMatrix‖₊ F :=
  LipschitzWith.of_dist_le_mul fun x y => le_of_eq (F_scaled x y)

private lemma F_antilipschitz : AntilipschitzWith ‖matrixOperator slopeMatrix‖₊⁻¹ F := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [F_scaled, NNReal.coe_inv, ← mul_assoc]
  change dist x y ≤ ‖matrixOperator slopeMatrix‖⁻¹ * ‖matrixOperator slopeMatrix‖ * dist x y
  rw [inv_mul_cancel₀ slope_norm_pos.ne', one_mul]

private lemma coin_singleton (b : Bool) : 0 < fairCoin {b} := by
  cases b <;> norm_num [fairCoin, bernoulliMeasure_apply, unitInterval.symm, unitInterval.toNNReal] <;>
    exact ENNReal.coe_pos.mpr (by change (0 : ℝ) < 1 / 2; norm_num)

private lemma coin_open {U : Set (ℕ → Bool)} (hU : IsOpen U) (hUn : U.Nonempty) :
    0 < coinPath U := by
  classical
  obtain ⟨b, hb⟩ := hUn
  have hnb := hU.mem_nhds hb
  rw [nhds_pi, Filter.mem_pi] at hnb
  obtain ⟨J, hJ, V, hV, hVU⟩ := hnb
  have hsub : Set.pi (↑hJ.toFinset : Set ℕ) (fun i => {b i}) ⊆ U := by
    intro b' hb'
    apply hVU
    intro i hi
    have hbi : b' i = b i := hb' i (by simpa using hi)
    exact hbi.symm ▸ mem_of_mem_nhds (hV i)
  apply lt_of_lt_of_le _ (measure_mono hsub)
  unfold coinPath
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (coin_singleton (b i)).ne')

private lemma decode_cont : Continuous decode :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

private lemma decode_range : range decode = cantorSet := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact (cantorSetHomeomorphNatToBool.symm b).property
  · intro hx
    refine ⟨cantorSetHomeomorphNatToBool ⟨x, hx⟩, ?_⟩
    simp [decode]

private lemma full_support : (Measure.map (F ∘ decode) coinPath).support = F '' cantorSet := by
  have hm := (F_lipschitz.continuous.comp decode_cont).measurable
  have hc : IsClosed (F '' cantorSet) := (isCompact_cantorSet.image F_lipschitz.continuous).isClosed
  have hr : range (F ∘ decode) = F '' cantorSet := by rw [range_comp, decode_range]
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed hc
    change ∀ᵐ T ∂(Measure.map (F ∘ decode) coinPath), T ∈ F '' cantorSet
    rw [ae_iff]
    change Measure.map (F ∘ decode) coinPath ((F '' cantorSet)ᶜ) = 0
    rw [Measure.map_apply hm hc.isOpen_compl.measurableSet]
    have he : (F ∘ decode) ⁻¹' (F '' cantorSet)ᶜ = ∅ := by
      rw [← hr]
      simp
    simp [he]
  · rw [← hr]
    rintro _ ⟨b, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hb hU
    rw [Measure.map_apply hm hU.measurableSet]
    exact coin_open (hU.preimage (F_lipschitz.continuous.comp decode_cont)) ⟨b, hb⟩

private lemma quarter_product : poly (F 0 * F (1 / 4)) = (X - C 2) * (X - C 3) := by
  rw [product_poly, Matrix.charpoly_fin_two]
  have h : M 0 * M (1 / 4) = !![(4 : ℂ), 2; -1, 1] := by
    rw [matrix_entries, matrix_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num
  have hsum : C (5 : ℂ) = C 2 + C 3 := by rw [← map_add]; norm_num
  have hmul : C (6 : ℂ) = C 2 * C 3 := by rw [← map_mul]; norm_num
  rw [hsum, hmul]
  ring

private lemma three_quarter_product :
    ∃ z : ℂ, z.im ≠ 0 ∧ poly (F 0 * F (3 / 4)) = (X - C z) * (X - C (star z)) := by
  let z : ℂ := ⟨5/2, Real.sqrt 63/2⟩
  have hs : Real.sqrt 63 ^ 2 = (63 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 63 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨z, by change Real.sqrt 63 / 2 ≠ 0; positivity, ?_⟩
  rw [product_poly, Matrix.charpoly_fin_two]
  have h : M 0 * M (3 / 4) = !![(4 : ℂ), 6; -3, 1] := by
    rw [matrix_entries, matrix_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hsum : z + star z = 5 := by apply Complex.ext <;> simp [z]
  have hmul : z * star z = 22 := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> nlinarith
  norm_num
  calc
    _ = X^2 - C (z + star z) * X + C (z * star z) := by rw [hsum, hmul]
    _ = _ := by
      simp only [map_add, map_mul]
      change X^2 - (C z + C (star z)) * X + C z * C (star z) =
        (X - C z) * (X - C (star z))
      ring

end

end OMA.P_mo_293228

open OMA.P_mo_293228

theorem OMA.solution : type_of% @OMA.S_mo_293228.main := by
  refine ⟨F_mixed, ⟨_, slope_norm_pos, F_scaled⟩, ?_, ?_, ?_⟩
  · let G : (ℕ → Bool) → {T : Operator // Admissible T} := fun b => ⟨F (decode b), F_admissible _⟩
    have hG : Measurable G := (F_lipschitz.continuous.comp decode_cont).measurable.subtype_mk
    let _ : IsProbabilityMeasure coinPath := by unfold coinPath; infer_instance
    refine ⟨Measure.map G coinPath, ⟨by rw [Measure.map_apply hG MeasurableSet.univ]; simp⟩, ?_⟩
    rw [Measure.map_map measurable_subtype_coe hG]
    refine ⟨rfl, full_support, ?_⟩
    rw [show Subtype.val ∘ G = F ∘ decode from rfl, full_support]
    exact le_antisymm (F_lipschitz.dimH_image_le _) (F_antilipschitz.le_dimH_image _)
  · exact ⟨0, zero_mem_cantorSet, 1 / 4, quarter_mem_cantorSet, by norm_num, quarter_product⟩
  · have h34 : (3 / 4 : ℝ) ∈ cantorSet := by
      simp only [cantorSet, mem_iInter]
      exact fun n => (quarters_mem_preCantorSet n).2
    exact ⟨0, zero_mem_cantorSet, 3 / 4, h34, by norm_num, three_quarter_product⟩
