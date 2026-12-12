import OMAReductions.R_wp_sphere_packing_R1_H2_R2

open MeasureTheory

/-!
The rows 2e₀ and eᵢ - e₀ (i > 0), scaled by √2, generate precisely the desired
lattice. For covering we may prescribe parity while rounding one coordinate.
If its error could equal one, a second coordinate allows a strict improvement.
-/

private abbrev I := Fin 5
private abbrev V := EuclideanSpace ℝ I

private noncomputable def rows : Matrix I I ℝ := Matrix.of fun i j =>
  if j = 0 then (if i = 0 then 2 * Real.sqrt 2 else -Real.sqrt 2)
  else if i = j then Real.sqrt 2 else 0

private lemma determinant : rows.det = 8 * Real.sqrt 2 := by
  have ht : rows.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
    simp [rows, hj, hij.ne]
  rw [rows.det_of_isLowerTriangular ht]
  norm_num [Fin.prod_univ_succ, rows]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (2 * Real.sqrt 2 * ((Real.sqrt 2)^2 + 2)) * hs

private noncomputable def liftVec : (I → ℝ) ≃ₗ[ℝ] V :=
  (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm

private lemma lattice (b : Module.Basis I ℝ (I → ℝ)) (hb : ⇑b = rows.row) :
    (Submodule.span ℤ (Set.range (b.map liftVec)) : Set V) =
      {x | ∃ z : I → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i} := by
  have hv : ∀ i j, liftVec (b i) j = rows i j := by
    intro i j
    rw [hb]
    rfl
  ext x
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨![2*c 0-c 1-c 2-c 3-c 4, c 1, c 2, c 3, c 4], ⟨c 0, ?_⟩, ?_⟩
    · simp [Fin.sum_univ_succ]
      ring
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, hv, rows, zsmul_eq_mul] <;> simp +decide <;> ring!
  · rintro ⟨z, ⟨k, hk⟩, hx⟩
    simp [Fin.sum_univ_succ] at hk
    have hz : (z 0 : ℝ) = 2*k-z 1-z 2-z 3-z 4 := by
      exact_mod_cast (show z 0 = 2*k-z 1-z 2-z 3-z 4 by omega)
    refine ⟨![k, z 1, z 2, z 3, z 4], ?_⟩
    ext i
    rw [hx]
    fin_cases i <;> norm_num [Fin.sum_univ_succ, hv, rows, zsmul_eq_mul, hz] <;> simp +decide <;> ring!

private lemma domain_volume (b : Module.Basis I ℝ (I → ℝ)) (hb : ⇑b = rows.row) :
    (volume (ZSpan.fundamentalDomain (b.map liftVec))).toReal = 8 * Real.sqrt 2 := by
  have he : ZSpan.fundamentalDomain (b.map liftVec) =
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm ⁻¹' ZSpan.fundamentalDomain b := by
    rw [← ZSpan.map_fundamentalDomain]
    exact liftVec.toEquiv.image_eq_preimage_symm _
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp I).measure_preimage_equiv,
    ZSpan.volume_fundamentalDomain, hb]
  change (ENNReal.ofReal |rows.det|).toReal = _
  rw [determinant, abs_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Round with prescribed parity. Only an integer argument can give unit error. -/
private lemma prescribed (u : ℝ) (t : ℤ) :
    ∃ a : ℤ, Even (a + t) ∧ (u - a)^2 ≤ 1 ∧ (u ≠ round u → (u - a)^2 < 1) := by
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_sub_round u)
  by_cases h : Even (round u + t)
  · exact ⟨round u, h, by nlinarith, fun _ => by nlinarith⟩
  rw [Int.even_iff] at h
  rcases le_or_gt (round u : ℝ) u with hu|hu
  · refine ⟨round u + 1, Int.even_iff.mpr (by omega), ?_, ?_⟩
    · push_cast
      nlinarith
    · intro hn
      push_cast
      nlinarith [hu.lt_of_ne (Ne.symm hn)]
  · refine ⟨round u - 1, Int.even_iff.mpr (by omega), ?_, ?_⟩
    · push_cast
      nlinarith
    · intro _
      push_cast
      nlinarith

private lemma rounded (u : I → ℝ) :
    ∃ z : I → ℤ, Even (∑ i, z i) ∧ ∑ i, (u i - z i)^2 < 2 := by
  let c (i : I) := round (u i)
  have hc (i : I) : (u i - c i)^2 ≤ 1/4 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (abs_sub_round (u i))
    unfold c
    nlinarith
  by_cases h : u 0 = c 0
  · obtain ⟨a, ha, hu, _⟩ := prescribed (u 1) (c 0 + c 2 + c 3 + c 4)
    refine ⟨![c 0,a,c 2,c 3,c 4], ?_, ?_⟩
    · simpa [Fin.sum_univ_succ, add_assoc, add_comm, add_left_comm] using ha
    · simp [Fin.sum_univ_succ, h]
      linarith [hc 2, hc 3, hc 4]
  · obtain ⟨a, ha, _, hu⟩ := prescribed (u 0) (c 1 + c 2 + c 3 + c 4)
    refine ⟨![a,c 1,c 2,c 3,c 4], ?_, ?_⟩
    · simpa [Fin.sum_univ_succ, add_assoc] using ha
    · simp [Fin.sum_univ_succ]
      linarith [hu h, hc 1, hc 2, hc 3, hc 4]

private lemma covering (x : V) :
    ∃ y : V, (∃ z : I → ℤ, Even (∑ i, z i) ∧ ∀ i, y i = Real.sqrt 2 * z i) ∧
      dist x y < 2 := by
  let u (i : I) := x i / Real.sqrt 2
  obtain ⟨z, hz, h⟩ := rounded u
  let y : V := WithLp.toLp 2 (fun i => Real.sqrt 2 * (z i : ℝ))
  refine ⟨y, ⟨z, hz, fun _ => rfl⟩, ?_⟩
  have eq (i : I) : dist (x i) (y i)^2 = 2 * (u i - z i)^2 := by
    have hx : x i = Real.sqrt 2 * u i := (mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)).symm
    rw [Real.dist_eq, sq_abs, hx]
    change (Real.sqrt 2 * u i - Real.sqrt 2 * (z i : ℝ))^2 = _
    rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]
  have hd := EuclideanSpace.dist_sq_eq x y
  simp_rw [eq, ← Finset.mul_sum] at hd
  nlinarith

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H2_R2.H1 := by
  classical
  have h : LinearIndependent ℝ rows.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := rows) (by rw [determinant]; positivity)
  let b := basisOfPiSpaceOfLinearIndependent h
  have hb : ⇑b = rows.row := coe_basisOfPiSpaceOfLinearIndependent h
  exact ⟨b.map liftVec, lattice b hb, domain_volume b hb, covering⟩
