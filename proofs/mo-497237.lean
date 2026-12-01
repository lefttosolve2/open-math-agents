import OMAStatements.S_mo_497237

namespace OMA.P_mo_497237

open MeasureTheory OMA.S_mo_497237
open scoped BigOperators

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma volume_ellipsoid {n : ℕ} (c : E n) (A : E n ≃ₗ[ℝ] E n) :
    volume ((fun x : E n => c + A x) '' Metric.ball 0 1) =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume (Metric.ball (0 : E n) 1) := by
  have hcomp : (fun x : E n => c + A x) '' Metric.ball 0 1 =
      (fun y : E n => c + y) '' (A.toLinearMap '' Metric.ball 0 1) :=
    Set.image_comp (fun y : E n => c + y) A.toLinearMap (Metric.ball 0 1)
  have hpre : (fun y : E n => c + y) '' (A.toLinearMap '' Metric.ball 0 1) =
      (fun y : E n => -c + y) ⁻¹' (A.toLinearMap '' Metric.ball 0 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨-c + y, hy, by abel⟩
  rw [hcomp, hpre, MeasureTheory.measure_preimage_add, Measure.addHaar_image_linearMap]

private lemma volume_ellipsoid_toReal_pos {n : ℕ} (c : E n) (A : E n ≃ₗ[ℝ] E n) :
    0 < (volume ((fun x : E n => c + A x) '' Metric.ball 0 1)).toReal := by
  rw [volume_ellipsoid]
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := by
    intro h0
    have := LinearEquiv.det_coe_symm A
    have hmul := LinearMap.det_comp A.symm.toLinearMap A.toLinearMap
    rw [show A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id by ext x; simp,
      LinearMap.det_id, h0, mul_zero] at hmul
    exact one_ne_zero hmul
  have habs : 0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr hdet
  have hball_pos : 0 < volume (Metric.ball (0 : E n) 1) := Metric.measure_ball_pos volume 0 zero_lt_one
  have hball_lt : volume (Metric.ball (0 : E n) 1) < ⊤ := measure_ball_lt_top
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal habs.le]
  exact mul_pos habs (ENNReal.toReal_pos hball_pos.ne' hball_lt.ne)

private lemma volume_ellipsoid_lt_top {n : ℕ} (c : E n) (A : E n ≃ₗ[ℝ] E n) :
    volume ((fun x : E n => c + A x) '' Metric.ball 0 1) < ⊤ := by
  rw [volume_ellipsoid]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma linearEquiv_polar_decomp {n : ℕ} (Q : E n ≃ₗ[ℝ] E n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (E n)) (U : E n ≃ₗᵢ[ℝ] E n) (lam : Fin n → ℝ),
      (∀ i, 0 < lam i) ∧
      (∀ i, Q (b i) = lam i • U (b i)) := by
  let P : Module.End ℝ (E n) := LinearMap.adjoint Q.toLinearMap ∘ₗ Q.toLinearMap
  have hP_symm : P.IsSymmetric := by
    intro x y
    change inner ℝ (LinearMap.adjoint Q.toLinearMap (Q x)) y =
      inner ℝ x (LinearMap.adjoint Q.toLinearMap (Q y))
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]; rfl
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin n) ℝ (E n) := hP_symm.eigenvectorBasis hdim
  let μ : Fin n → ℝ := hP_symm.eigenvalues hdim
  have hPb : ∀ i : Fin n, P (b i) = μ i • b i := fun i => hP_symm.apply_eigenvectorBasis hdim i
  have hμ_pos : ∀ i : Fin n, 0 < μ i := by
    intro i
    have h1 : inner ℝ (Q (b i)) (Q (b i)) = μ i := by
      have hbi : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      calc inner ℝ (Q (b i)) (Q (b i))
          = inner ℝ (b i) (P (b i)) := by
              change inner ℝ (Q (b i)) (Q (b i)) =
                inner ℝ (b i) (LinearMap.adjoint Q.toLinearMap (Q (b i)))
              rw [LinearMap.adjoint_inner_right]; rfl
        _ = inner ℝ (b i) (μ i • b i) := by rw [hPb i]
        _ = μ i * inner ℝ (b i) (b i) := inner_smul_right _ _ _
        _ = μ i := by rw [hbi, mul_one]
    have hne : Q (b i) ≠ 0 := by
      intro h0
      have hb0 : b i = 0 := Q.injective (by simpa using h0)
      have h1' : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hb0, norm_zero] at h1'
      norm_num at h1'
    have hpos : 0 < ‖Q (b i)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [← real_inner_self_eq_norm_sq, h1] at hpos
    exact hpos
  let lam : Fin n → ℝ := fun i => Real.sqrt (μ i)
  have hlam_pos : ∀ i, 0 < lam i := fun i => Real.sqrt_pos.mpr (hμ_pos i)
  let v : Fin n → E n := fun i => (lam i)⁻¹ • Q (b i)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : inner ℝ (Q (b i)) (Q (b j)) = if i = j then μ i else 0 := by
      calc inner ℝ (Q (b i)) (Q (b j))
          = inner ℝ (b i) (P (b j)) := by
              change inner ℝ (Q (b i)) (Q (b j)) =
                inner ℝ (b i) (LinearMap.adjoint Q.toLinearMap (Q (b j)))
              rw [LinearMap.adjoint_inner_right]; rfl
        _ = inner ℝ (b i) (μ j • b j) := by rw [hPb j]
        _ = μ j * inner ℝ (b i) (b j) := inner_smul_right _ _ _
        _ = μ j * (if i = j then 1 else 0) := by rw [orthonormal_iff_ite.mp b.orthonormal]
        _ = if i = j then μ i else 0 := by split_ifs with hij <;> simp [hij]
    dsimp only [v]
    rw [inner_smul_left, inner_smul_right, hinner]
    simp only [starRingEnd_apply, star_trivial]
    split_ifs with hij
    · subst hij
      have hsq : lam i * lam i = μ i := Real.mul_self_sqrt (hμ_pos i).le
      have hne : lam i ≠ 0 := (hlam_pos i).ne'
      field_simp [hne]; linarith
    · simp
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [top_le_iff]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin, hdim]
  let bv : OrthonormalBasis (Fin n) ℝ (E n) := OrthonormalBasis.mk hv_ortho hv_span
  let U : E n ≃ₗᵢ[ℝ] E n := b.equiv bv (Equiv.refl (Fin n))
  refine ⟨b, U, lam, hlam_pos, fun i => ?_⟩
  have hUb : U (b i) = v i := by simp [U, bv]
  rw [hUb]
  dsimp only [v]
  rw [smul_smul, mul_inv_cancel₀ (hlam_pos i).ne', one_smul]

private noncomputable def diagEquiv {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : E n ≃ₗ[ℝ] E n :=
  b.toBasis.equivFun.trans
    ((LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i).ne').trans
      b.toBasis.equivFun.symm)

private lemma diagEquiv_apply_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (i : Fin n) :
    diagEquiv b d hd (b i) = d i • b i := by
  dsimp only [diagEquiv]
  simp only [LinearEquiv.trans_apply]
  apply b.toBasis.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply, map_smul]
  ext j
  change d j * b.toBasis.repr (b.toBasis i) j = d i * b.toBasis.repr (b.toBasis i) j
  rw [b.toBasis.repr_self]
  simp only [Finsupp.single_apply]
  split_ifs with hji
  · subst hji; rfl
  · simp

private lemma det_diagEquiv {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    LinearMap.det (diagEquiv b d hd).toLinearMap = ∏ i : Fin n, d i := by
  have hconj : (diagEquiv b d hd).toLinearMap =
      b.toBasis.equivFun.symm.toLinearMap.comp
        ((LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i).ne').toLinearMap.comp
          b.toBasis.equivFun.symm.symm.toLinearMap) := rfl
  rw [hconj, LinearMap.det_conj _ b.toBasis.equivFun.symm]
  have hmat : LinearMap.toMatrix'
      (LinearEquiv.piCongrRight fun i : Fin n => LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i).ne').toLinearMap =
      Matrix.diagonal d := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

private lemma abs_det_isometry {n : ℕ} (U : E n ≃ₗᵢ[ℝ] E n) :
    |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
  have hball : U.toLinearEquiv.toLinearMap '' Metric.ball (0 : E n) 1 = Metric.ball (0 : E n) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      refine ⟨U.symm y, ?_, by simp⟩
      simpa using hy
  have hvol := Measure.addHaar_image_linearMap volume U.toLinearEquiv.toLinearMap (Metric.ball (0 : E n) 1)
  rw [hball] at hvol
  have hpos : 0 < (volume (Metric.ball (0 : E n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have htoR := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at htoR
  nlinarith

end OMA.P_mo_497237

theorem OMA.solution : type_of% @OMA.S_mo_497237.main := by
  intro n Ω hΩ I J hI hJ
  refine ⟨hI, fun t0 ht0 t1 ht1 a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  obtain ⟨⟨c0, A0, hJ0⟩, hJ0_sub, _⟩ := hJ t0 ht0
  obtain ⟨⟨c1, A1, hJ1⟩, hJ1_sub, _⟩ := hJ t1 ht1
  have ht_mem : a * t0 + b * t1 ∈ I := hI ht0 ht1 ha hb hab
  obtain ⟨_, _, hJt_max⟩ := hJ (a * t0 + b * t1) ht_mem
  let Q : OMA.P_mo_497237.E n ≃ₗ[ℝ] OMA.P_mo_497237.E n := A1.trans A0.symm
  obtain ⟨bas, U, lam, hlam_pos, hQ_eq⟩ := OMA.P_mo_497237.linearEquiv_polar_decomp Q
  let S : OMA.P_mo_497237.E n ≃ₗ[ℝ] OMA.P_mo_497237.E n :=
    OMA.P_mo_497237.diagEquiv bas lam hlam_pos
  have hcomb_pos : ∀ i, 0 < a + b * lam i := fun i => by
    have := hlam_pos i; positivity
  let S' : OMA.P_mo_497237.E n ≃ₗ[ℝ] OMA.P_mo_497237.E n :=
    OMA.P_mo_497237.diagEquiv bas (fun i => a + b * lam i) hcomb_pos
  have hQ_decomp : Q.toLinearMap = U.toLinearEquiv.toLinearMap.comp S.toLinearMap := by
    apply bas.toBasis.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      OrthonormalBasis.coe_toBasis]
    rw [OMA.P_mo_497237.diagEquiv_apply_basis, map_smul, hQ_eq i]
  have hA1_eq : A1.toLinearMap = (A0.toLinearMap.comp U.toLinearEquiv.toLinearMap).comp S.toLinearMap := by
    have h1 : A1.toLinearMap = A0.toLinearMap.comp Q.toLinearMap := by
      ext x; simp [Q]
    rw [h1, hQ_decomp, LinearMap.comp_assoc]
  have hS'_eq : ∀ u : OMA.P_mo_497237.E n, S' u = a • u + b • S u := by
    have hlin : S'.toLinearMap = a • LinearMap.id + b • S.toLinearMap := by
      apply bas.toBasis.ext
      intro i
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis]
      rw [OMA.P_mo_497237.diagEquiv_apply_basis, OMA.P_mo_497237.diagEquiv_apply_basis,
        add_smul, mul_smul]
    intro u
    exact congrArg (fun L : OMA.P_mo_497237.E n →ₗ[ℝ] OMA.P_mo_497237.E n => L u) hlin
  let A' : OMA.P_mo_497237.E n ≃ₗ[ℝ] OMA.P_mo_497237.E n := S'.trans (U.toLinearEquiv.trans A0)
  let c' : OMA.P_mo_497237.E n := a • c0 + b • c1
  let E' : Set (OMA.P_mo_497237.E n) := (fun x => c' + A' x) '' Metric.ball 0 1
  have hE'_ell : OMA.S_mo_497237.IsEllipsoid E' := ⟨c', A', rfl⟩
  have hE'_sub : E' ⊆ OMA.S_mo_497237.slice Ω (a * t0 + b * t1) := by
    rintro _ ⟨u, hu, rfl⟩
    have hUu : U u ∈ Metric.ball (0 : OMA.P_mo_497237.E n) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    have hp0 : (c0 + A0 (U u), t0) ∈ Ω := hJ0_sub (by rw [hJ0]; exact ⟨U u, hUu, rfl⟩)
    have hp1 : (c1 + A1 u, t1) ∈ Ω := hJ1_sub (by rw [hJ1]; exact ⟨u, hu, rfl⟩)
    have hconv := hΩ hp0 hp1 ha hb hab
    have hcoord : c' + A' u = a • (c0 + A0 (U u)) + b • (c1 + A1 u) := by
      have hA'u : A' u = A0 (U (S' u)) := rfl
      have hA1u : A1 u = A0 (U (S u)) := by
        simpa using congrArg (fun L : OMA.P_mo_497237.E n →ₗ[ℝ] OMA.P_mo_497237.E n => L u) hA1_eq
      rw [hA'u, hS'_eq u, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hA1u]
      dsimp only [c']
      rw [smul_add, smul_add]
      abel
    have hpair : (c' + A' u, a * t0 + b * t1) = a • (c0 + A0 (U u), t0) + b • (c1 + A1 u, t1) := by
      ext
      · exact congrFun (congrArg WithLp.ofLp hcoord) _
      · simp [smul_eq_mul]
    show (c' + A' u, a * t0 + b * t1) ∈ Ω
    rw [hpair]; exact hconv
  have hvol_le : MeasureTheory.volume E' ≤ MeasureTheory.volume (J (a * t0 + b * t1)) :=
    hJt_max E' hE'_ell hE'_sub
  obtain ⟨ct, At, hJt⟩ := (hJ (a * t0 + b * t1) ht_mem).1
  have hvol_t_lt : MeasureTheory.volume (J (a * t0 + b * t1)) < ⊤ := by
    rw [hJt]; exact OMA.P_mo_497237.volume_ellipsoid_lt_top ct At
  have hvol_t_pos : 0 < (MeasureTheory.volume (J (a * t0 + b * t1))).toReal := by
    rw [hJt]; exact OMA.P_mo_497237.volume_ellipsoid_toReal_pos ct At
  have hvol_0_pos : 0 < (MeasureTheory.volume (J t0)).toReal := by
    rw [hJ0]; exact OMA.P_mo_497237.volume_ellipsoid_toReal_pos c0 A0
  have hvol_1_pos : 0 < (MeasureTheory.volume (J t1)).toReal := by
    rw [hJ1]; exact OMA.P_mo_497237.volume_ellipsoid_toReal_pos c1 A1
  have hvol_E'_pos : 0 < (MeasureTheory.volume E').toReal :=
    OMA.P_mo_497237.volume_ellipsoid_toReal_pos c' A'
  have htoReal_le : (MeasureTheory.volume E').toReal ≤ (MeasureTheory.volume (J (a * t0 + b * t1))).toReal :=
    ENNReal.toReal_mono hvol_t_lt.ne hvol_le
  have hB_pos : 0 < (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hvol0 : (MeasureTheory.volume (J t0)).toReal =
      |LinearMap.det A0.toLinearMap| * (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal := by
    rw [hJ0, OMA.P_mo_497237.volume_ellipsoid, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hvol1 : (MeasureTheory.volume (J t1)).toReal =
      |LinearMap.det A0.toLinearMap| * (∏ i : Fin n, lam i) *
        (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal := by
    rw [hJ1, OMA.P_mo_497237.volume_ellipsoid, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      hA1_eq, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
      OMA.P_mo_497237.abs_det_isometry U, mul_one, OMA.P_mo_497237.det_diagEquiv,
      abs_of_pos (Finset.prod_pos fun i _ => hlam_pos i)]
  have hvolE' : (MeasureTheory.volume E').toReal =
      |LinearMap.det A0.toLinearMap| * (∏ i : Fin n, (a + b * lam i)) *
        (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal := by
    have hA'_comp : A'.toLinearMap = (A0.toLinearMap.comp U.toLinearEquiv.toLinearMap).comp S'.toLinearMap := by
      ext x; rfl
    rw [OMA.P_mo_497237.volume_ellipsoid, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      hA'_comp, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
      OMA.P_mo_497237.abs_det_isometry U, mul_one, OMA.P_mo_497237.det_diagEquiv,
      abs_of_pos (Finset.prod_pos fun i _ => hcomb_pos i)]
  have hprod_ge : (∏ i : Fin n, lam i) ^ b ≤ ∏ i : Fin n, (a + b * lam i) := by
    rw [← Real.finsetProd_rpow Finset.univ lam (fun i _ => (hlam_pos i).le)]
    apply Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hlam_pos i).le b)
    intro i _
    have ham := Real.geom_mean_le_arith_mean2_weighted ha hb zero_le_one (hlam_pos i).le hab
    simpa [Real.one_rpow] using ham
  have hdetA0_pos : 0 < |LinearMap.det A0.toLinearMap| := by
    have h1 := hvol_0_pos; rw [hvol0] at h1
    exact pos_of_mul_pos_left h1 hB_pos.le
  have hlog_E' : Real.log (MeasureTheory.volume E').toReal ≥
      a * Real.log (MeasureTheory.volume (J t0)).toReal +
      b * Real.log (MeasureTheory.volume (J t1)).toReal := by
    have hprod_pos : 0 < ∏ i : Fin n, lam i := Finset.prod_pos fun i _ => hlam_pos i
    have hprod'_pos : 0 < ∏ i : Fin n, (a + b * lam i) := Finset.prod_pos fun i _ => hcomb_pos i
    have hlog_prod : b * Real.log (∏ i : Fin n, lam i) ≤ Real.log (∏ i : Fin n, (a + b * lam i)) := by
      rw [← Real.log_rpow hprod_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hprod_pos b) hprod_ge
    rw [ge_iff_le, hvol0, hvol1, hvolE',
      Real.log_mul hdetA0_pos.ne' hB_pos.ne',
      Real.log_mul (mul_pos hdetA0_pos hprod_pos).ne' hB_pos.ne',
      Real.log_mul hdetA0_pos.ne' hprod_pos.ne',
      Real.log_mul (mul_pos hdetA0_pos hprod'_pos).ne' hB_pos.ne',
      Real.log_mul hdetA0_pos.ne' hprod'_pos.ne']
    have hlin : a * (Real.log |LinearMap.det A0.toLinearMap| + Real.log (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal) +
        b * (Real.log |LinearMap.det A0.toLinearMap| + Real.log (∏ i : Fin n, lam i) +
          Real.log (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal) =
        Real.log |LinearMap.det A0.toLinearMap| + b * Real.log (∏ i : Fin n, lam i) +
        Real.log (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal := by
      linear_combination (Real.log |LinearMap.det A0.toLinearMap| +
        Real.log (MeasureTheory.volume (Metric.ball (0 : OMA.P_mo_497237.E n) 1)).toReal) * hab
    linarith
  have hlog_le : Real.log (MeasureTheory.volume E').toReal ≤
      Real.log (MeasureTheory.volume (J (a * t0 + b * t1))).toReal :=
    Real.log_le_log hvol_E'_pos htoReal_le
  simp only [smul_eq_mul]
  linarith
