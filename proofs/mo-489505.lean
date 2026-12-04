import OMAStatements.S_mo_489505

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_489505

abbrev G := Grassmannian 2 1
abbrev A := AffineGrassmannian 2 1
abbrev E := Euclid (2 - 1)

lemma real_measure_pos : 0 < Measure.hausdorffMeasure 1 (Set.Icc (0 : ℝ) 1) := by
  rw [hausdorffMeasure_real, Real.volume_Icc]
  norm_num

lemma base_measure_pos : 0 < Measure.hausdorffMeasure 1 (Set.univ : Set G) := by
  let u : Euclid 2 := EuclideanSpace.single 0 1
  let v : Euclid 2 := EuclideanSpace.single 1 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hu : ‖u‖ = 1 := by simp [u]
  have huu : inner ℝ u u = 1 := by simp [hu]
  have hvv : inner ℝ v v = 1 := by simp [v]
  have huv : inner ℝ u v = 0 := by simp [u, v, EuclideanSpace.inner_single_left, EuclideanSpace.single, h01]
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  let g : G → ℝ := fun P => inner ℝ u (P.val u)
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun P Q => ?_
    change dist (inner ℝ u (P.val u)) (inner ℝ u (Q.val u)) ≤ (↑(1 : NNReal) : ℝ) * dist P.val Q.val
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
    calc
      _ ≤ ‖u‖ * ‖(P.val - Q.val) u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P.val - Q.val‖ := by
        simpa [hu] using (P.val - Q.val).le_opNorm u
      _ = _ := by simp
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ g '' Set.univ := by
    intro y hy
    let a := Real.sqrt y
    let b := Real.sqrt (1 - y)
    let w := a • u + b • v
    have ha : a ^ 2 = y := Real.sq_sqrt hy.1
    have hb : b ^ 2 = 1 - y := Real.sq_sqrt (sub_nonneg.mpr hy.2)
    have hww : inner ℝ w w = 1 := by
      simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huu, huv, hvu, hvv]
      nlinarith
    have hw : ‖w‖ = 1 := by rw [norm_eq_sqrt_real_inner, hww, Real.sqrt_one]
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    let V := Submodule.span ℝ {w}
    let P : G := ⟨V.starProjection, V, finrank_span_singleton hw0, rfl⟩
    refine ⟨P, Set.mem_univ _, ?_⟩
    change inner ℝ u (V.starProjection u) = y
    rw [Submodule.starProjection_unit_singleton ℝ hw]
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, huv, hvu]
    nlinarith
  have hle := hg.hausdorffMeasure_image_le (d := 1) zero_le_one (Set.univ : Set G)
  exact real_measure_pos.trans_le ((measure_mono hsub).trans (by simpa using hle))

lemma fiber_measure_pos : 0 < Measure.hausdorffMeasure 1 (Set.univ : Set E) := by
  let f : ℝ → E := EuclideanSpace.single (0 : Fin 1)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    change ‖EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) y‖ = _
    rw [show EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) y =
      EuclideanSpace.single (0 : Fin 1) (x - y) from (PiLp.single_sub 2 (0 : Fin 1)).symm]
    simp [Real.norm_eq_abs]
  have h := hf.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one) (Set.Icc (0 : ℝ) 1)
  exact real_measure_pos.trans_le (h.ge.trans (measure_mono (Set.subset_univ _)))

lemma no_split (t₁ t₂ : ℝ) (h₂ : 0 ≤ t₂) (hs : t₁ + t₂ = 1) :
    ¬ HasProductFormula 2 1 1 t₁ t₂ := by
  rintro ⟨e, F, μ, c, he, hμ, _, _, hmeas⟩
  have rect (U : Set G) (W : Set E) (hU : MeasurableSet U) (hW : MeasurableSet W) :
      Measure.hausdorffMeasure 1 (e '' (U.prod W)) =
        c * (Measure.hausdorffMeasure t₁ U * Measure.hausdorffMeasure t₂ W) := by
    rw [hmeas, Measure.smul_apply, smul_eq_mul]
    have hmap : (Measure.map (fun z => e z) μ) (e '' (U.prod W)) =
        μ (e ⁻¹' (e '' (U.prod W))) :=
      Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr (hU.prod hW))
    rw [hmap]
    have hpre : e ⁻¹' (e '' (U.prod W)) = U.prod W :=
      Set.preimage_image_eq _ e.injective
    rw [hpre, hμ U W hU hW]
  let z : G → A := fun P => ⟨(P, 0), map_zero _⟩
  have hz : Isometry z := by
    apply Isometry.of_dist_eq
    intro P Q
    change max (dist P Q) (dist (0 : Euclid 2) 0) = dist P Q
    simp
  have hzimg : e '' ((Set.univ : Set G).prod ({0} : Set E)) = z '' Set.univ := by
    ext a
    constructor
    · rintro ⟨⟨P, x⟩, ⟨_, hx⟩, rfl⟩
      have : x = 0 := hx
      subst x
      refine ⟨P, Set.mem_univ _, Subtype.ext ?_⟩
      simp [z, he]
    · rintro ⟨P, _, rfl⟩
      refine ⟨(P, 0), ⟨Set.mem_univ _, rfl⟩, Subtype.ext ?_⟩
      simp [z, he]
  have t₂z : t₂ = 0 := by
    by_contra hn
    have hp : 0 < t₂ := lt_of_le_of_ne h₂ (Ne.symm hn)
    have hr := rect Set.univ {0} MeasurableSet.univ (measurableSet_singleton _)
    let := Measure.nullSingletonClass_hausdorff E hp
    rw [hzimg, hz.hausdorffMeasure_image (Or.inl zero_le_one), measure_singleton, mul_zero, mul_zero] at hr
    exact base_measure_pos.ne' hr
  have t₁o : t₁ = 1 := by linarith
  obtain ⟨P, -⟩ : (Set.univ : Set G).Nonempty := by
    by_contra hn
    have h := Set.not_nonempty_iff_eq_empty.mp hn
    simpa [h] using base_measure_pos
  let f : E → A := fun x => ⟨(P, (F P x).val), (F P x).property⟩
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change max (dist P P) (dist (F P x) (F P y)) = dist x y
    rw [(F P).isometry.dist_eq]
    simp
  have heq (x : E) : e (P, x) = f x := Subtype.ext (he P x)
  have hfimg : e '' (({P} : Set G).prod (Set.univ : Set E)) = f '' Set.univ := by
    ext a
    constructor
    · rintro ⟨⟨Q, x⟩, ⟨hQ, _⟩, rfl⟩
      have : Q = P := hQ
      subst Q
      exact ⟨x, Set.mem_univ _, (heq x).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨(P, x), ⟨rfl, Set.mem_univ _⟩, heq x⟩
  have hr := rect {P} Set.univ (measurableSet_singleton _) MeasurableSet.univ
  let := Measure.nullSingletonClass_hausdorff G (d := 1) zero_lt_one
  rw [t₁o, hfimg, hf.hausdorffMeasure_image (Or.inl zero_le_one), measure_singleton, zero_mul, mul_zero] at hr
  exact fiber_measure_pos.ne' hr

end OMA.S_mo_489505

open OMA.S_mo_489505

theorem OMA.solution : type_of% @OMA.S_mo_489505.main := by
  intro h
  obtain ⟨t₁, t₂, _, h₂, hs, _, _, hp⟩ := h 2 1 (by omega) 1 (by norm_num) (by norm_num)
  exact no_split t₁ t₂ h₂ hs hp
