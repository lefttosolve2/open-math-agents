import OMAStatements.S_mo_306800

open OMA.S_mo_306800

namespace GramContent

open OMA.S_mo_306800 MeasureTheory Set Metric
open scoped ENNReal NNReal

private theorem sliceVolMeasurable (j : ℕ) (r : ℝ) :
    Measurable (fun t : ℝ => volume (ball (0 : E j) (Real.sqrt (r ^ 2 - t ^ 2)))) := by
  have hm : Monotone (fun s : ℝ => volume (ball (0 : E j) s)) :=
    fun _ _ h => measure_mono (ball_subset_ball h)
  exact hm.measurable.comp (by fun_prop)

private theorem radialIntegral {d : ℕ} [NeZero d] (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : E d, g ‖x‖) =
      ((d : ℝ≥0∞) * volume (ball (0 : E d) 1)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) * g t := by
  let p := homeomorphUnitSphereProd (E d)
  have hp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E d))
  rw [finrank_euclideanSpace, Fintype.card_fin] at hp
  have h0 : ({(0 : E d)}ᶜ : Set (E d)) =ᵐ[volume] univ := by
    rw [ae_eq_univ, compl_compl, measure_singleton]
  rw [← setLIntegral_univ, ← Measure.restrict_congr_set h0,
    ← lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : E d => g ‖x‖)]
  calc
    _ = ∫⁻ z, g ‖(p.symm z).1‖ ∂((volume : Measure (E d)).toSphere.prod
        (Measure.volumeIoiPow (d - 1))) := by
      rw [← hp.lintegral_comp (show Measurable (fun z => g ‖(p.symm z).1‖) by fun_prop)]
      change (∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)), g ‖x.1‖ ∂(volume : Measure (E d)).comap (↑)) =
        ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)), g ‖(p.symm (p x)).1‖ ∂(volume : Measure (E d)).comap (↑)
      simp only [Homeomorph.symm_apply_apply]
    _ = (∫⁻ _ : sphere (0 : E d) 1, (1 : ℝ≥0∞) ∂(volume : Measure (E d)).toSphere) *
          ∫⁻ t : Ioi (0 : ℝ), g t.1 ∂Measure.volumeIoiPow (d - 1) := by
      rw [← lintegral_prod_mul measurable_const.aemeasurable
          (show AEMeasurable (fun t : Ioi (0 : ℝ) => g t.1) _ by fun_prop)]
      apply lintegral_congr
      rintro ⟨x, t⟩
      have hx : ‖(x : E d)‖ = 1 := by
        have hx := x.2
        rwa [mem_sphere, dist_zero_right] at hx
      rw [show (p.symm (x,t)).1 = (t : ℝ) • (x : E d) from by
        simp [p, homeomorphUnitSphereProd_symm_apply_coe]]
      simp [norm_smul, Real.norm_of_nonneg t.2.le, hx]
    _ = _ := by
      rw [lintegral_const, one_mul, Measure.toSphere_apply_univ,
        finrank_euclideanSpace, Fintype.card_fin, Measure.volumeIoiPow,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
          (fun t : ℝ => ENNReal.ofReal (t ^ (d - 1)) * g t)]

private theorem radialBall {d : ℕ} [NeZero d] (r : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in ball (0 : E d) r, g ‖x‖) =
      ((d : ℝ≥0∞) * volume (ball (0 : E d) 1)) *
        ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t ^ (d - 1)) * g t := by
  classical
  let g' := (Iio r).indicator g
  have hm : Measurable g' := hg.indicator measurableSet_Iio
  have hE (x : E d) : (ball (0 : E d) r).indicator (fun x => g ‖x‖) x = g' ‖x‖ := by
    simp only [g', indicator_apply, mem_ball, dist_zero_right, mem_Iio]
  rw [← lintegral_indicator measurableSet_ball]
  simp_rw [hE]
  rw [radialIntegral g' hm]
  have ht (t : ℝ) : ENNReal.ofReal (t ^ (d - 1)) * g' t =
      (Iio r).indicator (fun u : ℝ => ENNReal.ofReal (u ^ (d - 1)) * g u) t := by
    by_cases h : t < r <;> simp [g', h]
  simp_rw [ht]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r by ext t; exact and_comm]

theorem sliceBall {n j d : ℕ} (V : Submodule ℝ (E n)) (hj : Module.finrank ℝ V = j)
    (hn : j + d = n) (hd : 0 < d) (r : ℝ) (hr : 0 < r) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in ball (0 : E n) r, F ‖Vᗮ.orthogonalProjectionOnto x‖) =
      ∫⁻ t in Ioo 0 r, F t * density j d r t := by
  classical
  let W := Vᗮ
  let A : Set (V × W) := {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}
  let e : E n ≃ᵐ V × W := V.orthogonalDecomposition.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (V × W)).symm
  have he : MeasurePreserving e volume ((volume : Measure V).prod (volume : Measure W)) :=
    V.orthogonalDecomposition.measurePreserving.trans (WithLp.volume_preserving_ofLp V W)
  have hPr (x : E n) : (e x).2 = Vᗮ.orthogonalProjectionOnto x :=
    V.snd_orthogonalDecomposition_apply x
  have heA (x : E n) : e x ∈ A ↔ x ∈ ball (0 : E n) r := by
    have hsq : ‖x‖ ^ 2 = ‖(e x).1‖ ^ 2 + ‖(e x).2‖ ^ 2 :=
      (congrArg (fun a : ℝ => a ^ 2) (V.orthogonalDecomposition.norm_map x)).symm.trans
        (WithLp.prod_norm_sq_eq_of_L2 (V.orthogonalDecomposition x))
    change ‖(e x).1‖ ^ 2 + ‖(e x).2‖ ^ 2 < r ^ 2 ↔ _
    rw [← hsq, sq_lt_sq₀ (norm_nonneg _) hr.le, mem_ball, dist_zero_right]
  have hAm : MeasurableSet A := by unfold A; measurability
  let G (z : V × W) := A.indicator (fun z => F ‖z.2‖) z
  have hG : Measurable G := (hF.comp (measurable_snd.norm)).indicator hAm
  have hPush (x : E n) :
      (ball (0 : E n) r).indicator (fun x => F ‖Vᗮ.orthogonalProjectionOnto x‖) x = G (e x) := by
    simp only [G, indicator_apply, heA, hPr]
  rw [← lintegral_indicator measurableSet_ball]
  simp_rw [hPush]
  rw [he.lintegral_comp hG, lintegral_prod_symm G hG.aemeasurable]
  let eV : V ≃ₗᵢ[ℝ] E j := by
    rw [← hj]
    exact (stdOrthonormalBasis ℝ V).repr
  have hv (s : ℝ) : (volume : Measure V) (ball 0 s) =
      (volume : Measure (E j)) (ball 0 s) := by
    rw [← eV.measurePreserving.measure_preimage_emb eV.toHomeomorph.measurableEmbedding]
    congr 1
    ext v
    simp [dist_zero_right]
  let f (t : ℝ) := F t * volume (ball (0 : E j) (Real.sqrt (r ^ 2 - t ^ 2)))
  have hf : Measurable f := hF.mul (sliceVolMeasurable j r)
  have hInner (w : W) : (∫⁻ v : V, G (v, w)) =
      (ball (0 : W) r).indicator (fun y => f ‖y‖) w := by
    by_cases hw : ‖w‖ < r
    · have hR : 0 < r ^ 2 - ‖w‖ ^ 2 :=
        sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hw)
      have hpair (v : V) : (v,w) ∈ A ↔ v ∈ ball (0 : V) (Real.sqrt (r ^ 2 - ‖w‖ ^ 2)) := by
        change ‖v‖ ^ 2 + ‖w‖ ^ 2 < r ^ 2 ↔ _
        rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt hR.le]
        constructor <;> intro h <;> linarith
      have hwball : w ∈ ball (0 : W) r := by rwa [mem_ball, dist_zero_right]
      rw [indicator_of_mem hwball]
      calc
        _ = ∫⁻ v : V, (ball (0 : V) (Real.sqrt (r ^ 2 - ‖w‖ ^ 2))).indicator
            (fun _ => F ‖w‖) v := by
          apply lintegral_congr
          intro v
          simp only [G, indicator_apply, hpair]
        _ = _ := by rw [lintegral_indicator_const measurableSet_ball, hv]
    · have hno (v : V) : (v,w) ∉ A := by
        change ¬ ‖v‖ ^ 2 + ‖w‖ ^ 2 < r ^ 2
        have hwr := (sq_le_sq₀ hr.le (norm_nonneg w)).mpr (le_of_not_gt hw)
        linarith [sq_nonneg ‖v‖]
      have hwball : w ∉ ball (0 : W) r := by rwa [mem_ball, dist_zero_right]
      simp only [G, indicator_of_notMem hwball, indicator_of_notMem (hno _), lintegral_zero]
  simp_rw [hInner, lintegral_indicator measurableSet_ball]
  have hd' : Module.finrank ℝ W = d := by
    have H := V.finrank_add_finrank_orthogonal
    rw [hj, finrank_euclideanSpace, Fintype.card_fin] at H
    change Module.finrank ℝ Vᗮ = d
    omega
  let eW : W ≃ₗᵢ[ℝ] E d := by
    rw [← hd']
    exact (stdOrthonormalBasis ℝ W).repr
  rw [← lintegral_indicator measurableSet_ball]
  have hW (w : W) : (ball (0 : W) r).indicator (fun y => f ‖y‖) w =
      (ball (0 : E d) r).indicator (fun y => f ‖y‖) (eW w) := by
    simp only [indicator_apply, mem_ball, dist_zero_right, eW.norm_map]
  simp_rw [hW]
  rw [eW.measurePreserving.lintegral_comp
    (show Measurable ((ball (0 : E d) r).indicator (fun y => f ‖y‖)) by
      exact (hf.comp measurable_norm).indicator measurableSet_ball)]
  rw [lintegral_indicator measurableSet_ball]
  let : NeZero d := ⟨hd.ne'⟩
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (d - 1)) * f t) :=
    (show Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (d - 1))) by fun_prop).mul hf
  rw [radialBall r f hf, ← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro t
  unfold f density
  ac_rfl

end GramContent
open MeasureTheory Set Metric Matrix Module Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
noncomputable section
namespace GramContent
variable {n k : ℕ}

private def content (v : Fin k → E n) : ℝ := Real.sqrt (gram ℝ v).det

private theorem cont_content : Continuous (content (n := n) (k := k)) := by
  have hm : Continuous (fun v : Fin k → E n => gram ℝ v) := by
    apply continuous_matrix
    intro i j
    simp only [gram_apply]
    fun_prop
  exact hm.matrix_det.sqrt

/- Subtract the projected component in the first row, then expand the resulting determinant along that row. -/
private theorem factor (v : Fin k → E n) (z : E n) :
    let V := Submodule.span ℝ (Set.range v)
    content (Fin.cons z v : Fin (k+1) → E n) =
      ‖Vᗮ.orthogonalProjectionOnto z‖ * content v := by
  intro V
  let w : Fin (k+1) → E n := Fin.cons z v
  let M := gram ℝ w
  let row : E n → (Fin (k+1) → ℝ) := fun u j => ⟪u, w j⟫
  have vanish (u : E n) (hu : u ∈ V) : (M.updateRow 0 (row u)).det = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have he : row (v i) = M i.succ := by
        funext j
        simp [M, w, row, gram_apply]
      rw [he, det_updateRow_eq_zero (Fin.succ_ne_zero i)]
    | zero =>
      have he : row 0 = (0:ℝ) • row z := by ext; simp [row]
      rw [he, det_updateRow_smul, zero_mul]
    | add u t _ _ hu ht =>
      have he : row (u+t) = row u + row t := by ext; simp [row, inner_add_left]
      rw [he, det_updateRow_add, hu, ht, add_zero]
    | smul c u _ hu =>
      have he : row (c • u) = c • row u := by ext; simp [row, real_inner_smul_left]
      rw [he, det_updateRow_smul, hu, mul_zero]
  let p := V.starProjection z
  let q := Vᗮ.starProjection z
  have hp : p ∈ V := V.starProjection_apply_mem z
  have hq : q ∈ Vᗮ := Vᗮ.starProjection_apply_mem z
  have hz : p + q = z := Submodule.starProjection_add_starProjection_orthogonal z
  have hrow : M 0 = row p + row q := by
    funext j
    change ⟪w 0, w j⟫ = ⟪p, w j⟫ + ⟪q, w j⟫
    rw [← inner_add_left, hz]
    simp [w]
  let T := M.updateRow 0 (row q)
  have hdet : M.det = T.det := by
    calc
      _ = (M.updateRow 0 (M 0)).det := by rw [updateRow_eq_self]
      _ = _ := by rw [hrow, det_updateRow_add, vanish p hp, zero_add]
  have lead : T 0 0 = ‖q‖ ^ 2 := by
    change M.updateRow 0 (row q) 0 0 = _
    rw [updateRow_self]
    change ⟪q, w 0⟫ = _
    rw [show w 0 = z by simp [w], ← hz, inner_add_right,
      (V.mem_orthogonal' q).mp hq p hp, zero_add, real_inner_self_eq_norm_sq]
  have tail (i : Fin k) : T 0 i.succ = 0 := by
    simp only [T, updateRow_self, row, w, Fin.cons_succ]
    exact (V.mem_orthogonal' q).mp hq (v i) (Submodule.subset_span ⟨i,rfl⟩)
  have minor : T.submatrix Fin.succ Fin.succ = gram ℝ v := by
    ext i j
    simp [T, M, w, gram_apply, Matrix.updateRow_apply]
  have eval : T.det = ‖q‖ ^ 2 * (gram ℝ v).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp [lead, tail, minor]
  change Real.sqrt M.det = ‖q‖ * Real.sqrt (gram ℝ v).det
  rw [hdet, eval, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

private theorem plane (v : Fin k → E n) (hk : k ≤ n) :
    ∃ V : Submodule ℝ (E n), finrank ℝ V = k ∧ ∀ z : E n,
      content (Fin.cons z v : Fin (k+1) → E n) =
        ‖Vᗮ.orthogonalProjectionOnto z‖ * content v := by
  by_cases h : LinearIndependent ℝ v
  · exact ⟨Submodule.span ℝ (Set.range v), by simp [finrank_span_eq_card h], factor v⟩
  let a : Fin k → E n := fun i => EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE hk i)
  have ha : LinearIndependent ℝ a :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  have h0 : (gram ℝ v).det = 0 := by
    by_contra ne
    exact h (Matrix.det_gram_ne_zero_iff_linearIndependent.mp ne)
  have hc : content v = 0 := by simp [content, h0]
  exact ⟨Submodule.span ℝ (Set.range a), by simp [finrank_span_eq_card ha], fun z => by
    rw [factor, hc, mul_zero, mul_zero]⟩

private def hit (B u : ℝ) : ℝ≥0∞ := if u < B then 1 else 0

private theorem hit_meas (B : ℝ) : Measurable (hit B) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem density_meas (j d : ℕ) (r : ℝ) : Measurable (density j d r) := by
  have hm : Monotone (fun s : ℝ => volume (ball (0 : E j) s)) :=
    fun _ _ h => measure_mono (ball_subset_ball h)
  unfold density
  exact Measurable.mul (by fun_prop) (hm.measurable.comp (by fun_prop))

private def law (n k : ℕ) (r : ℝ) :=
  Measure.pi (fun _ : Fin k => (volume : Measure (E n)).restrict (ball 0 r))

private theorem split (n k : ℕ) (r B : ℝ) :
    (∫⁻ v : Fin (k+1) → E n, hit B (content v) ∂law n (k+1) r) =
      ∫⁻ v : Fin k → E n, ∫⁻ z in ball (0 : E n) r,
        hit B (content (Fin.cons z v : Fin (k+1) → E n)) ∂volume ∂law n k r := by
  let μ := (volume : Measure (E n)).restrict (ball 0 r)
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E n) 0).symm
  have he : MeasurePreserving e (μ.prod (law n k r)) (law n (k+1) r) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
  have hm : Measurable (fun p => hit B (content (e p))) :=
    (hit_meas B).comp (cont_content.measurable.comp e.measurable)
  have : IsFiniteMeasure (law n k r) := by unfold law; infer_instance
  rw [he.lintegral_map_equiv, lintegral_prod_symm _ hm.aemeasurable]
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Fin.zero_succAbove]
  rfl

private theorem evaluate
    (slice : ∀ {n j d : ℕ} (V : Submodule ℝ (E n)), finrank ℝ V = j → j + d = n → 0 < d →
      ∀ r : ℝ, 0 < r → ∀ F : ℝ → ℝ≥0∞, Measurable F →
        (∫⁻ z in ball (0 : E n) r, F ‖Vᗮ.orthogonalProjectionOnto z‖) =
          ∫⁻ t in Ioo 0 r, F t * density j d r t)
    (n k : ℕ) (r : ℝ) (hr : 0 < r) (B : ℝ) (hB : 0 < B) :
    (∫⁻ v : Fin k → E n, hit B (content v) ∂law n k r) = quadrature n r k B := by
  have : IsFiniteMeasure ((volume : Measure (E n)).restrict (ball 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have fin (m : ℕ) : IsFiniteMeasure (law n m r) := by unfold law; infer_instance
  induction k generalizing B with
  | zero =>
    simp only [content, Matrix.det_isEmpty, Real.sqrt_one, lintegral_const,
      law, Measure.pi_empty_univ, mul_one, quadrature, hit]
  | succ k ih =>
    have : IsFiniteMeasure (law n k r) := fin k
    rw [quadrature]
    split_ifs with hk
    · rw [split]
      let K := fun (v : Fin k → E n) (t : ℝ) => hit B (t * content v) * density k (n-k) r t
      have km : Measurable (Function.uncurry K) :=
        ((hit_meas B).comp (measurable_snd.mul (cont_content.measurable.comp measurable_fst))).mul
          ((density_meas _ _ _).comp measurable_snd)
      calc
        _ = ∫⁻ v : Fin k → E n, ∫⁻ t in Ioo 0 r, K v t ∂volume ∂law n k r := by
          apply lintegral_congr
          intro v
          obtain ⟨V, hV, hv⟩ := plane v hk.le
          simp_rw [hv]
          exact slice V hV (Nat.add_sub_of_le hk.le) (Nat.sub_pos_of_lt hk) r hr
            (fun t => hit B (t * content v)) ((hit_meas B).comp (by fun_prop))
        _ = ∫⁻ t in Ioo 0 r, ∫⁻ v : Fin k → E n, K v t ∂law n k r :=
          lintegral_lintegral_swap km.aemeasurable
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have he (v : Fin k → E n) : K v t = hit (B/t) (content v) * density k (n-k) r t := by
            simp only [K, hit, lt_div_iff₀' ht.1]
          simp_rw [he]
          have mh : Measurable (fun v : Fin k → E n => hit (B/t) (content v)) :=
            (hit_meas _).comp cont_content.measurable
          rw [lintegral_mul_const _ mh, ih _ (div_pos hB ht.1)]
    · have hz (v : Fin (k+1) → E n) : (gram ℝ v).det = 0 := by
        by_contra h
        have hdim := (det_gram_ne_zero_iff_linearIndependent.mp h).fintype_card_le_finrank
        simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hdim
        omega
      simp only [hit, content, hz, Real.sqrt_zero, if_pos hB, lintegral_const, one_mul, law,
        Measure.pi_univ, Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

end GramContent

open GramContent

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n k r B hr hB
  change law n k r {v : Fin k → E n | content v < B} = _
  have hm : MeasurableSet {v : Fin k → E n | content v < B} :=
    measurableSet_lt cont_content.measurable measurable_const
  rw [← lintegral_indicator_one hm]
  simpa only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, hit] using
    evaluate sliceBall n k r hr B hB
