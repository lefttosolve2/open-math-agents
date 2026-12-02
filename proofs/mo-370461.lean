import OMAStatements.S_mo_370461

open MeasureTheory Set Filter Topology

namespace OMA.S_mo_370461.Proof

abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma bounded_fderiv_of_contDiffOn {Ω : Set E2} {f : E2 → E2}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ 1 f (closure Ω)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  have hloc : ∀ x ∈ closure Ω, ∃ V : Set E2, ∃ Kx : ℝ,
      IsOpen V ∧ x ∈ V ∧ 0 ≤ Kx ∧ ∀ y ∈ V ∩ Ω, ‖fderiv ℝ f y‖ ≤ Kx := by
    intro x hx
    rcases hf x hx 1 le_rfl with ⟨u, hu, p, hp⟩
    rw [insert_eq_of_mem hx, mem_nhdsWithin] at hu
    rcases hu with ⟨U, hU_open, hxU, hU_sub⟩
    have hcont : ContinuousOn (fun y => ‖p y 1‖) u :=
      continuous_norm.comp_continuousOn (hp.cont 1 le_rfl)
    have hmem : {y : E2 | ‖p y 1‖ < ‖p x 1‖ + 1} ∈ 𝓝[u] x := by
      have hopen : IsOpen {r : ℝ | r < ‖p x 1‖ + 1} := isOpen_Iio
      have hx_u : x ∈ u := hU_sub ⟨hxU, hx⟩
      exact (hcont x hx_u).preimage_mem_nhdsWithin
        (hopen.mem_nhds (show ‖p x 1‖ < ‖p x 1‖ + 1 by linarith))
    rw [mem_nhdsWithin] at hmem
    rcases hmem with ⟨W, hW_open, hxW, hW_sub⟩
    refine ⟨U ∩ W, ‖p x 1‖ + 1, hU_open.inter hW_open, ⟨hxU, hxW⟩, by positivity, ?_⟩
    intro y hy
    have hy_cl : y ∈ closure Ω := subset_closure hy.2
    have hy_u : y ∈ u := hU_sub ⟨hy.1.1, hy_cl⟩
    have hy_bd : ‖p y 1‖ < ‖p x 1‖ + 1 := hW_sub ⟨hy.1.2, hy_u⟩
    have hfd_within : HasFDerivWithinAt f (continuousMultilinearCurryFin1 ℝ E2 E2 (p y 1)) u y :=
      hp.hasFDerivWithinAt (by norm_num) hy_u
    have hUΩ : U ∩ Ω ∈ 𝓝 y := (hU_open.inter hΩ_open).mem_nhds ⟨hy.1.1, hy.2⟩
    have hu_nhds : u ∈ 𝓝 y := Filter.mem_of_superset hUΩ fun z hz => hU_sub ⟨hz.1, subset_closure hz.2⟩
    have hfd : HasFDerivAt f (continuousMultilinearCurryFin1 ℝ E2 E2 (p y 1)) y :=
      hfd_within.hasFDerivAt hu_nhds
    rw [hfd.fderiv, LinearIsometryEquiv.norm_map]
    exact le_of_lt hy_bd
  classical
  choose V Kx hV_open hxV hKx_nonneg hKx_bd using hloc
  let V' : E2 → Set E2 := fun x => if hx : x ∈ closure Ω then V x hx else ∅
  rcases hcomp.elim_finite_subcover_image (c := V')
    (fun x hx => by simp only [V', dif_pos hx]; exact hV_open x hx)
    (fun x hx => mem_biUnion hx (by simp only [V', dif_pos hx]; exact hxV x hx))
    with ⟨t, ht_sub, ht_fin, hcover⟩
  let t' : Finset E2 := ht_fin.toFinset
  refine ⟨∑ x ∈ t', (if hx : x ∈ closure Ω then Kx x hx else 0), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro x _
    split_ifs with hx
    · exact hKx_nonneg x hx
    · exact le_rfl
  · intro y hy
    rcases mem_iUnion₂.mp (hcover (subset_closure hy)) with ⟨x, hx_t, hy_V⟩
    have hx_cl : x ∈ closure Ω := ht_sub hx_t
    have hx_t' : x ∈ t' := ht_fin.mem_toFinset.mpr hx_t
    simp only [V', dif_pos hx_cl] at hy_V
    calc ‖fderiv ℝ f y‖ ≤ Kx x hx_cl := hKx_bd x hx_cl y ⟨hy_V, hy⟩
      _ = (if hx : x ∈ closure Ω then Kx x hx else 0) := by simp [hx_cl]
      _ ≤ ∑ z ∈ t', (if hz : z ∈ closure Ω then Kx z hz else 0) :=
          Finset.single_le_sum (f := fun z => if hz : z ∈ closure Ω then Kx z hz else 0)
            (fun z _ => by split_ifs with hz; exact hKx_nonneg z hz; exact le_rfl) hx_t'

private lemma det_sub_det_le (A B : E2 →L[ℝ] E2) :
    |A.det - B.det| ≤ 2 * ‖A - B‖ * (‖A - B‖ + 2 * ‖B‖) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdet : ∀ T : E2 →L[ℝ] E2,
      T.det = (T (b 0)) 0 * (T (b 1)) 1 - (T (b 0)) 1 * (T (b 1)) 0 := by
    intro T
    change LinearMap.det T.toLinearMap = _
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b]
    ring
  have hentry : ∀ (T : E2 →L[ℝ] E2) (i j : Fin 2), |(T (b j)) i| ≤ ‖T‖ := by
    intro T i j
    calc |(T (b j)) i| = ‖(T (b j)) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖T (b j)‖ := PiLp.norm_apply_le (T (b j)) i
      _ ≤ ‖T‖ * ‖b j‖ := T.le_opNorm (b j)
      _ = ‖T‖ := by rw [b.orthonormal.1 j, mul_one]
  rw [hdet A, hdet B]
  have hsub : ∀ i j : Fin 2, |(A (b j)) i - (B (b j)) i| ≤ ‖A - B‖ := by
    intro i j
    have : (A (b j)) i - (B (b j)) i = ((A - B) (b j)) i := by simp
    rw [this]
    exact hentry (A - B) i j
  have hA_le : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
    calc ‖A‖ = ‖(A - B) + B‖ := by simp
      _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
  have h1 : |(A (b 0)) 0 * (A (b 1)) 1 - (B (b 0)) 0 * (B (b 1)) 1| ≤
      ‖A - B‖ * (‖A‖ + ‖B‖) := by
    have heq : (A (b 0)) 0 * (A (b 1)) 1 - (B (b 0)) 0 * (B (b 1)) 1 =
        ((A (b 0)) 0 - (B (b 0)) 0) * (A (b 1)) 1 +
        (B (b 0)) 0 * ((A (b 1)) 1 - (B (b 1)) 1) := by ring
    rw [heq]
    calc _ ≤ |((A (b 0)) 0 - (B (b 0)) 0) * (A (b 1)) 1| +
            |(B (b 0)) 0 * ((A (b 1)) 1 - (B (b 1)) 1)| := abs_add_le _ _
      _ = |(A (b 0)) 0 - (B (b 0)) 0| * |(A (b 1)) 1| +
            |(B (b 0)) 0| * |(A (b 1)) 1 - (B (b 1)) 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := by
          gcongr
          · exact hsub 0 0
          · exact hentry A 1 1
          · exact hentry B 0 0
          · exact hsub 1 1
      _ = ‖A - B‖ * (‖A‖ + ‖B‖) := by ring
  have h2 : |(A (b 0)) 1 * (A (b 1)) 0 - (B (b 0)) 1 * (B (b 1)) 0| ≤
      ‖A - B‖ * (‖A‖ + ‖B‖) := by
    have heq : (A (b 0)) 1 * (A (b 1)) 0 - (B (b 0)) 1 * (B (b 1)) 0 =
        ((A (b 0)) 1 - (B (b 0)) 1) * (A (b 1)) 0 +
        (B (b 0)) 1 * ((A (b 1)) 0 - (B (b 1)) 0) := by ring
    rw [heq]
    calc _ ≤ |((A (b 0)) 1 - (B (b 0)) 1) * (A (b 1)) 0| +
            |(B (b 0)) 1 * ((A (b 1)) 0 - (B (b 1)) 0)| := abs_add_le _ _
      _ = |(A (b 0)) 1 - (B (b 0)) 1| * |(A (b 1)) 0| +
            |(B (b 0)) 1| * |(A (b 1)) 0 - (B (b 1)) 0| := by rw [abs_mul, abs_mul]
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := by
          gcongr
          · exact hsub 1 0
          · exact hentry A 0 1
          · exact hentry B 1 0
          · exact hsub 0 1
      _ = ‖A - B‖ * (‖A‖ + ‖B‖) := by ring
  have heq_all :
      ((A (b 0)) 0 * (A (b 1)) 1 - (A (b 0)) 1 * (A (b 1)) 0) -
      ((B (b 0)) 0 * (B (b 1)) 1 - (B (b 0)) 1 * (B (b 1)) 0) =
      ((A (b 0)) 0 * (A (b 1)) 1 - (B (b 0)) 0 * (B (b 1)) 1) -
      ((A (b 0)) 1 * (A (b 1)) 0 - (B (b 0)) 1 * (B (b 1)) 0) := by ring
  rw [heq_all]
  calc _ ≤ |(A (b 0)) 0 * (A (b 1)) 1 - (B (b 0)) 0 * (B (b 1)) 1| +
          |(A (b 0)) 1 * (A (b 1)) 0 - (B (b 0)) 1 * (B (b 1)) 0| := abs_sub _ _
    _ ≤ ‖A - B‖ * (‖A‖ + ‖B‖) + ‖A - B‖ * (‖A‖ + ‖B‖) := add_le_add h1 h2
    _ = 2 * ‖A - B‖ * (‖A‖ + ‖B‖) := by ring
    _ ≤ 2 * ‖A - B‖ * (‖A - B‖ + 2 * ‖B‖) := by
        have hnn : 0 ≤ 2 * ‖A - B‖ := by positivity
        nlinarith

private lemma det_le_two_sq (A : E2 →L[ℝ] E2) : |A.det| ≤ 2 * ‖A‖ ^ 2 := by
  have h0 := det_sub_det_le A 0
  have hdet0 : (0 : E2 →L[ℝ] E2).det = 0 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    change LinearMap.det (0 : E2 →L[ℝ] E2).toLinearMap = 0
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [hdet0, sub_zero, sub_zero, norm_zero, mul_zero, add_zero] at h0
  calc |A.det| ≤ 2 * ‖A‖ * ‖A‖ := h0
    _ = 2 * ‖A‖ ^ 2 := by ring

private lemma volume_frontier_eq_zero {Ω : Set E2}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_c1 : HasC1Boundary Ω) :
    volume (frontier Ω) = 0 := by
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  have hloc : ∀ p ∈ frontier Ω, ∃ U : Set E2,
      IsOpen U ∧ p ∈ U ∧ volume (frontier Ω ∩ U) = 0 := by
    intro p hp
    rcases hΩ_c1 p hp with ⟨U, L, γ, hU_open, hpU, hγ, hiff⟩
    refine ⟨U, hU_open, hpU, ?_⟩
    have hgraph : ∀ x ∈ frontier Ω ∩ U, (L x) 1 = γ ((L x) 0) := by
      intro x ⟨hx_fr, hxU⟩
      have hcontL0 : Continuous (fun y : E2 => γ ((L y) 0)) :=
        hγ.continuous.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp L.continuous)
      have hcontL1 : Continuous (fun y : E2 => (L y) 1) :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous.comp L.continuous
      rcases lt_trichotomy ((L x) 1) (γ ((L x) 0)) with hlt | heq | hgt
      · exfalso
        let W := U ∩ {y : E2 | (L y) 1 < γ ((L y) 0)}
        have hW_open : IsOpen W := hU_open.inter (isOpen_lt hcontL1 hcontL0)
        have hxW : x ∈ W := ⟨hxU, hlt⟩
        have hW_disj : Disjoint W Ω := Set.disjoint_left.mpr fun y hy hyΩ => by
          have h1 : γ ((L y) 0) < (L y) 1 := (hiff y hy.1).mp hyΩ
          have h2 : (L y) 1 < γ ((L y) 0) := hy.2
          linarith
        have hx_ncl : x ∉ closure Ω := by
          rw [mem_closure_iff]
          push Not
          exact ⟨W, hW_open, hxW, Set.disjoint_iff_inter_eq_empty.mp hW_disj⟩
        exact hx_ncl hx_fr.1
      · exact heq
      · exfalso
        let W := U ∩ {y : E2 | γ ((L y) 0) < (L y) 1}
        have hW_open : IsOpen W := hU_open.inter (isOpen_lt hcontL0 hcontL1)
        have hxW : x ∈ W := ⟨hxU, hgt⟩
        have hW_sub : W ⊆ Ω := fun y hy => (hiff y hy.1).mpr hy.2
        have hx_int : x ∈ interior Ω := mem_interior.mpr ⟨W, hW_sub, hW_open, hxW⟩
        exact hx_fr.2 hx_int
    let S : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S := by rw [htop]; trivial
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 at hmem
      simp at hmem
    have hS_vol : volume (S : Set E2) = 0 := Measure.addHaar_submodule volume S hS_ne
    let e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let h : E2 → E2 := fun y => L.symm (y + γ (y 0) • e1)
    have hh_diff : Differentiable ℝ h := by
      have h1 : Differentiable ℝ (fun y : E2 => y 0) :=
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).differentiable
      have h2 : Differentiable ℝ (fun y : E2 => γ (y 0)) :=
        (hγ.differentiable (by norm_num)).comp h1
      have h3 : Differentiable ℝ (fun y : E2 => y + γ (y 0) • e1) :=
        differentiable_id.add (h2.smul_const e1)
      exact L.symm.toContinuousLinearMap.differentiable.comp h3
    have hsub : frontier Ω ∩ U ⊆ h '' (S : Set E2) := by
      intro x hx
      let z : E2 := L x - γ ((L x) 0) • e1
      refine ⟨z, ?_, ?_⟩
      · change z 1 = 0
        simp only [z, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ite_true, mul_one]
        linarith [hgraph x hx]
      · have hz0 : z 0 = (L x) 0 := by
          simp only [z, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply]
          norm_num
        simp only [h, hz0, z, sub_add_cancel, LinearIsometryEquiv.symm_apply_apply]
    have himg : volume (h '' (S : Set E2)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hh_diff.differentiableOn hS_vol
    exact measure_mono_null hsub himg
  classical
  choose U hU_open hpU hU_vol using hloc
  let U' : E2 → Set E2 := fun p => if hp : p ∈ frontier Ω then U p hp else ∅
  rcases hcomp.elim_finite_subcover_image (c := U')
    (fun p hp => by simp only [U', dif_pos hp]; exact hU_open p hp)
    (fun p hp => mem_biUnion hp (by simp only [U', dif_pos hp]; exact hpU p hp))
    with ⟨t, ht_sub, ht_fin, hcover⟩
  have hsub : frontier Ω ⊆ ⋃ p ∈ t, frontier Ω ∩ U' p := by
    intro x hx
    rcases mem_iUnion₂.mp (hcover hx) with ⟨p, hp, hxU⟩
    exact mem_biUnion hp ⟨hx, hxU⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff ht_fin.countable]
  intro p hp
  have hp_fr : p ∈ frontier Ω := ht_sub hp
  simp only [U', dif_pos hp_fr]
  exact hU_vol p hp_fr

end OMA.S_mo_370461.Proof

theorem OMA.solution : type_of% @OMA.S_mo_370461.main := by
  intro Ω₁ Ω₂ hΩ₁_open hΩ₂_open hΩ₁_conn hΩ₂_conn hΩ₁_bdd hΩ₂_bdd
    hΩ₁_bdry_ne hΩ₂_bdry_ne hΩ₁_c1 hΩ₂_c1 f_n f hfn_c1 hfn_bij hfn_det
    hf_c1 hf_maps hconv_L2 hconv_grad
  by_contra hnsurj
  rw [Set.SurjOn] at hnsurj
  have hnot_sub : ¬ closure Ω₂ ⊆ f '' closure Ω₁ := hnsurj
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨z, hz_cl, hz_nimg⟩
  have hcl₁_comp : IsCompact (closure Ω₁) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ₁_bdd.closure
  have hf_img_comp : IsCompact (f '' closure Ω₁) :=
    hcl₁_comp.image_of_continuousOn hf_c1.continuousOn
  have hf_img_closed : IsClosed (f '' closure Ω₁) := hf_img_comp.isClosed
  have hne : (Ω₂ ∩ (f '' closure Ω₁)ᶜ).Nonempty := by
    rw [mem_closure_iff] at hz_cl
    rw [Set.inter_comm]
    exact hz_cl (f '' closure Ω₁)ᶜ hf_img_closed.isOpen_compl hz_nimg
  rcases hne with ⟨y₀, hy₀_Ω₂, hy₀_nimg⟩
  have hopen_diff : IsOpen (Ω₂ \ f '' closure Ω₁) := hΩ₂_open.sdiff hf_img_closed
  rcases Metric.isOpen_iff.mp hopen_diff y₀ ⟨hy₀_Ω₂, hy₀_nimg⟩ with ⟨r, hr_pos, hr_sub⟩
  let g : OMA.S_mo_370461.Proof.E2 → ℝ := fun y => max 0 (r - ‖y - y₀‖)
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y => le_max_left _ _
  have hg_le_r : ∀ y, g y ≤ r := fun y => by
    apply max_le (le_of_lt hr_pos)
    linarith [norm_nonneg (y - y₀)]
  have hg_lip : ∀ y w, |g y - g w| ≤ ‖y - w‖ := by
    intro y w
    have h1 : |max (0 : ℝ) (r - ‖y - y₀‖) - max (0 : ℝ) (r - ‖w - y₀‖)| ≤
        |(r - ‖y - y₀‖) - (r - ‖w - y₀‖)| := by
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(r - ‖y - y₀‖) - (r - ‖w - y₀‖)| = |‖w - y₀‖ - ‖y - y₀‖| := by
      congr 1; ring
    have h3 : |‖w - y₀‖ - ‖y - y₀‖| ≤ ‖(w - y₀) - (y - y₀)‖ := abs_norm_sub_norm_le _ _
    have h4 : ‖(w - y₀) - (y - y₀)‖ = ‖y - w‖ := by
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    linarith
  have hg_zero_f : ∀ x ∈ Ω₁, g (f x) = 0 := by
    intro x hx
    have hfx : f x ∉ Metric.ball y₀ r := fun hmem =>
      (hr_sub hmem).2 ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hfx
    exact max_eq_left (by linarith)
  have hg_fn_le : ∀ n, ∀ x ∈ Ω₁, g (f_n n x) ≤ ‖f_n n x - f x‖ := by
    intro n x hx
    calc g (f_n n x) = |g (f_n n x) - g (f x)| := by
          rw [hg_zero_f x hx, sub_zero, abs_of_nonneg (hg_nonneg _)]
      _ ≤ ‖f_n n x - f x‖ := hg_lip _ _
  let c : ℝ := ∫ y in Metric.ball y₀ r, g y
  have hc_pos : 0 < c := by
    have hball_sub : Metric.ball y₀ (r / 2) ⊆ Metric.ball y₀ r :=
      Metric.ball_subset_ball (by linarith)
    have hg_int_r : IntegrableOn g (Metric.ball y₀ r) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall y₀ r)).mono_set
        Metric.ball_subset_closedBall
    have hconst_int : IntegrableOn (fun _ : OMA.S_mo_370461.Proof.E2 => r / 2)
        (Metric.ball y₀ (r / 2)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h1 : ∫ _ in Metric.ball y₀ (r / 2), (r / 2 : ℝ) ≤ ∫ y in Metric.ball y₀ (r / 2), g y := by
      apply setIntegral_mono_on hconst_int (hg_int_r.mono_set hball_sub) measurableSet_ball
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact le_trans (by linarith) (le_max_right 0 (r - ‖y - y₀‖))
    have h2 : ∫ y in Metric.ball y₀ (r / 2), g y ≤ c :=
      setIntegral_mono_set hg_int_r (ae_of_all _ hg_nonneg) hball_sub.eventuallyLE
    have hvol_pos : 0 < volume.real (Metric.ball y₀ (r / 2)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.measure_ball_pos volume y₀ (by linarith), measure_ball_lt_top⟩
    have h3 : 0 < ∫ _ in Metric.ball y₀ (r / 2), (r / 2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul]
      positivity
    linarith
  have hfr_vol : volume (frontier Ω₁) = 0 :=
    OMA.S_mo_370461.Proof.volume_frontier_eq_zero hΩ₁_bdd hΩ₁_c1
  have hc_le_int : ∀ n, c ≤ ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * g (f_n n x) := by
    intro n
    have hfn_diff_cl : DifferentiableOn ℝ (f_n n) (closure Ω₁) :=
      (hfn_c1 n).differentiableOn (by norm_num)
    have hfn_diff_fr : DifferentiableOn ℝ (f_n n) (frontier Ω₁) :=
      hfn_diff_cl.mono frontier_subset_closure
    have hfn_fr_vol : volume (f_n n '' frontier Ω₁) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hfn_diff_fr hfr_vol
    have hball_ae : (Metric.ball y₀ r : Set _) ≤ᵐ[volume] (f_n n '' Ω₁ : Set _) := by
      have hdiff_sub : Metric.ball y₀ r \ f_n n '' Ω₁ ⊆ f_n n '' frontier Ω₁ := by
        intro y ⟨hy_ball, hy_nimg⟩
        have hy_cl2 : y ∈ closure Ω₂ := subset_closure (hr_sub hy_ball).1
        have hy_im : y ∈ f_n n '' closure Ω₁ := (hfn_bij n).image_eq.symm ▸ hy_cl2
        rcases hy_im with ⟨x, hx_cl1, rfl⟩
        refine ⟨x, ⟨hx_cl1, ?_⟩, rfl⟩
        rw [hΩ₁_open.interior_eq]
        intro hx_Ω₁
        exact hy_nimg ⟨x, hx_Ω₁, rfl⟩
      exact ae_le_set.mpr (measure_mono_null hdiff_sub hfn_fr_vol)
    have himg_sub : f_n n '' Ω₁ ⊆ closure Ω₂ := by
      rintro y ⟨x, hx, rfl⟩
      exact (hfn_bij n).mapsTo (subset_closure hx)
    have hg_int_img : IntegrableOn g (f_n n '' Ω₁) volume := by
      have hcl2_comp : IsCompact (closure Ω₂) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ₂_bdd.closure
      exact (hg_cont.continuousOn.integrableOn_compact hcl2_comp).mono_set himg_sub
    have hle_img : c ≤ ∫ y in f_n n '' Ω₁, g y :=
      setIntegral_mono_set hg_int_img (ae_of_all _ hg_nonneg) hball_ae
    have hcov : ∫ y in f_n n '' Ω₁, g y =
        ∫ x in Ω₁, |(fderiv ℝ (f_n n) x).det| • g (f_n n x) := by
      apply integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₁_open.measurableSet
      · intro x hx
        exact ((hfn_diff_cl x (subset_closure hx)).differentiableAt
          (Filter.mem_of_superset (hΩ₁_open.mem_nhds hx) subset_closure)).hasFDerivAt.hasFDerivWithinAt
      · exact (hfn_bij n).injOn.mono subset_closure
    rw [hcov] at hle_img
    have hcongr : ∫ x in Ω₁, |(fderiv ℝ (f_n n) x).det| • g (f_n n x) =
        ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * g (f_n n x) := by
      apply setIntegral_congr_fun hΩ₁_open.measurableSet
      intro x hx
      dsimp only
      rw [smul_eq_mul, abs_of_pos (hfn_det n x hx)]
    linarith
  rcases OMA.S_mo_370461.Proof.bounded_fderiv_of_contDiffOn hΩ₁_open hΩ₁_bdd hf_c1 with
    ⟨K, hK_nonneg, hK_bd⟩
  have hM_bd : ∀ x ∈ Ω₁, |(fderiv ℝ f x).det| ≤ 2 * K ^ 2 := by
    intro x hx
    calc |(fderiv ℝ f x).det| ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 :=
          OMA.S_mo_370461.Proof.det_le_two_sq (fderiv ℝ f x)
      _ ≤ 2 * K ^ 2 := by gcongr; exact hK_bd x hx
  let M : ℝ := 2 * K ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hΩ₁_vol_lt : volume Ω₁ < ⊤ := hΩ₁_bdd.measure_lt_top
  let V : ℝ := volume.real Ω₁
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let A_coef : ℝ := 4 * r * K + M + 1
  have hA_pos : 0 < A_coef := by positivity
  let ε : ℝ := c / (4 * A_coef * (V + 1))
  have hε_pos : 0 < ε := by positivity
  let B_coef : ℝ := 2 * r + 4 * r * K / ε + 1
  let C_coef : ℝ := M / ε + 1
  have hB_pos : 0 < B_coef := by positivity
  have hC_pos : 0 < C_coef := by positivity
  have hev1 : ∀ᶠ n in atTop, ∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 < c / (4 * B_coef) := by
    have hlt : (0 : ℝ) < c / (4 * B_coef) := by positivity
    exact (hconv_grad.eventually (Iio_mem_nhds hlt))
  have hev2 : ∀ᶠ n in atTop, ∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2 < c / (4 * C_coef) := by
    have hlt : (0 : ℝ) < c / (4 * C_coef) := by positivity
    exact (hconv_L2.eventually (Iio_mem_nhds hlt))
  rcases (hev1.and hev2).exists with ⟨n, hn1, hn2⟩
  rcases OMA.S_mo_370461.Proof.bounded_fderiv_of_contDiffOn hΩ₁_open hΩ₁_bdd (hfn_c1 n) with
    ⟨Kn, hKn_nonneg, hKn_bd⟩
  have hfn_cont_fd : ContinuousOn (fderiv ℝ (f_n n)) Ω₁ := by
    have h1 := ((hfn_c1 n).mono subset_closure).continuousOn_fderivWithin hΩ₁_open.uniqueDiffOn le_rfl
    exact h1.congr fun x hx => (fderivWithin_of_isOpen hΩ₁_open hx).symm
  have hf_cont_fd : ContinuousOn (fderiv ℝ f) Ω₁ := by
    have h1 := (hf_c1.mono subset_closure).continuousOn_fderivWithin hΩ₁_open.uniqueDiffOn le_rfl
    exact h1.congr fun x hx => (fderivWithin_of_isOpen hΩ₁_open hx).symm
  have hdiff_fd_int : IntegrableOn (fun x => ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) Ω₁ volume := by
    refine IntegrableOn.of_bound hΩ₁_vol_lt ?_ ((Kn + K) ^ 2) ?_
    · exact (((hfn_cont_fd.sub hf_cont_fd).norm.pow 2).aestronglyMeasurable hΩ₁_open.measurableSet)
    · filter_upwards [ae_restrict_mem hΩ₁_open.measurableSet] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ≤ Kn + K :=
        le_trans (norm_sub_le _ _) (add_le_add (hKn_bd x hx) (hK_bd x hx))
      gcongr
  have hdiff_f_int : IntegrableOn (fun x => ‖f_n n x - f x‖ ^ 2) Ω₁ volume := by
    have hcont : ContinuousOn (fun x => ‖f_n n x - f x‖ ^ 2) (closure Ω₁) :=
      (((hfn_c1 n).continuousOn.sub hf_c1.continuousOn).norm.pow 2)
    exact (hcont.integrableOn_compact hcl₁_comp).mono_set subset_closure
  have hlhs_int : IntegrableOn (fun x => (fderiv ℝ (f_n n) x).det * g (f_n n x)) Ω₁ volume := by
    have hdet_cont : ContinuousOn (fun x => (fderiv ℝ (f_n n) x).det) Ω₁ := by
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have heq : ∀ x, (fderiv ℝ (f_n n) x).det =
          ((fderiv ℝ (f_n n) x) (b 0)) 0 * ((fderiv ℝ (f_n n) x) (b 1)) 1 -
          ((fderiv ℝ (f_n n) x) (b 0)) 1 * ((fderiv ℝ (f_n n) x) (b 1)) 0 := by
        intro x
        change LinearMap.det (fderiv ℝ (f_n n) x).toLinearMap = _
        rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, b]
        ring
      simp_rw [heq]
      have hent : ∀ i j : Fin 2, ContinuousOn (fun x => ((fderiv ℝ (f_n n) x) (b j)) i) Ω₁ := by
        intro i j
        exact ((EuclideanSpace.proj i).continuous.comp
          (ContinuousLinearMap.apply ℝ OMA.S_mo_370461.Proof.E2 (b j)).continuous).comp_continuousOn
          hfn_cont_fd
      exact ((hent 0 0).mul (hent 1 1)).sub ((hent 1 0).mul (hent 0 1))
    have hg_fn_cont : ContinuousOn (fun x => g (f_n n x)) Ω₁ :=
      hg_cont.comp_continuousOn ((hfn_c1 n).continuousOn.mono subset_closure)
    refine IntegrableOn.of_bound hΩ₁_vol_lt
      ((hdet_cont.mul hg_fn_cont).aestronglyMeasurable hΩ₁_open.measurableSet)
      ((2 * Kn ^ 2) * r) ?_
    filter_upwards [ae_restrict_mem hΩ₁_open.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
    have hdet_bd : |(fderiv ℝ (f_n n) x).det| ≤ 2 * Kn ^ 2 := by
      calc |(fderiv ℝ (f_n n) x).det| ≤ 2 * ‖fderiv ℝ (f_n n) x‖ ^ 2 :=
            OMA.S_mo_370461.Proof.det_le_two_sq (fderiv ℝ (f_n n) x)
        _ ≤ 2 * Kn ^ 2 := by gcongr; exact hKn_bd x hx
    exact mul_le_mul hdet_bd (hg_le_r _) (hg_nonneg _) (by positivity)
  have hconst_int : IntegrableOn (fun _ : OMA.S_mo_370461.Proof.E2 => A_coef * ε) Ω₁ volume :=
    integrableOn_const (hs := hΩ₁_vol_lt.ne)
  have hrhs_int : IntegrableOn (fun x =>
      A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 +
      C_coef * ‖f_n n x - f x‖ ^ 2) Ω₁ volume :=
    (hconst_int.add (hdiff_fd_int.const_mul B_coef)).add (hdiff_f_int.const_mul C_coef)
  have hpt : ∀ x ∈ Ω₁, (fderiv ℝ (f_n n) x).det * g (f_n n x) ≤
      A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 +
      C_coef * ‖f_n n x - f x‖ ^ 2 := by
    intro x hx
    set d1 := ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖
    set d2 := ‖f_n n x - f x‖
    have hd1_nn : 0 ≤ d1 := norm_nonneg _
    have hd2_nn : 0 ≤ d2 := norm_nonneg _
    have hdet_diff : |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| ≤
        2 * d1 ^ 2 + 4 * K * d1 := by
      have h0 := OMA.S_mo_370461.Proof.det_sub_det_le (fderiv ℝ (f_n n) x) (fderiv ℝ f x)
      have hK' := hK_bd x hx
      nlinarith
    have hsplit : (fderiv ℝ (f_n n) x).det * g (f_n n x) ≤
        r * |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| + M * d2 := by
      have h1 : ((fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det) * g (f_n n x) ≤
          r * |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| := by
        calc ((fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det) * g (f_n n x)
            ≤ |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| * g (f_n n x) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hg_nonneg _)
          _ ≤ |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| * r :=
              mul_le_mul_of_nonneg_left (hg_le_r _) (abs_nonneg _)
          _ = r * |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| := mul_comm _ _
      have h2 : (fderiv ℝ f x).det * g (f_n n x) ≤ M * d2 := by
        calc (fderiv ℝ f x).det * g (f_n n x)
            ≤ |(fderiv ℝ f x).det| * g (f_n n x) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hg_nonneg _)
          _ ≤ M * d2 := mul_le_mul (hM_bd x hx) (hg_fn_le n x hx) (hg_nonneg _) hM_nonneg
      linarith
    have ham1 : d1 ≤ ε + d1 ^ 2 / ε := by
      have hsq : 0 ≤ (d1 - ε) ^ 2 := sq_nonneg _
      have hmul : d1 * ε ≤ ε * ε + d1 ^ 2 := by nlinarith
      rw [← mul_le_mul_iff_left₀ hε_pos]
      calc d1 * ε ≤ ε * ε + d1 ^ 2 := hmul
        _ = (ε + d1 ^ 2 / ε) * ε := by field_simp
    have ham2 : d2 ≤ ε + d2 ^ 2 / ε := by
      have hsq : 0 ≤ (d2 - ε) ^ 2 := sq_nonneg _
      have hmul : d2 * ε ≤ ε * ε + d2 ^ 2 := by nlinarith
      rw [← mul_le_mul_iff_left₀ hε_pos]
      calc d2 * ε ≤ ε * ε + d2 ^ 2 := hmul
        _ = (ε + d2 ^ 2 / ε) * ε := by field_simp
    have h4rK : 0 ≤ 4 * r * K := by positivity
    have hstep1 : r * (2 * d1 ^ 2 + 4 * K * d1) + M * d2 ≤
        (4 * r * K + M) * ε + (2 * r + 4 * r * K / ε) * d1 ^ 2 + (M / ε) * d2 ^ 2 := by
      have h1' : 4 * r * K * d1 ≤ 4 * r * K * (ε + d1 ^ 2 / ε) :=
        mul_le_mul_of_nonneg_left ham1 h4rK
      have h2' : M * d2 ≤ M * (ε + d2 ^ 2 / ε) :=
        mul_le_mul_of_nonneg_left ham2 hM_nonneg
      have hdiv1 : 4 * r * K * (d1 ^ 2 / ε) = (4 * r * K / ε) * d1 ^ 2 := by ring
      have hdiv2 : M * (d2 ^ 2 / ε) = (M / ε) * d2 ^ 2 := by ring
      linarith
    have hstep2 : (4 * r * K + M) * ε + (2 * r + 4 * r * K / ε) * d1 ^ 2 + (M / ε) * d2 ^ 2 ≤
        A_coef * ε + B_coef * d1 ^ 2 + C_coef * d2 ^ 2 := by
      dsimp only [A_coef, B_coef, C_coef]
      have : 0 ≤ d1 ^ 2 := sq_nonneg _
      have : 0 ≤ d2 ^ 2 := sq_nonneg _
      linarith
    have hstep0 : r * |(fderiv ℝ (f_n n) x).det - (fderiv ℝ f x).det| + M * d2 ≤
        r * (2 * d1 ^ 2 + 4 * K * d1) + M * d2 := by
      gcongr
    linarith
  have hint_le : ∫ x in Ω₁, (fderiv ℝ (f_n n) x).det * g (f_n n x) ≤
      A_coef * ε * V +
      B_coef * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) +
      C_coef * (∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2) := by
    have hmono := setIntegral_mono_on hlhs_int hrhs_int hΩ₁_open.measurableSet hpt
    have h12 : IntegrableOn (fun x => A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2)
        Ω₁ volume := hconst_int.add (hdiff_fd_int.const_mul B_coef)
    have hadd1 : ∫ x in Ω₁, (A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) +
        C_coef * ‖f_n n x - f x‖ ^ 2 =
        (∫ x in Ω₁, A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) +
        ∫ x in Ω₁, C_coef * ‖f_n n x - f x‖ ^ 2 :=
      integral_add h12 (hdiff_f_int.const_mul C_coef)
    have hadd2 : ∫ x in Ω₁, A_coef * ε + B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 =
        (∫ _ in Ω₁, A_coef * ε) +
        ∫ x in Ω₁, B_coef * ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2 :=
      integral_add hconst_int (hdiff_fd_int.const_mul B_coef)
    rw [hadd1, hadd2, setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hmono
    dsimp only [V]
    linarith
  have hterm1 : A_coef * ε * V ≤ c / 4 := by
    have hpos : 0 < 4 * A_coef * (V + 1) := by positivity
    have heq : A_coef * ε * V = (A_coef * c * V) / (4 * A_coef * (V + 1)) := by
      dsimp only [ε]; ring
    rw [heq, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hterm2 : B_coef * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) < c / 4 := by
    calc B_coef * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2)
        < B_coef * (c / (4 * B_coef)) := mul_lt_mul_of_pos_left hn1 hB_pos
      _ = c / 4 := by field_simp
  have hterm3 : C_coef * (∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2) < c / 4 := by
    calc C_coef * (∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2)
        < C_coef * (c / (4 * C_coef)) := mul_lt_mul_of_pos_left hn2 hC_pos
      _ = c / 4 := by field_simp
  have hc_le := hc_le_int n
  linarith
