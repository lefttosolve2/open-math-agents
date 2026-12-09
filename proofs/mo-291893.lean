import OMAStatements.S_mo_291893
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_291893
noncomputable section

/-- Homogeneous space `ℂP²` realized as `Projectivization ℂ (Fin 3 → ℂ)`. -/
private abbrev CP2 : Type := Projectivization ℂ (Fin 3 → ℂ)

private abbrev V3 : Type := {v : Fin 3 → ℂ // v ≠ 0}

private def v3Proj (v : V3) : CP2 := Projectivization.mk ℂ v.1 v.2

private lemma v3Proj_surjective : Function.Surjective v3Proj := by
  intro p
  exact ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩

private lemma v3Proj_eq_iff (v w : V3) :
    v3Proj v = v3Proj w ↔ ∃ c : ℂ, c ≠ 0 ∧ v.1 = c • w.1 := by
  rw [v3Proj, v3Proj, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : ℂ), u.ne_zero, hu.symm⟩
  · rintro ⟨c, hc, hcw⟩
    exact ⟨Units.mk0 c hc, hcw.symm⟩

private instance instTopologicalSpaceCP2 : TopologicalSpace CP2 :=
  TopologicalSpace.coinduced v3Proj instTopologicalSpaceSubtype

private lemma isQuotientMap_v3Proj : Topology.IsQuotientMap v3Proj :=
  ⟨⟨rfl⟩, v3Proj_surjective⟩

private lemma continuous_v3Proj : Continuous v3Proj :=
  isQuotientMap_v3Proj.continuous

private lemma isOpen_cp2_iff (U : Set CP2) :
    IsOpen U ↔ IsOpen (v3Proj ⁻¹' U) :=
  Iff.rfl

/-- Standard affine open `U_j = {[Z₀ : Z₁ : Z₂] | Z_j ≠ 0}` in `ℂP²`. -/
private def cp2Open (j : Fin 3) : Set CP2 :=
  {p : CP2 | p.rep j ≠ 0}

private lemma mem_cp2Open_v3Proj (j : Fin 3) (v : V3) :
    v3Proj v ∈ cp2Open j ↔ v.1 j ≠ 0 := by
  have hrep : v3Proj v = v3Proj ⟨(v3Proj v).rep, (v3Proj v).rep_nonzero⟩ :=
    (v3Proj v).mk_rep.symm
  obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
  have hj : v.1 j = c * (v3Proj v).rep j := congrFun hcv j
  change (v3Proj v).rep j ≠ 0 ↔ v.1 j ≠ 0
  rw [hj, mul_ne_zero_iff]
  exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

private lemma isOpen_cp2Open (j : Fin 3) : IsOpen (cp2Open j) := by
  rw [isOpen_cp2_iff]
  have heq : v3Proj ⁻¹' cp2Open j = {v : V3 | v.1 j ≠ 0} := by
    ext v; exact mem_cp2Open_v3Proj j v
  rw [heq]
  exact isOpen_ne.preimage ((continuous_apply j).comp continuous_subtype_val)

private lemma exists_mem_cp2Open (p : CP2) : ∃ j : Fin 3, p ∈ cp2Open j := by
  by_contra h
  apply p.rep_nonzero
  funext j
  by_contra hj
  exact h ⟨j, hj⟩

/-- Inhomogeneous coordinate map `U_j → ComplexSpace 2`. -/
private def cp2ChartTo (j : Fin 3) (p : CP2) : ComplexSpace 2 :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun l : Fin 2 =>
    p.rep (j.succAbove l) / p.rep j

private lemma cp2ChartTo_v3Proj (j : Fin 3) (v : V3) :
    cp2ChartTo j (v3Proj v) =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun l : Fin 2 =>
        v.1 (j.succAbove l) / v.1 j := by
  have hrep : v3Proj v = v3Proj ⟨(v3Proj v).rep, (v3Proj v).rep_nonzero⟩ :=
    (v3Proj v).mk_rep.symm
  obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
  ext l
  have h1 : v.1 (j.succAbove l) = c * (v3Proj v).rep (j.succAbove l) :=
    congrFun hcv (j.succAbove l)
  have h2 : v.1 j = c * (v3Proj v).rep j := congrFun hcv j
  change (v3Proj v).rep (j.succAbove l) / (v3Proj v).rep j =
    v.1 (j.succAbove l) / v.1 j
  rw [h1, h2, mul_div_mul_left _ _ hc]

private def cp2ChartInvVec (j : Fin 3) (u : ComplexSpace 2) : Fin 3 → ℂ :=
  j.insertNth (1 : ℂ) (fun l : Fin 2 => u l)

private lemma cp2ChartInvVec_ne_zero (j : Fin 3) (u : ComplexSpace 2) :
    cp2ChartInvVec j u ≠ 0 := by
  intro h
  have h1 : cp2ChartInvVec j u j = 0 := congrFun h j
  simp [cp2ChartInvVec] at h1

private def cp2ChartInv (j : Fin 3) (u : ComplexSpace 2) : CP2 :=
  Projectivization.mk ℂ (cp2ChartInvVec j u) (cp2ChartInvVec_ne_zero j u)

private lemma cp2ChartInv_mem (j : Fin 3) (u : ComplexSpace 2) :
    cp2ChartInv j u ∈ cp2Open j := by
  change v3Proj ⟨cp2ChartInvVec j u, cp2ChartInvVec_ne_zero j u⟩ ∈ cp2Open j
  rw [mem_cp2Open_v3Proj]
  simp [cp2ChartInvVec]

private lemma cp2Chart_left_inv (j : Fin 3) {p : CP2} (hp : p ∈ cp2Open j) :
    cp2ChartInv j (cp2ChartTo j p) = p := by
  have hp' : p.rep j ≠ 0 := hp
  have hmk : p = v3Proj ⟨p.rep, p.rep_nonzero⟩ := p.mk_rep.symm
  let w : V3 := ⟨cp2ChartInvVec j (cp2ChartTo j p), cp2ChartInvVec_ne_zero j (cp2ChartTo j p)⟩
  change v3Proj w = p
  conv_rhs => rw [hmk]
  rw [v3Proj_eq_iff]
  refine ⟨(p.rep j)⁻¹, inv_ne_zero hp', ?_⟩
  funext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp [w, cp2ChartInvVec, inv_mul_cancel₀ hp']
  · intro l
    simp [w, cp2ChartInvVec, cp2ChartTo, div_eq_inv_mul]

private lemma cp2Chart_right_inv (j : Fin 3) (u : ComplexSpace 2) :
    cp2ChartTo j (cp2ChartInv j u) = u := by
  let w : V3 := ⟨cp2ChartInvVec j u, cp2ChartInvVec_ne_zero j u⟩
  change cp2ChartTo j (v3Proj w) = u
  rw [cp2ChartTo_v3Proj]
  ext l
  change cp2ChartInvVec j u (j.succAbove l) / cp2ChartInvVec j u j = u l
  simp [cp2ChartInvVec]

private lemma continuousOn_cp2ChartTo (j : Fin 3) :
    ContinuousOn (cp2ChartTo j) (cp2Open j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : Topology.IsQuotientMap
      (fun v : {v : V3 // v3Proj v ∈ cp2Open j} =>
        (⟨v3Proj v.1, v.2⟩ : cp2Open j)) :=
    isQuotientMap_v3Proj.restrictPreimage_isOpen (isOpen_cp2Open j)
  rw [hq.continuous_iff]
  have heq : (Set.domRestrict (cp2Open j) (cp2ChartTo j) ∘
      fun v : {v : V3 // v3Proj v ∈ cp2Open j} => (⟨v3Proj v.1, v.2⟩ : cp2Open j)) =
      fun v => (EuclideanSpace.equiv (Fin 2) ℂ).symm
        (fun l : Fin 2 => v.1.1 (j.succAbove l) / v.1.1 j) := by
    funext v
    exact cp2ChartTo_v3Proj j v.1
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp (continuous_pi fun l => ?_)
  have hc : Continuous (fun v : {v : V3 // v3Proj v ∈ cp2Open j} => v.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply (j.succAbove l)).comp hc).div
    ((continuous_apply j).comp hc) fun v => (mem_cp2Open_v3Proj j v.1).mp v.2

private lemma continuous_cp2ChartInv (j : Fin 3) :
    Continuous (cp2ChartInv j) := by
  have hv : Continuous (cp2ChartInvVec j) := by
    refine continuous_pi fun k => ?_
    refine Fin.succAboveCases j ?_ ?_ k
    · simpa [cp2ChartInvVec] using continuous_const
    · intro l
      simpa [cp2ChartInvVec] using (EuclideanSpace.proj (𝕜 := ℂ) l).continuous
  exact continuous_v3Proj.comp (hv.subtype_mk (cp2ChartInvVec_ne_zero j))

/-- Standard inhomogeneous holomorphic chart `U_j ≃ ComplexSpace 2` on `ℂP²`. -/
private def cp2Chart (j : Fin 3) : OpenPartialHomeomorph CP2 (ComplexSpace 2) where
  toFun := cp2ChartTo j
  invFun := cp2ChartInv j
  source := cp2Open j
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := cp2ChartInv_mem j u
  left_inv' _ hp := cp2Chart_left_inv j hp
  right_inv' u _ := cp2Chart_right_inv j u
  open_source := isOpen_cp2Open j
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_cp2ChartTo j
  continuousOn_invFun := (continuous_cp2ChartInv j).continuousOn

/-- Homogeneous norm-squared ratio `|Z_j|² / (|Z₀|² + |Z₁|² + |Z₂|²)` on `ℂP²`. -/
private def cp2NormRatio (j : Fin 3) (p : CP2) : ℝ :=
  ‖p.rep j‖ ^ 2 / ∑ k : Fin 3, ‖p.rep k‖ ^ 2

private lemma sum_norm_sq_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    0 < ∑ k : Fin 3, ‖v k‖ ^ 2 := by
  have hex : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra h
    apply hv
    funext k
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ => sq_nonneg ‖v k‖)
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩

private lemma cp2NormRatio_v3Proj (j : Fin 3) (v : V3) :
    cp2NormRatio j (v3Proj v) = ‖v.1 j‖ ^ 2 / ∑ k : Fin 3, ‖v.1 k‖ ^ 2 := by
  have hrep : v3Proj v = v3Proj ⟨(v3Proj v).rep, (v3Proj v).rep_nonzero⟩ :=
    (v3Proj v).mk_rep.symm
  obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
  have hn : ∀ k, ‖v.1 k‖ ^ 2 = ‖c‖ ^ 2 * ‖(v3Proj v).rep k‖ ^ 2 := fun k => by
    have hk : v.1 k = c * (v3Proj v).rep k := congrFun hcv k
    rw [hk, norm_mul, mul_pow]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  simp only [cp2NormRatio, hn, ← Finset.mul_sum, mul_div_mul_left _ _ hc2]

private lemma continuous_cp2NormPair (i j : Fin 3) :
    Continuous (fun p : CP2 =>
      p.rep i * starRingEnd ℂ (p.rep j) /
        ((∑ k : Fin 3, ‖p.rep k‖ ^ 2 : ℝ) : ℂ)) := by
  rw [isQuotientMap_v3Proj.continuous_iff]
  have heq : ((fun p : CP2 =>
      p.rep i * starRingEnd ℂ (p.rep j) /
        ((∑ k : Fin 3, ‖p.rep k‖ ^ 2 : ℝ) : ℂ)) ∘ v3Proj) =
      fun v : V3 => v.1 i * starRingEnd ℂ (v.1 j) /
        ((∑ k : Fin 3, ‖v.1 k‖ ^ 2 : ℝ) : ℂ) := by
    funext v
    have hrep : v3Proj v = v3Proj ⟨(v3Proj v).rep, (v3Proj v).rep_nonzero⟩ :=
      (v3Proj v).mk_rep.symm
    obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
    have hk : ∀ k, v.1 k = c * (v3Proj v).rep k := fun k => congrFun hcv k
    have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
    have hnum : v.1 i * starRingEnd ℂ (v.1 j) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ((v3Proj v).rep i * starRingEnd ℂ ((v3Proj v).rep j)) := by
      have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hk i, hk j, map_mul]
      calc (c * (v3Proj v).rep i) * (starRingEnd ℂ c * starRingEnd ℂ ((v3Proj v).rep j))
          = (c * starRingEnd ℂ c) * ((v3Proj v).rep i * starRingEnd ℂ ((v3Proj v).rep j)) := by
              ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((v3Proj v).rep i * starRingEnd ℂ ((v3Proj v).rep j)) := by
              rw [hcc]
    have hden : ((∑ k : Fin 3, ‖v.1 k‖ ^ 2 : ℝ) : ℂ) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ((∑ k : Fin 3, ‖(v3Proj v).rep k‖ ^ 2 : ℝ) : ℂ) := by
      have hr : ∑ k : Fin 3, ‖v.1 k‖ ^ 2 =
          ‖c‖ ^ 2 * ∑ k : Fin 3, ‖(v3Proj v).rep k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hk k, norm_mul, mul_pow]
      rw [hr, Complex.ofReal_mul]
    simp only [Function.comp_apply, hnum, hden, mul_div_mul_left _ _ hc2]
  rw [heq]
  have hci : Continuous (fun v : V3 => v.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hcj : Continuous (fun v : V3 => starRingEnd ℂ (v.1 j)) :=
    Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val)
  have hcd : Continuous (fun v : V3 => ((∑ k : Fin 3, ‖v.1 k‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
      (((continuous_apply k).comp continuous_subtype_val).norm.pow 2))
  exact (hci.mul hcj).div hcd fun v =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sum_norm_sq_pos v.2))

private instance instT2SpaceCP2 : T2Space CP2 := by
  rw [t2_iff_isClosed_diagonal]
  let F : CP2 → Fin 3 → Fin 3 → ℂ := fun p i j =>
    p.rep i * starRingEnd ℂ (p.rep j) /
      ((∑ k : Fin 3, ‖p.rep k‖ ^ 2 : ℝ) : ℂ)
  have hF_cont : Continuous F :=
    continuous_pi fun i => continuous_pi fun j => continuous_cp2NormPair i j
  have hF_inj : Function.Injective F := by
    intro p q hpq
    obtain ⟨j, hj⟩ := exists_mem_cp2Open p
    have hjj : F p j j = F q j j := congrFun (congrFun hpq j) j
    have hpos : 0 < ‖p.rep j‖ ^ 2 / ∑ k : Fin 3, ‖p.rep k‖ ^ 2 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hj)) (sum_norm_sq_pos p.rep_nonzero)
    have hqj : q.rep j ≠ 0 := by
      intro h0
      have hfq : F q j j = 0 := by simp [F, h0]
      have hfp : (F p j j).re = ‖p.rep j‖ ^ 2 / ∑ k : Fin 3, ‖p.rep k‖ ^ 2 := by
        simp only [F, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div,
          Complex.ofReal_re]
      rw [hjj, hfq, Complex.zero_re] at hfp
      linarith
    have hchart : cp2ChartTo j p = cp2ChartTo j q := by
      ext l
      have hlj : F p (j.succAbove l) j = F q (j.succAbove l) j :=
        congrFun (congrFun hpq (j.succAbove l)) j
      have hdiv : ∀ r : CP2, r.rep j ≠ 0 →
          F r (j.succAbove l) j / F r j j = r.rep (j.succAbove l) / r.rep j := by
        intro r hr
        have hd : ((∑ k : Fin 3, ‖r.rep k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (sum_norm_sq_pos r.rep_nonzero))
        have hcj : starRingEnd ℂ (r.rep j) ≠ 0 := (map_ne_zero _).mpr hr
        simp only [F, div_div_div_cancel_right₀ hd]
        exact mul_div_mul_right _ _ hcj
      change p.rep (j.succAbove l) / p.rep j = q.rep (j.succAbove l) / q.rep j
      rw [← hdiv p hj, ← hdiv q hqj, hlj, hjj]
    rw [← cp2Chart_left_inv j hj, ← cp2Chart_left_inv j hqj, hchart]
  have hdiag : Set.diagonal CP2 = (fun pq : CP2 × CP2 => (F pq.1, F pq.2)) ⁻¹'
      Set.diagonal (Fin 3 → Fin 3 → ℂ) := by
    ext ⟨p, q⟩
    exact ⟨fun h => congrArg F h, fun h => hF_inj h⟩
  rw [hdiag]
  exact isClosed_diagonal.preimage (hF_cont.prodMap hF_cont)

private instance instCompactSpaceCP2 : CompactSpace CP2 := by
  constructor
  let S : Set (ComplexSpace 3) := Metric.sphere 0 1
  have hS_ne : ∀ w : S, (fun k : Fin 3 => w.1 k) ≠ 0 := by
    intro w h0
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have h0' : w.1 = 0 := by ext k; exact congrFun h0 k
    rw [h0', norm_zero] at hw
    norm_num at hw
  let g : S → CP2 := fun w => v3Proj ⟨fun k => w.1 k, hS_ne w⟩
  have hg_cont : Continuous g :=
    continuous_v3Proj.comp ((continuous_pi fun k =>
      ((continuous_apply k).comp (EuclideanSpace.equiv (Fin 3) ℂ).continuous).comp
        continuous_subtype_val).subtype_mk _)
  have hg_surj : Set.range g = Set.univ := by
    ext p
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    let w0 : ComplexSpace 3 := (WithLp.equiv 2 (Fin 3 → ℂ)).symm p.rep
    have hw0 : ‖w0‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      exact p.rep_nonzero (funext fun k => congrArg (fun z : ComplexSpace 3 => z k) h0)
    let w1 : ComplexSpace 3 := (‖w0‖⁻¹ : ℝ) • w0
    have hw1 : w1 ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hw0]
    refine ⟨⟨w1, hw1⟩, ?_⟩
    conv_rhs => rw [← p.mk_rep]
    change v3Proj _ = v3Proj ⟨p.rep, p.rep_nonzero⟩
    rw [v3Proj_eq_iff]
    refine ⟨((‖w0‖⁻¹ : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (inv_ne_zero hw0), ?_⟩
    funext k
    simp [w1, w0, Complex.real_smul]
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [← hg_surj]
  exact isCompact_range hg_cont

private instance instSecondCountableTopologyCP2 : SecondCountableTopology CP2 := by
  have hsc : ∀ j : Fin 3, SecondCountableTopology (cp2Open j) := fun j =>
    (((cp2Chart j).toHomeomorphSourceTarget).trans
      (Homeomorph.Set.univ (ComplexSpace 2))).secondCountableTopology
  let base : ∀ j : Fin 3, Set (Set (cp2Open j)) := fun j =>
    @TopologicalSpace.countableBasis (cp2Open j) _ (hsc j)
  let B : Set (Set CP2) :=
    ⋃ j : Fin 3, (fun V : Set (cp2Open j) => Subtype.val '' V) '' base j
  have hB_cnt : B.Countable :=
    Set.countable_iUnion fun j =>
      (@TopologicalSpace.countable_countableBasis (cp2Open j) _ (hsc j)).image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W hW
      simp only [B, Set.mem_iUnion, Set.mem_image] at hW
      obtain ⟨j, V, hV, rfl⟩ := hW
      exact (isOpen_cp2Open j).isOpenMap_subtype_val V
        (@TopologicalSpace.isOpen_of_mem_countableBasis (cp2Open j) _ (hsc j) V hV)
    · intro p U hp hU
      obtain ⟨j, hj⟩ := exists_mem_cp2Open p
      have hU' : IsOpen ((Subtype.val : cp2Open j → CP2) ⁻¹' U) :=
        hU.preimage continuous_subtype_val
      obtain ⟨V, hVB, hpV, hVU⟩ :=
        (@TopologicalSpace.isBasis_countableBasis (cp2Open j) _
          (hsc j)).exists_subset_of_mem_open (show (⟨p, hj⟩ : cp2Open j) ∈ _ from hp) hU'
      refine ⟨Subtype.val '' V, ?_, ⟨⟨p, hj⟩, hpV, rfl⟩, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨j, V, hVB, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact hVU hq
  exact ⟨⟨B, hB_cnt, hB_basis.eq_generateFrom⟩⟩

private def cp2ChartIdx (p : CP2) : Fin 3 :=
  if p.rep 0 ≠ 0 then 0 else if p.rep 1 ≠ 0 then 1 else 2

private lemma mem_cp2Open_chartIdx (p : CP2) : p ∈ cp2Open (cp2ChartIdx p) := by
  unfold cp2ChartIdx
  by_cases h0 : p.rep 0 ≠ 0
  · rw [if_pos h0]; exact h0
  · rw [if_neg h0]
    by_cases h1 : p.rep 1 ≠ 0
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      obtain ⟨j, hj⟩ := exists_mem_cp2Open p
      fin_cases j
      · exact absurd hj h0
      · exact absurd hj h1
      · exact hj

private instance instChartedSpaceCP2 : ChartedSpace (ComplexSpace 2) CP2 where
  atlas := Set.range cp2Chart
  chartAt p := cp2Chart (cp2ChartIdx p)
  mem_chart_source p := mem_cp2Open_chartIdx p
  chart_mem_atlas p := ⟨cp2ChartIdx p, rfl⟩

private lemma contDiffOn_cp2Transition (i j : Fin 3) :
    ContDiffOn ℂ (⊤ : ℕ∞) (cp2Chart j ∘ (cp2Chart i).symm)
      ((cp2Chart i).symm ⁻¹' (cp2Open j) ∩ Set.univ) := by
  have heq : (cp2Chart j ∘ (cp2Chart i).symm) =
      fun u : ComplexSpace 2 => (EuclideanSpace.equiv (Fin 2) ℂ).symm fun l : Fin 2 =>
        cp2ChartInvVec i u (j.succAbove l) / cp2ChartInvVec i u j := by
    funext u
    exact cp2ChartTo_v3Proj j ⟨cp2ChartInvVec i u, cp2ChartInvVec_ne_zero i u⟩
  have hcoord : ∀ k : Fin 3, ContDiff ℂ (⊤ : ℕ∞) (fun u : ComplexSpace 2 =>
    cp2ChartInvVec i u k) := by
    intro k
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa [cp2ChartInvVec] using (contDiff_const : ContDiff ℂ (⊤ : ℕ∞) fun _ : ComplexSpace 2 =>
        (1 : ℂ))
    · intro l
      simpa [cp2ChartInvVec] using (EuclideanSpace.proj (𝕜 := ℂ) l).contDiff
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun l => ?_)
  refine (hcoord (j.succAbove l)).contDiffOn.div (hcoord j).contDiffOn ?_
  rintro u ⟨hu, _⟩
  exact (mem_cp2Open_v3Proj j ⟨cp2ChartInvVec i u, cp2ChartInvVec_ne_zero i u⟩).mp hu

private instance instHasGroupoidComplexCP2 :
    HasGroupoid CP2 (contDiffGroupoid (⊤ : ℕ∞) (modelComplex 2)) where
  compatible := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [cp2Chart, Set.inter_comm] using contDiffOn_cp2Transition i j
    · simpa [cp2Chart, Set.inter_comm] using contDiffOn_cp2Transition j i

private instance instIsManifoldComplexCP2 : IsManifold (modelComplex 2) (⊤ : ℕ∞) CP2 := ⟨⟩

private instance instHasGroupoidRealCP2 :
    HasGroupoid CP2 (contDiffGroupoid (⊤ : ℕ∞) (modelReal 2)) where
  compatible := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [cp2Chart, Set.inter_comm] using (contDiffOn_cp2Transition i j).restrict_scalars ℝ
    · simpa [cp2Chart, Set.inter_comm] using (contDiffOn_cp2Transition j i).restrict_scalars ℝ

private instance instIsManifoldRealCP2 : IsManifold (modelReal 2) (⊤ : ℕ∞) CP2 := ⟨⟩

/-! ### Smoothness criterion, projectivity, and singular point `p₀ = [1 : 0 : 0]` -/

private lemma contDiff_cp2ChartInvVec (i k : Fin 3) :
    ContDiff ℂ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => cp2ChartInvVec i u k) := by
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa [cp2ChartInvVec] using
      (contDiff_const : ContDiff ℂ (⊤ : ℕ∞) fun _ : ComplexSpace 2 => (1 : ℂ))
  · intro l
    simpa [cp2ChartInvVec] using (EuclideanSpace.proj (𝕜 := ℂ) l).contDiff

private abbrev cp2Trans (i j : Fin 3) : ComplexSpace 2 → ComplexSpace 2 :=
  cp2Chart j ∘ (cp2Chart i).symm

private lemma isOpen_cp2TransDom (i j : Fin 3) :
    IsOpen ((cp2Chart i).symm ⁻¹' cp2Open j) :=
  (isOpen_cp2Open j).preimage (continuous_cp2ChartInv i)

private lemma contDiffOn_cp2Trans_complex (i j : Fin 3) :
    ContDiffOn ℂ (⊤ : ℕ∞) (cp2Trans i j) ((cp2Chart i).symm ⁻¹' cp2Open j) := by
  simpa [cp2Trans] using contDiffOn_cp2Transition i j

private lemma contDiffOn_cp2Trans_real (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cp2Trans i j) ((cp2Chart i).symm ⁻¹' cp2Open j) :=
  (contDiffOn_cp2Trans_complex i j).restrict_scalars ℝ

private lemma contMDiffOn_cp2_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : CP2 → F} {U : Set CP2}
    (hf : ∀ j : Fin 3, ContDiffOn ℂ (⊤ : ℕ∞) (f ∘ (cp2Chart j).symm) ((cp2Chart j).symm ⁻¹' U)) :
    ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ F) (⊤ : ℕ∞) f U := by
  intro p hp
  let j : Fin 3 := cp2ChartIdx p
  have hpj : p ∈ cp2Open j := mem_cp2Open_chartIdx p
  rw [contMDiffWithinAt_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousWithinAt (f ∘ (cp2Chart j).symm)
        ((cp2Chart j).symm ⁻¹' U) (cp2Chart j p) :=
      (hf j).continuousOn (cp2Chart j p) (by simpa [cp2Chart, cp2Chart_left_inv j hpj] using hp)
    have hcomp : ContinuousWithinAt ((f ∘ (cp2Chart j).symm) ∘ cp2Chart j)
        (U ∩ cp2Open j) p :=
      hcont.comp ((cp2Chart j).continuousOn.continuousWithinAt hpj |>.mono Set.inter_subset_right)
        (fun q hq => by simpa [cp2Chart, cp2Chart_left_inv j hq.2] using hq.1)
    have hcomp' : ContinuousWithinAt f (U ∩ cp2Open j) p :=
      hcomp.congr (fun q hq => by simp [cp2Chart, cp2Chart_left_inv j hq.2])
        (by simp [cp2Chart, cp2Chart_left_inv j hpj])
    exact (continuousWithinAt_inter ((isOpen_cp2Open j).mem_nhds hpj)).mp hcomp'
  · have hsub : (extChartAt (modelComplex 2) p).symm ⁻¹' U ∩
        Set.range (modelComplex 2) ⊆ (cp2Chart j).symm ⁻¹' U := fun _ hu => hu.1
    exact ((hf j).mono hsub).contDiffWithinAt
      ⟨by simpa [j, chartAt, cp2Chart, cp2Chart_left_inv j hpj] using hp,
       Set.mem_range_self _⟩

private lemma contMDiffOn_cp2_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CP2 → F} {U : Set CP2}
    (hf : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (cp2Chart j).symm) ((cp2Chart j).symm ⁻¹' U)) :
    ContMDiffOn (modelReal 2) (modelWithCornersSelf ℝ F) (⊤ : ℕ∞) f U := by
  intro p hp
  let j : Fin 3 := cp2ChartIdx p
  have hpj : p ∈ cp2Open j := mem_cp2Open_chartIdx p
  rw [contMDiffWithinAt_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousWithinAt (f ∘ (cp2Chart j).symm)
        ((cp2Chart j).symm ⁻¹' U) (cp2Chart j p) :=
      (hf j).continuousOn (cp2Chart j p) (by simpa [cp2Chart, cp2Chart_left_inv j hpj] using hp)
    have hcomp : ContinuousWithinAt ((f ∘ (cp2Chart j).symm) ∘ cp2Chart j)
        (U ∩ cp2Open j) p :=
      hcont.comp ((cp2Chart j).continuousOn.continuousWithinAt hpj |>.mono Set.inter_subset_right)
        (fun q hq => by simpa [cp2Chart, cp2Chart_left_inv j hq.2] using hq.1)
    have hcomp' : ContinuousWithinAt f (U ∩ cp2Open j) p :=
      hcomp.congr (fun q hq => by simp [cp2Chart, cp2Chart_left_inv j hq.2])
        (by simp [cp2Chart, cp2Chart_left_inv j hpj])
    exact (continuousWithinAt_inter ((isOpen_cp2Open j).mem_nhds hpj)).mp hcomp'
  · have hsub : (extChartAt (modelReal 2) p).symm ⁻¹' U ∩
        Set.range (modelReal 2) ⊆ (cp2Chart j).symm ⁻¹' U := fun _ hu => hu.1
    exact ((hf j).mono hsub).contDiffWithinAt
      ⟨by simpa [j, chartAt, cp2Chart, cp2Chart_left_inv j hpj] using hp,
       Set.mem_range_self _⟩

private lemma cp2_contMDiffOn_pi_real {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : CP2 → ι → F} {U : Set CP2}
    (hf : ∀ a : ι, ContMDiffOn (modelReal 2) (modelWithCornersSelf ℝ F) (⊤ : ℕ∞) (fun x =>
      f x a) U) :
    ContMDiffOn (modelReal 2) (modelWithCornersSelf ℝ (ι → F)) (⊤ : ℕ∞) f U := by
  refine contMDiffOn_cp2_real fun j => contDiffOn_pi.mpr fun a => ?_
  have hm := (hf a).comp (by
      intro u
      let i : Fin 3 := cp2ChartIdx ((cp2Chart j).symm u)
      have hui : (cp2Chart j).symm u ∈ cp2Open i := mem_cp2Open_chartIdx _
      rw [contMDiffAt_iff]
      exact ⟨(continuous_cp2ChartInv j).continuousAt,
        ((contDiffOn_cp2Trans_real j i).contDiffAt
          ((isOpen_cp2TransDom j i).mem_nhds hui)).contDiffWithinAt⟩ :
      ContMDiff (modelReal 2) (modelReal 2) (⊤ : ℕ∞) (cp2Chart j).symm).contMDiffOn (fun _ hu =>
        hu)
  exact contMDiffOn_iff_contDiffOn.mp hm

private lemma contDiff_proj_real (l : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => u l) :=
  ((EuclideanSpace.proj (𝕜 := ℂ) l).contDiff).restrict_scalars ℝ

private lemma contMDiffOn_cp2Chart (j : Fin 3) :
    ContMDiffOn (modelComplex 2) (modelComplex 2) (⊤ : ℕ∞) (cp2Chart j) (cp2Open j) :=
  contMDiffOn_cp2_complex fun i => contDiffOn_cp2Trans_complex i j

private lemma contMDiff_cp2ChartInv (j : Fin 3) :
    ContMDiff (modelComplex 2) (modelComplex 2) (⊤ : ℕ∞) (cp2Chart j).symm := by
  intro u
  let i : Fin 3 := cp2ChartIdx ((cp2Chart j).symm u)
  have hui : (cp2Chart j).symm u ∈ cp2Open i := mem_cp2Open_chartIdx _
  rw [contMDiffAt_iff]
  refine ⟨(continuous_cp2ChartInv j).continuousAt, ?_⟩
  exact ((contDiffOn_cp2Trans_complex j i).contDiffAt
    ((isOpen_cp2TransDom j i).mem_nhds hui)).contDiffWithinAt

private lemma cp2_contMDiffOn_pi {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : CP2 → ι → F} {U : Set CP2} :
    ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (ι → F)) (⊤ : ℕ∞) f U ↔
      ∀ a : ι, ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ F) (⊤ : ℕ∞) (fun x =>
        f x a) U := by
  constructor
  · intro hf a
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι =>
      F) a).contDiff.contMDiff.comp_contMDiffOn hf
  · intro hf
    refine contMDiffOn_cp2_complex fun j => contDiffOn_pi.mpr fun a => ?_
    have hm := (hf a).comp (contMDiff_cp2ChartInv j).contMDiffOn (fun _ hu => hu)
    exact contMDiffOn_iff_contDiffOn.mp hm

private lemma contMDiffOn_cp2Ratio (i j : Fin 3) :
    ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ ℂ) (⊤ : ℕ∞)
      (fun p : CP2 => p.rep i / p.rep j) (cp2Open j) := by
  refine contMDiffOn_cp2_complex fun k => ?_
  have heq : ((fun p : CP2 => p.rep i / p.rep j) ∘ (cp2Chart k).symm) =
      fun u : ComplexSpace 2 => cp2ChartInvVec k u i / cp2ChartInvVec k u j := by
    funext u
    let w : V3 := ⟨cp2ChartInvVec k u, cp2ChartInvVec_ne_zero k u⟩
    have hrep : v3Proj w = v3Proj ⟨(v3Proj w).rep, (v3Proj w).rep_nonzero⟩ :=
      (v3Proj w).mk_rep.symm
    obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
    have hi : w.1 i = c * (v3Proj w).rep i := congrFun hcv i
    have hj : w.1 j = c * (v3Proj w).rep j := congrFun hcv j
    change (v3Proj w).rep i / (v3Proj w).rep j = w.1 i / w.1 j
    rw [hi, hj, mul_div_mul_left _ _ hc]
  rw [heq]
  refine (contDiff_cp2ChartInvVec k i).contDiffOn.div
    (contDiff_cp2ChartInvVec k j).contDiffOn fun u hu => ?_
  exact (mem_cp2Open_v3Proj j ⟨cp2ChartInvVec k u, cp2ChartInvVec_ne_zero k u⟩).mp hu

private lemma cp2_isProjective : IsProjectiveComplexManifold 2 CP2 := by
  refine ⟨2, 0, Fin.elim0, Fin.elim0, id, fun a => Fin.elim0 a, Function.injective_id, ?_, ?_⟩
  · ext p; simp
  · intro j
    let f : CP2 → Fin 2 → ℂ := fun x l => x.rep (j.succAbove l) / x.rep j
    have hf_eq : f = (EuclideanSpace.equiv (Fin 2) ℂ) ∘ cp2Chart j := by
      funext x l; rfl
    have hf_mdiff : ContMDiffOn (modelComplex 2)
        (modelWithCornersSelf ℂ (Fin 2 → ℂ)) (⊤ : ℕ∞) f (cp2Open j) := by
      rw [hf_eq]
      exact (EuclideanSpace.equiv (Fin 2) ℂ).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_cp2Chart j)
    refine ⟨isOpen_cp2Open j, hf_mdiff, ?_⟩
    intro x hx
    let g : (Fin 2 → ℂ) → CP2 := (cp2Chart j).symm ∘ (EuclideanSpace.equiv (Fin 2) ℂ).symm
    have hfa : MDifferentiableAt (modelComplex 2) (modelWithCornersSelf ℂ (Fin 2 → ℂ)) f x :=
      (hf_mdiff.mdifferentiableOn (by simp)).mdifferentiableAt ((isOpen_cp2Open j).mem_nhds hx)
    have hga : MDifferentiableAt (modelWithCornersSelf ℂ (Fin 2 → ℂ))
        (modelComplex 2) g (f x) :=
      ((contMDiff_cp2ChartInv j).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.contMDiff).mdifferentiable
        (by simp) (f x)
    have hgf : g ∘ f =ᶠ[nhds x] id := by
      filter_upwards [(isOpen_cp2Open j).mem_nhds hx] with y hy
      simp [g, hf_eq, cp2Chart, cp2Chart_left_inv j hy]
    have hcomp : (mfderiv (modelWithCornersSelf ℂ (Fin 2 → ℂ)) (modelComplex 2) g (f x)).comp
        (mfderiv (modelComplex 2) (modelWithCornersSelf ℂ (Fin 2 → ℂ)) f x) =
        ContinuousLinearMap.id ℂ (TangentSpace (modelComplex 2) x) := by
      rw [← mfderiv_comp x hga hfa, hgf.mfderiv_eq, mfderiv_id]
    exact Function.LeftInverse.injective fun v =>
      congrArg (fun L => L v) hcomp

/-- The singular point `p₀ = [1 : 0 : 0] ∈ ℂP²` of the coherent subsheaf `S`. -/
private def p0 : CP2 := cp2ChartInv 0 0

private lemma p0_mem_cp2Open_zero : p0 ∈ cp2Open 0 :=
  cp2ChartInv_mem 0 0

private lemma cp2Chart_zero_p0 : cp2Chart 0 p0 = 0 :=
  cp2Chart_right_inv 0 0

private lemma p0_rep_one : p0.rep 1 = 0 := by
  have h : ¬ p0 ∈ cp2Open 1 := by
    change ¬ v3Proj ⟨cp2ChartInvVec 0 0, cp2ChartInvVec_ne_zero 0 0⟩ ∈ cp2Open 1
    rw [mem_cp2Open_v3Proj]
    simp [cp2ChartInvVec]
  exact not_not.mp h

private lemma p0_rep_two : p0.rep 2 = 0 := by
  have h : ¬ p0 ∈ cp2Open 2 := by
    change ¬ v3Proj ⟨cp2ChartInvVec 0 0, cp2ChartInvVec_ne_zero 0 0⟩ ∈ cp2Open 2
    rw [mem_cp2Open_v3Proj]
    intro h2; exact h2 rfl
  exact not_not.mp h

private lemma compl_p0_eq : (Set.univ \ {p0} : Set CP2) = cp2Open 1 ∪ cp2Open 2 := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_union]
  constructor
  · intro hne
    by_contra h
    rw [not_or] at h
    have h1 : p.rep 1 = 0 := not_not.mp h.1
    have h2 : p.rep 2 = 0 := not_not.mp h.2
    have h0 : p ∈ cp2Open 0 := by
      obtain ⟨j, hj⟩ := exists_mem_cp2Open p
      fin_cases j
      · exact hj
      · exact absurd h1 hj
      · exact absurd h2 hj
    have hc : cp2ChartTo 0 p = 0 := by
      ext l
      fin_cases l
      · change p.rep 1 / p.rep 0 = 0; simp [h1]
      · change p.rep 2 / p.rep 0 = 0; simp [h2]
    apply hne
    rw [← cp2Chart_left_inv 0 h0, hc]
    rfl
  · rintro (h1 | h2) rfl
    · exact h1 p0_rep_one
    · exact h2 p0_rep_two

private lemma isOpen_compl_p0 : IsOpen (Set.univ \ {p0} : Set CP2) :=
  isOpen_univ.sdiff isClosed_singleton

private lemma p0_isCodim2 : IsClosedSubvarietyCodimAtLeastTwo 2 CP2 {p0} := by
  refine ⟨isClosed_singleton, ?_, ?_⟩
  · intro x
    by_cases hx : x = p0
    · subst hx
      refine ⟨cp2Open 0, 2, fun l y => cp2Chart 0 y l, isOpen_cp2Open 0, p0_mem_cp2Open_zero,
        fun l => (EuclideanSpace.proj (𝕜 := ℂ) l).contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_cp2Chart 0), ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl, hy⟩
        exact ⟨hy, fun l => by simp [cp2Chart_zero_p0]⟩
      · rintro ⟨hy, hl⟩
        refine ⟨?_, hy⟩
        have h0 : cp2ChartTo 0 y = 0 := by ext l; exact hl l
        rw [← cp2Chart_left_inv 0 hy, h0]
        rfl
    · refine ⟨Set.univ \ {p0}, 1, fun _ _ => 1, isOpen_compl_p0, ⟨Set.mem_univ x, hx⟩,
        fun _ => contMDiffOn_const, ?_⟩
      ext y
      simp
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨Set.univ, 1, fun _ => 0, fun _ => {p0}, isOpen_univ, Set.mem_univ p0,
      by ext z; simp, fun _ => ⟨by norm_num, ?_⟩⟩
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨cp2Open 0, Set.univ, cp2Chart 0, (cp2Chart 0).symm,
      isOpen_cp2Open 0, p0_mem_cp2Open_zero, isOpen_univ,
      fun _ _ => Set.mem_univ _, fun u _ => cp2ChartInv_mem 0 u,
      fun q hq => cp2Chart_left_inv 0 hq, fun u _ => cp2Chart_right_inv 0 u,
      contMDiffOn_cp2Chart 0, (contMDiff_cp2ChartInv 0).contMDiffOn, ?_⟩
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_univ, Nat.zero_le, forall_const, true_and]
    constructor
    · rintro ⟨q, ⟨rfl, _⟩, rfl⟩
      intro l; simp [cp2Chart_zero_p0]
    · intro hw
      refine ⟨p0, ⟨rfl, p0_mem_cp2Open_zero⟩, ?_⟩
      ext l; simp [cp2Chart_zero_p0, hw l]

private lemma eq_zero_of_eq_zero_off_p0 {U : Set CP2} (hU : IsOpen U) {f : CP2 → ℂ}
    (hf : ContinuousOn f U) (hoff : ∀ y ∈ U, y ≠ p0 → f y = 0) {x : CP2} (hx : x ∈ U) :
    f x = 0 := by
  by_cases hxp : x = p0
  · subst hxp
    let g : ComplexSpace 2 → ℂ := f ∘ (cp2Chart 0).symm
    let W : Set (ComplexSpace 2) := (cp2Chart 0).symm ⁻¹' U
    have hW : IsOpen W := hU.preimage (continuous_cp2ChartInv 0)
    have h0W : (0 : ComplexSpace 2) ∈ W := hx
    have hg_cont : ContinuousAt g 0 :=
      (hf.comp (continuous_cp2ChartInv 0).continuousOn (fun _ hu => hu)).continuousAt
        (hW.mem_nhds h0W)
    let seq : ℕ → ComplexSpace 2 := fun k =>
      ((1 / ((k : ℝ) + 1) : ℝ)) • EuclideanSpace.single 0 (1 : ℂ)
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ))
          Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using h1.smul_const (EuclideanSpace.single 0 (1 : ℂ) : ComplexSpace 2)
    have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := by
      intro k hk
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hval : (seq k 0).re = ((k : ℝ) + 1)⁻¹ := by
        have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : ComplexSpace 2) 0 = 1 := by simp
        have hsm : seq k 0 = ((1 / ((k : ℝ) + 1) : ℝ)) •
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : ComplexSpace 2) 0 := rfl
        rw [hsm, hs1, Complex.real_smul, mul_one, Complex.ofReal_re, one_div]
      have h0' : (seq k 0).re = 0 := by rw [hk]; rfl
      linarith
    have hfg : Filter.Tendsto (g ∘ seq) Filter.atTop (nhds (g 0)) :=
      hg_cont.tendsto.comp hseq_lim
    have hfg0 : (g ∘ seq) =ᶠ[Filter.atTop] fun _ => (0 : ℂ) := by
      filter_upwards [hseq_lim.eventually (hW.mem_nhds h0W)] with k hk
      apply hoff ((cp2Chart 0).symm (seq k)) hk
      intro heq
      apply hseq_ne k
      have := congrArg (cp2Chart 0) heq
      have h0 : cp2ChartTo 0 p0 = 0 := cp2Chart_right_inv 0 0
      simpa [cp2Chart, cp2Chart_right_inv, h0] using this
    exact tendsto_nhds_unique hfg (tendsto_const_nhds.congr' hfg0.symm)
  · exact hoff x hx hxp

/-! ### Bundles `E = 𝒪^4`, `F₀ = 𝒪(-1) ⊕ 𝒪(-1)`, coherent subsheaf `S`, subbundle, resolution -/

private def trivFrameE : LocalFrame CP2 (fun _ => Fin 4 → ℂ) 4 where
  domain := Set.univ
  frame _ a := Pi.single a 1

private def bundleE : HolomorphicVectorBundle 2 CP2 Set.univ 4 where
  Fiber _ := Fin 4 → ℂ
  instAddCommGroup _ := Pi.addCommGroup
  instModule _ := Pi.module _ _ _
  trivAtlas := {trivFrameE}
  domain_open _ ht := by rw [Set.mem_singleton_iff.mp ht]; exact isOpen_univ
  domain_subset _ _ := Set.subset_univ _
  cover x _ := Set.mem_iUnion₂.mpr ⟨trivFrameE, Set.mem_singleton _, Set.mem_univ x⟩
  is_basis _ ht x _ := by
    rw [Set.mem_singleton_iff.mp ht]
    have heq : (fun c : Fin 4 → ℂ =>
        @Finset.sum (Fin 4) (Fin 4 → ℂ) _ Finset.univ fun a =>
          @SMul.smul ℂ (Fin 4 → ℂ) (Pi.module _ _ _).toSMul (c a) (trivFrameE.frame x a)) = id :=
            by
      funext c; funext b; change (∑ a : Fin 4, c a * trivFrameE.frame x a b) = c b
      simp [trivFrameE, Pi.single_apply]
    rw [heq]; exact Function.bijective_id
  holomorphic_transition _ ht₁ _ ht₂ := by
    rw [Set.mem_singleton_iff.mp ht₁, Set.mem_singleton_iff.mp ht₂]
    refine ⟨fun _ b a => if b = a then 1 else 0, contMDiffOn_const, ?_⟩
    intro x _ a
    funext k
    change trivFrameE.frame x a k = ∑ b : Fin 4, (if b = a then (1 : ℂ) else 0) *
      trivFrameE.frame x b k
    simp [trivFrameE]

private lemma bundleE_linComb_triv (x : CP2) (c : Fin 4 → ℂ) :
    bundleE.linComb x c (trivFrameE.frame x) = c := by
  funext b
  change (∑ a : Fin 4, c a * trivFrameE.frame x a b) = c b
  simp [trivFrameE, Pi.single_apply]

private lemma bundleE_isHolomorphicSection_iff {U : Set CP2} {s : CP2 → Fin 4 → ℂ} :
    bundleE.IsHolomorphicSection U s ↔
      ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (Fin 4 → ℂ)) (⊤ : ℕ∞) s U := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨c, hc, hcs⟩ := h trivFrameE (Set.mem_singleton _)
    have hU : U ∩ trivFrameE.domain = U := Set.inter_univ U
    rw [hU] at hc hcs
    exact hc.congr fun x hx => by rw [hcs x hx, bundleE_linComb_triv]
  · intro hs
    refine ⟨Set.subset_univ U, ?_⟩
    rintro _ rfl
    refine ⟨s, by simpa [trivFrameE] using hs, fun x hx => (bundleE_linComb_triv x (s x)).symm⟩

private def metricE : SmoothHermitianMetric bundleE where
  inner _ u v := ∑ a : Fin 4, u a * starRingEnd ℂ (v a)
  add_left _ _ u v w := by
    change (∑ a : Fin 4, (u a + v a) * starRingEnd ℂ (w a)) = _
    simp_rw [add_mul, Finset.sum_add_distrib]
  smul_left _ _ c v w := by
    change (∑ a : Fin 4, (c * v a) * starRingEnd ℂ (w a)) = _
    simp_rw [mul_assoc, ← Finset.mul_sum]
  conj_symm _ _ v w := by
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  pos_def _ _ v := by
    have hre : (∑ a : Fin 4, v a * starRingEnd ℂ (v a)) =
        ((∑ a : Fin 4, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_sum]
    rw [hre, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, Finset.sum_nonneg fun a _ => sq_nonneg ‖v a‖, fun hv => ?_⟩
    have hex : ∃ a : Fin 4, v a ≠ 0 := by
      by_contra h
      apply hv
      funext a
      by_contra ha
      exact h ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hex
    exact Finset.sum_pos' (fun b _ => sq_nonneg ‖v b‖)
      ⟨a, Finset.mem_univ a, sq_pos_of_pos (norm_pos_iff.mpr ha)⟩
  smooth_gram _ ht := by
    rw [Set.mem_singleton_iff.mp ht]
    have hconst : (fun x : CP2 => fun b a : Fin 4 =>
        ∑ k : Fin 4, trivFrameE.frame x a k * starRingEnd ℂ (trivFrameE.frame x b k)) =
        fun _ b a => if a = b then 1 else 0 := by
      funext x b a
      simp [trivFrameE, Pi.single_apply, eq_comm]
    rw [hconst]
    exact contMDiffOn_const

/-- Tautological line bundle fiber `𝒪_{ℂP²}(-1)_p = ℂ · p.rep ⊆ ℂ³`. -/
private def TautLine (p : CP2) : Type :=
  {v : Fin 3 → ℂ // ∃ c : ℂ, v = c • p.rep}

private instance instAddCommGroupTautLine (p : CP2) : AddCommGroup (TautLine p) where
  add u v := ⟨u.1 + v.1, by
    obtain ⟨c₁, h₁⟩ := u.2; obtain ⟨c₂, h₂⟩ := v.2
    exact ⟨c₁ + c₂, by rw [h₁, h₂, add_smul]⟩⟩
  zero := ⟨0, ⟨0, by simp⟩⟩
  neg u := ⟨-u.1, by obtain ⟨c, h⟩ := u.2; exact ⟨-c, by rw [h, neg_smul]⟩⟩
  sub u v := ⟨u.1 - v.1, by
    obtain ⟨c₁, h₁⟩ := u.2; obtain ⟨c₂, h₂⟩ := v.2
    exact ⟨c₁ - c₂, by rw [h₁, h₂, sub_smul]⟩⟩
  nsmul k u := ⟨k • u.1, by
    obtain ⟨c, h⟩ := u.2; exact ⟨(k : ℂ) * c, by rw [h, mul_smul]; ext i; simp⟩⟩
  zsmul k u := ⟨k • u.1, by
    obtain ⟨c, h⟩ := u.2; exact ⟨(k : ℂ) * c, by rw [h, mul_smul]; ext i; simp⟩⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ k _ := Subtype.ext (succ_nsmul _ k)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' k _ := Subtype.ext (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := Subtype.ext (SubNegMonoid.zsmul_neg' k _)

private instance instModuleTautLine (p : CP2) : Module ℂ (TautLine p) where
  smul a u := ⟨a • u.1, by
    obtain ⟨c, h⟩ := u.2; exact ⟨a * c, by rw [h, mul_smul]⟩⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

private def tautGen (j : Fin 3) (p : CP2) : TautLine p :=
  ⟨(p.rep j)⁻¹ • p.rep, ⟨(p.rep j)⁻¹, rfl⟩⟩

private lemma tautGen_val_of_chartInv (j : Fin 3) (u : ComplexSpace 2) :
    (tautGen j (cp2ChartInv j u)).1 = cp2ChartInvVec j u := by
  let p : CP2 := cp2ChartInv j u
  let w : V3 := ⟨cp2ChartInvVec j u, cp2ChartInvVec_ne_zero j u⟩
  have hrep : v3Proj w = v3Proj ⟨p.rep, p.rep_nonzero⟩ := p.mk_rep.symm
  obtain ⟨c, hc, hcv⟩ := (v3Proj_eq_iff _ _).mp hrep
  have hj : (1 : ℂ) = c * p.rep j := by
    have := congrFun hcv j
    simpa [w, cp2ChartInvVec] using this
  have hcinv : (p.rep j)⁻¹ = c := by
    have hpj : p.rep j ≠ 0 := right_ne_zero_of_mul (hj ▸ (one_ne_zero : (1 : ℂ) ≠ 0))
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← hj])
  change (p.rep j)⁻¹ • p.rep = w.1
  rw [hcinv, hcv]

private lemma tautLine_eq_smul_tautGen {j : Fin 3} {p : CP2} (hp : p ∈ cp2Open j)
    (v : TautLine p) : v = (v.1 j) • tautGen j p := by
  apply Subtype.ext
  obtain ⟨c, hcv⟩ := v.2
  have hvj : v.1 j = c * p.rep j := congrFun hcv j
  change v.1 = v.1 j • ((p.rep j)⁻¹ • p.rep)
  rw [smul_smul, hvj, mul_assoc, mul_inv_cancel₀ hp, mul_one, hcv]

private lemma tautGen_transition {i j : Fin 3} {p : CP2} (hp : p ∈ cp2Open i) :
    tautGen j p = (p.rep i / p.rep j) • tautGen i p := by
  apply Subtype.ext
  change (p.rep j)⁻¹ • p.rep = (p.rep i / p.rep j) • ((p.rep i)⁻¹ • p.rep)
  rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp, one_mul]

private def tautFrame (j : Fin 3) : LocalFrame CP2 (fun p => TautLine p × TautLine p) 2 where
  domain := cp2Open j
  frame p a := if a = 0 then (tautGen j p, 0) else (0, tautGen j p)

private lemma tautFrame_basis {j : Fin 3} {p : CP2} (hp : p ∈ cp2Open j) :
    Function.Bijective fun c : Fin 2 → ℂ =>
      ∑ a : Fin 2, c a • (tautFrame j).frame p a := by
  have hp' : p.rep j ≠ 0 := hp
  have hsum : ∀ c : Fin 2 → ℂ,
      (∑ a : Fin 2, c a • (tautFrame j).frame p a) =
        (c 0 • tautGen j p, c 1 • tautGen j p) := by
    intro c
    rw [Fin.sum_univ_two]
    ext <;> simp [tautFrame]
  constructor
  · intro c₁ c₂ h
    dsimp only at h
    rw [hsum, hsum, Prod.mk.injEq] at h
    funext a
    have hval : ∀ d₁ d₂ : ℂ, d₁ • tautGen j p = d₂ • tautGen j p → d₁ = d₂ := by
      intro d₁ d₂ hd
      have hdj := congrFun (congrArg Subtype.val hd) j
      change d₁ * ((p.rep j)⁻¹ * p.rep j) = d₂ * ((p.rep j)⁻¹ * p.rep j) at hdj
      simpa [inv_mul_cancel₀ hp'] using hdj
    fin_cases a
    · exact hval _ _ h.1
    · exact hval _ _ h.2
  · rintro ⟨v₁, v₂⟩
    refine ⟨![v₁.1 j, v₂.1 j], ?_⟩
    dsimp only
    rw [hsum]
    exact Prod.ext (tautLine_eq_smul_tautGen hp v₁).symm (tautLine_eq_smul_tautGen hp v₂).symm

private lemma tautFrame_holomorphic_transition (i j : Fin 3) :
    ∃ g : CP2 → (Fin 2 → Fin 2 → ℂ),
      ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (Fin 2 → Fin 2 → ℂ)) (⊤ : ℕ∞) g
        ((tautFrame i).domain ∩ (tautFrame j).domain) ∧
      ∀ p ∈ (tautFrame i).domain ∩ (tautFrame j).domain, ∀ a : Fin 2,
        (tautFrame j).frame p a = ∑ b : Fin 2, g p b a • (tautFrame i).frame p b := by
  refine ⟨fun p b a => if b = a then p.rep i / p.rep j else 0, ?_, ?_⟩
  · refine cp2_contMDiffOn_pi.mpr fun b => cp2_contMDiffOn_pi.mpr fun a => ?_
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]
      exact (contMDiffOn_cp2Ratio i j).mono Set.inter_subset_right
    · simp only [hba, ↓reduceIte]
      exact contMDiffOn_const
  · rintro p ⟨hpi, _⟩ a
    rw [Fin.sum_univ_two]
    have htr := tautGen_transition (j := j) hpi
    fin_cases a <;> (apply Prod.ext <;> simp [tautFrame, ← htr])

/-- The rank-`2` holomorphic bundle `F₀ = 𝒪_{ℂP²}(-1) ⊕ 𝒪_{ℂP²}(-1)` over `ℂP²`. -/
private def bundleF0 : HolomorphicVectorBundle 2 CP2 Set.univ 2 where
  Fiber p := TautLine p × TautLine p
  instAddCommGroup _ := Prod.instAddCommGroup
  instModule _ := Prod.instModule
  trivAtlas := Set.range tautFrame
  domain_open _ := by rintro ⟨j, rfl⟩; exact isOpen_cp2Open j
  domain_subset _ _ := Set.subset_univ _
  cover p _ := by
    obtain ⟨j, hj⟩ := exists_mem_cp2Open p
    exact Set.mem_iUnion₂.mpr ⟨tautFrame j, ⟨j, rfl⟩, hj⟩
  is_basis _ := by rintro ⟨j, rfl⟩ p hp; exact tautFrame_basis hp
  holomorphic_transition _ := by
    rintro ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact tautFrame_holomorphic_transition i j

private lemma bundleF0_linComb_tautFrame (j : Fin 3) (p : CP2) (c : Fin 2 → ℂ) :
    bundleF0.linComb p c ((tautFrame j).frame p) =
      (c 0 • tautGen j p, c 1 • tautGen j p) := by
  change (∑ a : Fin 2, c a • (tautFrame j).frame p a) = _
  rw [Fin.sum_univ_two]
  ext <;> simp [tautFrame]

/-- Induced Fubini-Study Hermitian metric on `F₀ = 𝒪(-1) ⊕ 𝒪(-1) ⊆ ℂ³ ⊕ ℂ³`. -/
private def tautPairInner (p : CP2) (u v : TautLine p × TautLine p) : ℂ :=
  (∑ k : Fin 3, u.1.1 k * starRingEnd ℂ (v.1.1 k)) +
    (∑ k : Fin 3, u.2.1 k * starRingEnd ℂ (v.2.1 k))

private lemma tautGen_norm_sum (j : Fin 3) (u : ComplexSpace 2) :
    (∑ k : Fin 3, (tautGen j (cp2ChartInv j u)).1 k *
      starRingEnd ℂ ((tautGen j (cp2ChartInv j u)).1 k)) =
      ((1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [tautGen_val_of_chartInv j u]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow]
  have hsum : (∑ k : Fin 3, ((‖cp2ChartInvVec j u k‖ ^ 2 : ℝ) : ℂ)) =
      ((1 + (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [cp2ChartInvVec, Fin.sum_univ_two]
  rw [hsum]
  push_cast
  ring

private lemma tautPairInner_tautFrame_chartInv (j : Fin 3) (u : ComplexSpace 2) (a b : Fin 2) :
    tautPairInner (cp2ChartInv j u)
      ((tautFrame j).frame (cp2ChartInv j u) a)
      ((tautFrame j).frame (cp2ChartInv j u) b) =
      if a = b then ((1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hz : ∀ k : Fin 3, (0 : TautLine (cp2ChartInv j u)).1 k = 0 := fun _ => rfl
  fin_cases a <;> fin_cases b <;>
    simp [tautPairInner, tautFrame, tautGen_norm_sum, hz]

private lemma contDiff_normSq_complex : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => z.re * z.re + z.im * z.im := by
    funext z
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma contDiff_fsDenom :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ)) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => ‖u 0‖ ^ 2) :=
    contDiff_normSq_complex.comp (contDiff_proj_real 0)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => ‖u 1‖ ^ 2) :=
    contDiff_normSq_complex.comp (contDiff_proj_real 1)
  exact (contDiff_const.add h0).add h1

private def metricF0 : SmoothHermitianMetric bundleF0 where
  inner := tautPairInner
  add_left _ _ u v w := by
    change (∑ k : Fin 3, (u.1.1 k + v.1.1 k) * starRingEnd ℂ (w.1.1 k)) +
      (∑ k : Fin 3, (u.2.1 k + v.2.1 k) * starRingEnd ℂ (w.2.1 k)) = _
    simp only [add_mul, Finset.sum_add_distrib, tautPairInner]
    ring
  smul_left _ _ c v w := by
    change (∑ k : Fin 3, (c * v.1.1 k) * starRingEnd ℂ (w.1.1 k)) +
      (∑ k : Fin 3, (c * v.2.1 k) * starRingEnd ℂ (w.2.1 k)) = _
    simp only [mul_assoc, ← Finset.mul_sum, tautPairInner, mul_add]
  conj_symm _ _ v w := by
    simp only [tautPairInner, map_add, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  pos_def _ _ v := by
    have hre : tautPairInner _ v v =
        (((∑ k : Fin 3, ‖v.1.1 k‖ ^ 2) + (∑ k : Fin 3, ‖v.2.1 k‖ ^ 2) : ℝ) : ℂ) := by
      simp only [tautPairInner, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_sum]
    rw [hre, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _), fun hv => ?_⟩
    by_cases h1 : v.1.1 = 0
    · have h2 : v.2.1 ≠ 0 := fun h2 => hv (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sum_norm_sq_pos h2)
    · exact add_pos_of_pos_of_nonneg (sum_norm_sq_pos h1)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  smooth_gram _ := by
    rintro ⟨j, rfl⟩
    refine contMDiffOn_cp2_real fun i => ?_
    have heq : ∀ u ∈ (cp2Chart i).symm ⁻¹' cp2Open j,
        (fun b a : Fin 2 => tautPairInner ((cp2Chart i).symm u)
          ((tautFrame j).frame ((cp2Chart i).symm u) a)
          ((tautFrame j).frame ((cp2Chart i).symm u) b)) =
        fun b a : Fin 2 =>
          if a = b then ((1 + ‖cp2Trans i j u 0‖ ^ 2 + ‖cp2Trans i j u 1‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
      intro u hu
      funext b a
      have hinv : cp2ChartInv j (cp2Trans i j u) = (cp2Chart i).symm u :=
        cp2Chart_left_inv j hu
      have htv := tautPairInner_tautFrame_chartInv j (cp2Trans i j u) a b
      rwa [hinv] at htv
    refine (contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr fun a => ?_).congr heq
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact (Complex.ofRealCLM.contDiff.comp contDiff_fsDenom).comp_contDiffOn
        (contDiffOn_cp2Trans_real i j)
    · simp only [hab, ↓reduceIte]
      exact contDiffOn_const

/-- Holomorphic bundle morphism `aug : F₀ = 𝒪(-1)^{\oplus 2} → E = 𝒪^4` sending
`(v₁, v₂)` to `(v₁(1), v₁(2), v₂(1), v₂(2))`. -/
private def augFun (p : CP2) (u : TautLine p × TautLine p) : Fin 4 → ℂ :=
  ![u.1.1 1, u.1.1 2, u.2.1 1, u.2.1 2]

private lemma augFun_add (p : CP2) (u v : TautLine p × TautLine p) :
    augFun p (u + v) = augFun p u + augFun p v := by
  funext k; fin_cases k <;> rfl

private lemma augFun_smul (p : CP2) (c : ℂ) (u : TautLine p × TautLine p) :
    augFun p (c • u) = c • augFun p u := by
  funext k; fin_cases k <;> rfl

private lemma augFun_tautFrame_holomorphic (j : Fin 3) (a : Fin 2) :
    ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (Fin 4 → ℂ)) (⊤ : ℕ∞)
      (fun p : CP2 => augFun p ((tautFrame j).frame p a)) (cp2Open j) := by
  refine cp2_contMDiffOn_pi.mpr fun k => ?_
  fin_cases a <;> fin_cases k
  · simpa [augFun, tautFrame, tautGen, div_eq_inv_mul] using contMDiffOn_cp2Ratio 1 j
  · simpa [augFun, tautFrame, tautGen, div_eq_inv_mul] using contMDiffOn_cp2Ratio 2 j
  · exact (contMDiffOn_const (c := (0 : ℂ))).congr fun p _ => by
      have hz : (0 : TautLine p).1 = 0 := rfl; simp [augFun, tautFrame, hz]
  · exact (contMDiffOn_const (c := (0 : ℂ))).congr fun p _ => by
      have hz : (0 : TautLine p).1 = 0 := rfl; simp [augFun, tautFrame, hz]
  · exact (contMDiffOn_const (c := (0 : ℂ))).congr fun p _ => by
      have hz : (0 : TautLine p).1 = 0 := rfl; simp [augFun, tautFrame, hz]
  · exact (contMDiffOn_const (c := (0 : ℂ))).congr fun p _ => by
      have hz : (0 : TautLine p).1 = 0 := rfl; simp [augFun, tautFrame, hz]
  · simpa [augFun, tautFrame, tautGen, div_eq_inv_mul] using contMDiffOn_cp2Ratio 1 j
  · simpa [augFun, tautFrame, tautGen, div_eq_inv_mul] using contMDiffOn_cp2Ratio 2 j

private lemma augFun_injective_of_ne_p0 {p : CP2} (hp : p ≠ p0) :
    Function.Injective (augFun p) := by
  have hmem : p ∈ cp2Open 1 ∪ cp2Open 2 := by
    rw [← compl_p0_eq]; exact ⟨Set.mem_univ p, hp⟩
  have hline : ∀ v w : TautLine p, v.1 1 = w.1 1 → v.1 2 = w.1 2 → v = w := by
    intro v w h1 h2
    rcases hmem with hp1 | hp2
    · rw [tautLine_eq_smul_tautGen hp1 v, tautLine_eq_smul_tautGen hp1 w, h1]
    · rw [tautLine_eq_smul_tautGen hp2 v, tautLine_eq_smul_tautGen hp2 w, h2]
  intro u v huv
  exact Prod.ext
    (hline u.1 v.1 (congrFun huv 0) (congrFun huv 1))
    (hline u.2 v.2 (congrFun huv 2) (congrFun huv 3))

private def augHom : HolomorphicBundleHom bundleF0 bundleE where
  toFun := augFun
  map_add := augFun_add
  map_smul := augFun_smul
  map_holomorphic U _ s hs := by
    rw [bundleE_isHolomorphicSection_iff]
    intro p hp
    obtain ⟨j, hj⟩ := exists_mem_cp2Open p
    obtain ⟨c, hc, hcs⟩ := hs.2 (tautFrame j) ⟨j, rfl⟩
    have hfn : ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (Fin 4 → ℂ)) (⊤ : ℕ∞)
        (fun q : CP2 => ∑ a : Fin 2, c q a • augFun q ((tautFrame j).frame q a))
        (U ∩ cp2Open j) := by
      refine cp2_contMDiffOn_pi.mpr fun k => ?_
      have h0 := (((cp2_contMDiffOn_pi.mp hc 0).mul
        ((cp2_contMDiffOn_pi.mp (augFun_tautFrame_holomorphic j 0) k).mono
          Set.inter_subset_right))).add
        (((cp2_contMDiffOn_pi.mp hc 1).mul
        ((cp2_contMDiffOn_pi.mp (augFun_tautFrame_holomorphic j 1) k).mono
          Set.inter_subset_right)))
      exact h0.congr fun q _ => by simp [Fin.sum_univ_two]
    have hcongr : ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ (Fin 4 → ℂ)) (⊤ : ℕ∞)
        (fun q => augFun q (s q)) (U ∩ cp2Open j) :=
      hfn.congr fun q hq => by
        rw [hcs q hq, bundleF0_linComb_tautFrame, Fin.sum_univ_two]
        have : (c q 0 • tautGen j q, c q 1 • tautGen j q) =
            c q 0 • (tautFrame j).frame q 0 + c q 1 • (tautFrame j).frame q 1 := by
          ext <;> simp [tautFrame]
        rw [this, augFun_add, augFun_smul, augFun_smul]
    exact (hcongr p ⟨hp, hj⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds ((isOpen_cp2Open j).mem_nhds hj)))

private lemma bundleF0_zero_holomorphic (U : Set CP2) :
    bundleF0.IsHolomorphicSection U (fun p => (0 : TautLine p × TautLine p)) := by
  refine ⟨Set.subset_univ U, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨fun _ => 0, contMDiffOn_const, fun p _ => by
    rw [bundleF0_linComb_tautFrame]; apply Prod.ext <;> simp⟩

private lemma bundleF0_add_holomorphic {U : Set CP2}
    {t₁ t₂ : ∀ p : CP2, TautLine p × TautLine p}
    (h₁ : bundleF0.IsHolomorphicSection U t₁) (h₂ : bundleF0.IsHolomorphicSection U t₂) :
    bundleF0.IsHolomorphicSection U (fun p => t₁ p + t₂ p) := by
  refine ⟨Set.subset_univ U, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨c₁, hc₁, hs₁⟩ := h₁.2 (tautFrame j) ⟨j, rfl⟩
  obtain ⟨c₂, hc₂, hs₂⟩ := h₂.2 (tautFrame j) ⟨j, rfl⟩
  refine ⟨fun p => c₁ p + c₂ p,
    cp2_contMDiffOn_pi.mpr fun a =>
      (cp2_contMDiffOn_pi.mp hc₁ a).add (cp2_contMDiffOn_pi.mp hc₂ a),
    fun p hp => ?_⟩
  dsimp only
  rw [hs₁ p hp, hs₂ p hp, bundleF0_linComb_tautFrame, bundleF0_linComb_tautFrame,
    bundleF0_linComb_tautFrame]
  apply Prod.ext <;> simp [add_smul]

private lemma bundleF0_smul_holomorphic {U : Set CP2} {f : CP2 → ℂ}
    (hf : ContMDiffOn (modelComplex 2) (modelWithCornersSelf ℂ ℂ) (⊤ : ℕ∞) f U)
    {t : ∀ p : CP2, TautLine p × TautLine p}
    (ht : bundleF0.IsHolomorphicSection U t) :
    bundleF0.IsHolomorphicSection U (fun p => f p • t p) := by
  refine ⟨Set.subset_univ U, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc, hs⟩ := ht.2 (tautFrame j) ⟨j, rfl⟩
  refine ⟨fun p a => f p * c p a,
    cp2_contMDiffOn_pi.mpr fun a =>
      (hf.mono Set.inter_subset_left).mul (cp2_contMDiffOn_pi.mp hc a),
    fun p hp => ?_⟩
  dsimp only
  rw [hs p hp, bundleF0_linComb_tautFrame, bundleF0_linComb_tautFrame]
  apply Prod.ext <;> simp [mul_smul]

private lemma bundleF0_res_holomorphic {U V : Set CP2} (hVU : V ⊆ U)
    {t : ∀ p : CP2, TautLine p × TautLine p}
    (ht : bundleF0.IsHolomorphicSection U t) :
    bundleF0.IsHolomorphicSection V t := by
  refine ⟨Set.subset_univ V, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc, hs⟩ := ht.2 (tautFrame j) ⟨j, rfl⟩
  exact ⟨c, hc.mono (Set.inter_subset_inter_left _ hVU),
    fun p hp => hs p ⟨hVU hp.1, hp.2⟩⟩

private lemma bundleF0_tautFrame_holomorphic (j : Fin 3) (a : Fin 2) :
    bundleF0.IsHolomorphicSection (cp2Open j) (fun p => (tautFrame j).frame p a) := by
  refine ⟨Set.subset_univ _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, hg, htr⟩ := tautFrame_holomorphic_transition i j
  refine ⟨fun p b => g p b a,
    cp2_contMDiffOn_pi.mpr fun b =>
      ((cp2_contMDiffOn_pi.mp (cp2_contMDiffOn_pi.mp hg b) a).mono
        (fun p hp => (⟨hp.2, hp.1⟩ : p ∈ (tautFrame i).domain ∩ (tautFrame j).domain))),
    fun p hp => htr p ⟨hp.2, hp.1⟩ a⟩

private lemma bundleF0_coord_eq {j : Fin 3} {p : CP2} (hp : p ∈ cp2Open j)
    {t : TautLine p × TautLine p} {c : Fin 2 → ℂ}
    (ht : t = bundleF0.linComb p c ((tautFrame j).frame p)) :
    c = ![t.1.1 j, t.2.1 j] := by
  apply (tautFrame_basis hp).1
  change bundleF0.linComb p c ((tautFrame j).frame p) =
    bundleF0.linComb p ![t.1.1 j, t.2.1 j] ((tautFrame j).frame p)
  rw [← ht, bundleF0_linComb_tautFrame]
  exact Prod.ext (tautLine_eq_smul_tautGen hp t.1) (tautLine_eq_smul_tautGen hp t.2)

/-- Image subsheaf `S = im(aug : 𝒪(F₀) → 𝒪(E)) ⊆ 𝒪_{ℂP²}(E)`. -/
private def sheafS : AnalyticSubsheaf bundleE where
  sections U := {s | bundleE.IsHolomorphicSection U s ∧
    ∀ x ∈ U, ∃ (V : Set CP2) (t : ∀ y : CP2, bundleF0.Fiber y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ bundleF0.IsHolomorphicSection V t ∧
      ∀ y ∈ V, augFun y (t y) = s y}
  is_holomorphic _ _ hs := hs.1
  zero_mem {U} hU :=
    ⟨bundleE_isHolomorphicSection_iff.mpr contMDiffOn_const, fun x hx =>
      ⟨U, fun p => (0 : TautLine p × TautLine p), hU, hx, Set.Subset.rfl,
        bundleF0_zero_holomorphic U, fun _ _ => by funext k; fin_cases k <;> rfl⟩⟩
  add_mem {U} _ {s₁ s₂} hs₁ hs₂ := by
    refine ⟨bundleE_isHolomorphicSection_iff.mpr (cp2_contMDiffOn_pi.mpr fun k =>
      (cp2_contMDiffOn_pi.mp (bundleE_isHolomorphicSection_iff.mp hs₁.1) k).add
        (cp2_contMDiffOn_pi.mp (bundleE_isHolomorphicSection_iff.mp hs₂.1) k)), fun x hx => ?_⟩
    obtain ⟨V₁, t₁, hV₁, hx₁, hsub₁, ht₁, he₁⟩ := hs₁.2 x hx
    obtain ⟨V₂, t₂, hV₂, hx₂, hsub₂, ht₂, he₂⟩ := hs₂.2 x hx
    refine ⟨V₁ ∩ V₂, (fun y : CP2 => ((t₁ y).1 + (t₂ y).1, (t₁ y).2 + (t₂ y).2)), hV₁.inter hV₂,
      ⟨hx₁, hx₂⟩,
      Set.inter_subset_left.trans hsub₁,
      bundleF0_add_holomorphic (bundleF0_res_holomorphic Set.inter_subset_left ht₁)
        (bundleF0_res_holomorphic Set.inter_subset_right ht₂), fun y hy => ?_⟩
    exact (augFun_add y (t₁ y) (t₂ y)).trans (congrArg₂ (· + ·) (he₁ y hy.1) (he₂ y hy.2))
  smul_mem {U} _ f hf {s} hs := by
    have hsmul : bundleE.IsHolomorphicSection U (fun x : CP2 => fun k : Fin 4 => f x * s x k) :=
      bundleE_isHolomorphicSection_iff.mpr (cp2_contMDiffOn_pi.mpr fun k =>
        hf.mul (cp2_contMDiffOn_pi.mp (bundleE_isHolomorphicSection_iff.mp hs.1) k))
    refine ⟨hsmul, fun x hx => ?_⟩
    obtain ⟨V, t, hV, hxV, hVU, ht, het⟩ := hs.2 x hx
    refine ⟨V, (fun y : CP2 => (f y • (t y).1, f y • (t y).2)), hV, hxV, hVU,
      bundleF0_smul_holomorphic (hf.mono hVU) ht, fun y hy => ?_⟩
    exact (augFun_smul y (f y) (t y)).trans (congrArg (f y • ·) (het y hy))
  congr_mem {U} _ {s₁ s₂} hs₁ hs₂ heq := by
    refine ⟨hs₂, fun x hx => ?_⟩
    obtain ⟨V, t, hV, hxV, hVU, ht, het⟩ := hs₁.2 x hx
    exact ⟨V, t, hV, hxV, hVU, ht, fun y hy => (het y hy).trans (heq y (hVU hy))⟩
  res_mem {U V} _ hV hVU {s} hs := by
    refine ⟨bundleE_isHolomorphicSection_iff.mpr
      ((bundleE_isHolomorphicSection_iff.mp hs.1).mono hVU), fun x hx => ?_⟩
    obtain ⟨W, t, hW, hxW, hWU, ht, het⟩ := hs.2 x (hVU hx)
    exact ⟨W ∩ V, t, hW.inter hV, ⟨hxW, hx⟩, Set.inter_subset_right,
      bundleF0_res_holomorphic Set.inter_subset_left ht, fun y hy => het y hy.1⟩
  locality {U} _ {s} hs hloc := by
    refine ⟨hs, fun x hx => ?_⟩
    obtain ⟨V, _, hxV, hVU, hsV⟩ := hloc x hx
    obtain ⟨W, t, hW, hxW, hWV, ht, het⟩ := hsV.2 x hxV
    exact ⟨W, t, hW, hxW, hWV.trans hVU, ht, het⟩

private lemma sheafS_isCoherent : sheafS.IsCoherent := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_cp2Open x
  refine ⟨cp2Open j, 2, fun a y => augFun y ((tautFrame j).frame y a),
    isOpen_cp2Open j, hj, ?_, ?_⟩
  · intro a
    refine ⟨augHom.map_holomorphic (cp2Open j) (isOpen_cp2Open j) _
      (bundleF0_tautFrame_holomorphic j a), fun y hy =>
        ⟨cp2Open j, fun z => (tautFrame j).frame z a, isOpen_cp2Open j, hy,
          Set.Subset.rfl, bundleF0_tautFrame_holomorphic j a, fun _ _ => rfl⟩⟩
  · intro y hy V _ hyV s hs
    obtain ⟨W, t, hW, hyW, hWV, ht, het⟩ := hs.2 y hyV
    obtain ⟨c, hc, hct⟩ := ht.2 (tautFrame j) ⟨j, rfl⟩
    refine ⟨W ∩ cp2Open j, fun a z => c z a, hW.inter (isOpen_cp2Open j), ⟨hyW, hy⟩,
      fun z hz => ⟨hz.2, hWV hz.1⟩, fun a => cp2_contMDiffOn_pi.mp hc a, ?_⟩
    intro z hz
    rw [← het z hz.1, hct z hz, bundleF0_linComb_tautFrame]
    have hlin : (c z 0 • tautGen j z, c z 1 • tautGen j z) =
        c z 0 • (tautFrame j).frame z 0 + c z 1 • (tautFrame j).frame z 1 := by
      ext <;> simp [tautFrame]
    rw [hlin, augFun_add, augFun_smul, augFun_smul]
    change _ = ∑ a : Fin 2, c z a • augFun z ((tautFrame j).frame z a)
    rw [Fin.sum_univ_two]

/-- Restriction of `F₀` to the regular locus `ℂP² \ {p₀} = U₁ ∪ U₂`. -/
private def bundleF0Reg : HolomorphicVectorBundle 2 CP2 (Set.univ \ {p0}) 2 where
  Fiber p := TautLine p × TautLine p
  instAddCommGroup _ := Prod.instAddCommGroup
  instModule _ := Prod.instModule
  trivAtlas := {tautFrame 1, tautFrame 2}
  domain_open _ ht := by
    rcases ht with rfl | rfl <;> exact isOpen_cp2Open _
  domain_subset _ ht := by
    rw [compl_p0_eq]
    rcases ht with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  cover p hp := by
    rw [compl_p0_eq] at hp
    rcases hp with h1 | h2
    · exact Set.mem_iUnion₂.mpr ⟨tautFrame 1, Or.inl rfl, h1⟩
    · exact Set.mem_iUnion₂.mpr ⟨tautFrame 2, Or.inr rfl, h2⟩
  is_basis _ ht p hp := by
    rcases ht with rfl | rfl <;> exact tautFrame_basis hp
  holomorphic_transition _ ht₁ _ ht₂ := by
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
      exact tautFrame_holomorphic_transition _ _

private lemma subbundle_complement_one {y : CP2} (hy : y ∈ cp2Open 1) :
    Function.Bijective fun c : Fin 2 ⊕ Fin (4 - 2) → ℂ =>
      bundleE.linComb y c
        (Sum.elim (fun a => augFun y ((tautFrame 1).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![0, 1, 0, 0] else ![0, 0, 0, 1])) := by
  have hy' : y.rep 1 ≠ 0 := hy
  let r : ℂ := (y.rep 1)⁻¹ * y.rep 2
  have h11 : (tautGen 1 y).1 1 = 1 := inv_mul_cancel₀ hy'
  have h12 : (tautGen 1 y).1 2 = r := rfl
  have heval : ∀ c : Fin 2 ⊕ Fin (4 - 2) → ℂ,
      bundleE.linComb y c
        (Sum.elim (fun a => augFun y ((tautFrame 1).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![0, 1, 0, 0] else ![0, 0, 0, 1])) =
      ![c (Sum.inl 0),
        c (Sum.inl 0) * r + c (Sum.inr ⟨0, by omega⟩),
        c (Sum.inl 1),
        c (Sum.inl 1) * r + c (Sum.inr ⟨1, by omega⟩)] := by
    intro c
    have hsum : ∀ k : Fin 4,
        (bundleE.linComb y c
          (Sum.elim (fun a => augFun y ((tautFrame 1).frame y a))
            (fun b : Fin (4 - 2) => if b.1 = 0 then ![0, 1, 0, 0] else ![0, 0, 0, 1]))) k =
        (∑ a : Fin 2, c (Sum.inl a) * augFun y ((tautFrame 1).frame y a) k) +
          (c (Sum.inr ⟨0, by omega⟩) * (![0, 1, 0, 0] : Fin 4 → ℂ) k +
           c (Sum.inr ⟨1, by omega⟩) * (![0, 0, 0, 1] : Fin 4 → ℂ) k) := by
      intro k
      let fn : Fin 2 ⊕ Fin (4 - 2) → Fin 4 → ℂ :=
        Sum.elim (fun a => augFun y ((tautFrame 1).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![0, 1, 0, 0] else ![0, 0, 0, 1])
      change (∑ s : Fin 2 ⊕ Fin (4 - 2), c s * fn s k) = _
      rw [Fintype.sum_sum_type]
      congr 1
      change (∑ b : Fin 2, c (Sum.inr b) *
        (if b.1 = 0 then (![0, 1, 0, 0] : Fin 4 → ℂ) else ![0, 0, 0, 1]) k) = _
      rw [Fin.sum_univ_two]
      simp
    funext k
    have hz : ∀ i : Fin 3, (0 : TautLine y).1 i = 0 := fun _ => rfl
    rw [hsum k, Fin.sum_univ_two]
    fin_cases k <;> simp [augFun, tautFrame, h11, h12, hz]
  constructor
  · intro c₁ c₂ hc
    dsimp only at hc
    rw [heval, heval] at hc
    have hk0 := congrFun hc 0
    have hk1 := congrFun hc 1
    have hk2 := congrFun hc 2
    have hk3 := congrFun hc 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 hk2 hk3
    funext s
    rcases s with a | b
    · fin_cases a
      · exact hk0
      · exact hk2
    · match b with
      | ⟨0, _⟩ => linear_combination hk1 - r * hk0
      | ⟨1, _⟩ => linear_combination hk3 - r * hk2
  · intro w
    let c : Fin 2 ⊕ Fin (4 - 2) → ℂ := Sum.elim ![w 0, w 2]
      (fun b => if b.1 = 0 then w 1 - w 0 * r else w 3 - w 2 * r)
    refine ⟨c, ?_⟩
    dsimp only
    rw [heval]
    funext k
    fin_cases k <;> simp [c]

private lemma subbundle_complement_two {y : CP2} (hy : y ∈ cp2Open 2) :
    Function.Bijective fun c : Fin 2 ⊕ Fin (4 - 2) → ℂ =>
      bundleE.linComb y c
        (Sum.elim (fun a => augFun y ((tautFrame 2).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![1, 0, 0, 0] else ![0, 0, 1, 0])) := by
  have hy' : y.rep 2 ≠ 0 := hy
  let r : ℂ := (y.rep 2)⁻¹ * y.rep 1
  have h21 : (tautGen 2 y).1 1 = r := rfl
  have h22 : (tautGen 2 y).1 2 = 1 := inv_mul_cancel₀ hy'
  have heval : ∀ c : Fin 2 ⊕ Fin (4 - 2) → ℂ,
      bundleE.linComb y c
        (Sum.elim (fun a => augFun y ((tautFrame 2).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![1, 0, 0, 0] else ![0, 0, 1, 0])) =
      ![c (Sum.inl 0) * r + c (Sum.inr ⟨0, by omega⟩),
        c (Sum.inl 0),
        c (Sum.inl 1) * r + c (Sum.inr ⟨1, by omega⟩),
        c (Sum.inl 1)] := by
    intro c
    have hsum : ∀ k : Fin 4,
        (bundleE.linComb y c
          (Sum.elim (fun a => augFun y ((tautFrame 2).frame y a))
            (fun b : Fin (4 - 2) => if b.1 = 0 then ![1, 0, 0, 0] else ![0, 0, 1, 0]))) k =
        (∑ a : Fin 2, c (Sum.inl a) * augFun y ((tautFrame 2).frame y a) k) +
          (c (Sum.inr ⟨0, by omega⟩) * (![1, 0, 0, 0] : Fin 4 → ℂ) k +
           c (Sum.inr ⟨1, by omega⟩) * (![0, 0, 1, 0] : Fin 4 → ℂ) k) := by
      intro k
      let fn : Fin 2 ⊕ Fin (4 - 2) → Fin 4 → ℂ :=
        Sum.elim (fun a => augFun y ((tautFrame 2).frame y a))
          (fun b : Fin (4 - 2) => if b.1 = 0 then ![1, 0, 0, 0] else ![0, 0, 1, 0])
      change (∑ s : Fin 2 ⊕ Fin (4 - 2), c s * fn s k) = _
      rw [Fintype.sum_sum_type]
      congr 1
      change (∑ b : Fin 2, c (Sum.inr b) *
        (if b.1 = 0 then (![1, 0, 0, 0] : Fin 4 → ℂ) else ![0, 0, 1, 0]) k) = _
      rw [Fin.sum_univ_two]
      simp
    funext k
    have hz : ∀ i : Fin 3, (0 : TautLine y).1 i = 0 := fun _ => rfl
    rw [hsum k, Fin.sum_univ_two]
    fin_cases k <;> simp [augFun, tautFrame, h21, h22, hz]
  constructor
  · intro c₁ c₂ hc
    dsimp only at hc
    rw [heval, heval] at hc
    have hk0 := congrFun hc 0
    have hk1 := congrFun hc 1
    have hk2 := congrFun hc 2
    have hk3 := congrFun hc 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 hk2 hk3
    funext s
    rcases s with a | b
    · fin_cases a
      · exact hk1
      · exact hk3
    · match b with
      | ⟨0, _⟩ => linear_combination hk0 - r * hk1
      | ⟨1, _⟩ => linear_combination hk2 - r * hk3
  · intro w
    let c : Fin 2 ⊕ Fin (4 - 2) → ℂ := Sum.elim ![w 1, w 3]
      (fun b => if b.1 = 0 then w 0 - w 1 * r else w 2 - w 3 * r)
    refine ⟨c, ?_⟩
    dsimp only
    rw [heval]
    funext k
    fin_cases k <;> simp [c]

private def subbundleSreg : HolomorphicSubbundleOn bundleE (Set.univ \ {p0}) 2 where
  rank_le := by norm_num
  sub := bundleF0Reg
  incl := augFun
  incl_add x _ := augFun_add x
  incl_smul x _ := augFun_smul x
  incl_injective _ hx := augFun_injective_of_ne_p0 hx.2
  incl_holomorphic _ ht a := by
    rcases ht with rfl | rfl <;>
      exact bundleE_isHolomorphicSection_iff.mpr (augFun_tautFrame_holomorphic _ a)
  local_complement x hx := by
    rw [compl_p0_eq] at hx
    rcases hx with hx1 | hx2
    · refine ⟨cp2Open 1, tautFrame 1,
        (fun _ (b : Fin (4 - 2)) => (if b.1 = 0 then ![0, 1, 0, 0] else ![0, 0, 0,
          1] : Fin 4 → ℂ)),
        isOpen_cp2Open 1, hx1, Or.inl rfl, Set.Subset.rfl,
        fun b => bundleE_isHolomorphicSection_iff.mpr (by dsimp only; exact contMDiffOn_const),
        fun _ hy => subbundle_complement_one hy⟩
    · refine ⟨cp2Open 2, tautFrame 2,
        (fun _ (b : Fin (4 - 2)) => (if b.1 = 0 then ![1, 0, 0, 0] else ![0, 0, 1,
          0] : Fin 4 → ℂ)),
        isOpen_cp2Open 2, hx2, Or.inr rfl, Set.Subset.rfl,
        fun b => bundleE_isHolomorphicSection_iff.mpr (by dsimp only; exact contMDiffOn_const),
        fun _ hy => subbundle_complement_two hy⟩

private lemma sheafS_restricts :
    sheafS.RestrictsToSubbundle (Set.univ \ {p0}) subbundleSreg := by
  intro U hU hUW s hs
  have hs_mdiff := bundleE_isHolomorphicSection_iff.mp hs
  constructor
  · intro hsS
    open Classical in
    let σ : ∀ x : CP2, TautLine x × TautLine x := fun x =>
      if x ∈ cp2Open 1 then
        (s x 0 • tautGen 1 x, s x 2 • tautGen 1 x)
      else
        (s x 1 • tautGen 2 x, s x 3 • tautGen 2 x)
    have hσ_eq : ∀ x ∈ U, augFun x (σ x) = s x := by
      intro x hx
      obtain ⟨V, t, _, hxV, _, _, het⟩ := hsS.2 x hx
      have hsx := (het x hxV).symm
      by_cases hx1 : x ∈ cp2Open 1
      · dsimp only [σ]; rw [if_pos hx1, hsx]
        exact congrArg (augFun x) (Prod.ext (tautLine_eq_smul_tautGen hx1 (t x).1).symm
          (tautLine_eq_smul_tautGen hx1 (t x).2).symm)
      · have hx2 : x ∈ cp2Open 2 := by
          have := hUW hx; rw [compl_p0_eq] at this
          exact this.resolve_left hx1
        dsimp only [σ]; rw [if_neg hx1, hsx]
        exact congrArg (augFun x) (Prod.ext (tautLine_eq_smul_tautGen hx2 (t x).1).symm
          (tautLine_eq_smul_tautGen hx2 (t x).2).symm)
    refine ⟨σ, ⟨hUW, ?_⟩, hσ_eq⟩
    intro tf htf
    rcases htf with rfl | rfl
    · refine ⟨(fun x : CP2 => ![s x 0, s x 2]), cp2_contMDiffOn_pi.mpr ?_, fun x hx => ?_⟩
      · intro a; fin_cases a <;>
          exact (cp2_contMDiffOn_pi.mp hs_mdiff _).mono Set.inter_subset_left
      · have h1 : σ x = (s x 0 • tautGen 1 x, s x 2 • tautGen 1 x) := if_pos hx.2
        rw [h1]
        exact (bundleF0_linComb_tautFrame 1 x ![s x 0, s x 2]).symm
    · refine ⟨(fun x : CP2 => ![s x 1, s x 3]), cp2_contMDiffOn_pi.mpr ?_, fun x hx => ?_⟩
      · intro a; fin_cases a <;>
          exact (cp2_contMDiffOn_pi.mp hs_mdiff _).mono Set.inter_subset_left
      · apply augFun_injective_of_ne_p0 (hUW hx.1).2
        rw [hσ_eq x hx.1]
        change s x = augFun x (bundleF0.linComb x ![s x 1, s x 3] ((tautFrame 2).frame x))
        rw [bundleF0_linComb_tautFrame]
        have heq2 : (s x 1 • tautGen 2 x, s x 3 • tautGen 2 x) = σ x := by
          have h1 : (σ x).1.1 2 = s x 1 := congrFun (hσ_eq x hx.1) 1
          have h3 : (σ x).2.1 2 = s x 3 := congrFun (hσ_eq x hx.1) 3
          exact Prod.ext
            ((congrArg (· •
              tautGen 2 x) h1.symm).trans (tautLine_eq_smul_tautGen hx.2 (σ x).1).symm)
            ((congrArg (· •
              tautGen 2 x) h3.symm).trans (tautLine_eq_smul_tautGen hx.2 (σ x).2).symm)
        exact (hσ_eq x hx.1).symm.trans (congrArg (augFun x) heq2.symm)
  · rintro ⟨σ, hσ, hσs⟩
    refine ⟨hs, fun x hx => ?_⟩
    have hxw := hUW hx
    rw [compl_p0_eq] at hxw
    rcases hxw with hx1 | hx2
    · obtain ⟨c, hc, hcσ⟩ := hσ.2 (tautFrame 1) (Or.inl rfl)
      have hsec : bundleF0.IsHolomorphicSection (U ∩ cp2Open 1)
          (fun y => (c y 0 • (tautFrame 1).frame y 0 : TautLine y × TautLine y) +
            c y 1 • (tautFrame 1).frame y 1) :=
        bundleF0_add_holomorphic
          (bundleF0_smul_holomorphic (cp2_contMDiffOn_pi.mp hc 0)
            (bundleF0_res_holomorphic Set.inter_subset_right (bundleF0_tautFrame_holomorphic 1 0)))
          (bundleF0_smul_holomorphic (cp2_contMDiffOn_pi.mp hc 1)
            (bundleF0_res_holomorphic Set.inter_subset_right (bundleF0_tautFrame_holomorphic 1 1)))
      refine ⟨U ∩ cp2Open 1, _, hU.inter (isOpen_cp2Open 1), ⟨hx, hx1⟩,
        Set.inter_subset_left, hsec, fun y hy => ?_⟩
      have heqy : (c y 0 • (tautFrame 1).frame y 0 : TautLine y × TautLine y) +
        c y 1 • (tautFrame 1).frame y 1 = σ y := by
        rw [hcσ y hy]
        change _ = bundleF0.linComb y (c y) ((tautFrame 1).frame y)
        rw [bundleF0_linComb_tautFrame]
        apply Prod.ext <;> simp [tautFrame]
      rw [heqy]; exact hσs y hy.1
    · obtain ⟨c, hc, hcσ⟩ := hσ.2 (tautFrame 2) (Or.inr rfl)
      have hsec : bundleF0.IsHolomorphicSection (U ∩ cp2Open 2)
          (fun y => (c y 0 • (tautFrame 2).frame y 0 : TautLine y × TautLine y) +
            c y 1 • (tautFrame 2).frame y 1) :=
        bundleF0_add_holomorphic
          (bundleF0_smul_holomorphic (cp2_contMDiffOn_pi.mp hc 0)
            (bundleF0_res_holomorphic Set.inter_subset_right (bundleF0_tautFrame_holomorphic 2 0)))
          (bundleF0_smul_holomorphic (cp2_contMDiffOn_pi.mp hc 1)
            (bundleF0_res_holomorphic Set.inter_subset_right (bundleF0_tautFrame_holomorphic 2 1)))
      refine ⟨U ∩ cp2Open 2, _, hU.inter (isOpen_cp2Open 2), ⟨hx, hx2⟩,
        Set.inter_subset_left, hsec, fun y hy => ?_⟩
      have heqy : (c y 0 • (tautFrame 2).frame y 0 : TautLine y × TautLine y) +
        c y 1 • (tautFrame 2).frame y 1 = σ y := by
        rw [hcσ y hy]
        change _ = bundleF0.linComb y (c y) ((tautFrame 2).frame y)
        rw [bundleF0_linComb_tautFrame]
        apply Prod.ext <;> simp [tautFrame]
      rw [heqy]; exact hσs y hy.1

/-- Length-`0` finite locally free resolution `0 → F₀ → S → 0` of `S` over `ℂP²`. -/
private def resS : FiniteLocallyFreeResolution sheafS where
  len := 0
  rk _ := 2
  bundle _ := bundleF0
  diff j := Fin.elim0 j
  aug := augHom
  aug_mem U hU s hs :=
    ⟨augHom.map_holomorphic U hU s hs,
      fun x hx => ⟨U, s, hU, hx, Set.Subset.rfl, hs, fun _ _ => rfl⟩⟩
  aug_surj x U _ hx s hs := hs.2 x hx
  aug_comp_diff h0 := absurd h0 (Nat.not_lt_zero 0)
  diff_comp_diff j := Fin.elim0 j
  exact_zero x U hU hx t ht haug := by
    refine ⟨fun h0 => absurd h0 (Nat.not_lt_zero 0), fun _ => ?_⟩
    refine ⟨U, hU, hx, Set.Subset.rfl, fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := exists_mem_cp2Open y
    obtain ⟨c, hc, hct⟩ := ht.2 (tautFrame j) ⟨j, rfl⟩
    have hc0 : ∀ a : Fin 2, c y a = 0 := by
      intro a
      refine eq_zero_of_eq_zero_off_p0 (hU.inter (isOpen_cp2Open j))
        (cp2_contMDiffOn_pi.mp hc a).continuousOn ?_ ⟨hy, hj⟩
      intro z hz hzne
      have htz : (t z : TautLine z × TautLine z) = (0, 0) :=
        augFun_injective_of_ne_p0 hzne ((haug z hz.1).trans (by
          funext k; fin_cases k <;> rfl))
      have hcz := bundleF0_coord_eq hz.2 (hct z hz)
      have hz0 : ∀ i : Fin 3, (0 : TautLine z).1 i = 0 := fun _ => rfl
      rw [htz] at hcz
      fin_cases a
      · exact (congrFun hcz 0).trans (hz0 j)
      · exact (congrFun hcz 1).trans (hz0 j)
    have h0a : (0 : ℂ) • tautGen j y = (0 : TautLine y) := zero_smul ℂ _
    have hpair : (c y 0 • tautGen j y, c y 1 • tautGen j y) =
        ((0 : TautLine y), (0 : TautLine y)) := by rw [hc0 0, hc0 1, h0a]
    exact (hct y ⟨hy, hj⟩).trans ((bundleF0_linComb_tautFrame j y (c y)).trans hpair)
  exact_succ j := Fin.elim0 j

private lemma contDiffOn_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ComplexSpace 2 → ℂ} {S : Set (ComplexSpace 2)}
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∏ i ∈ s, f i u) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℂ)))
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma perm_fin_one_univ : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
  ext σ; simp [Subsingleton.elim σ 1]

private lemma perm_fin_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : σ 0 = 0
  · left; ext r; fin_cases r
    · simp [h0]
    · have hne : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by norm_num)
      have hlt := (σ 1).2; have hv := Fin.val_ne_of_ne hne; change (σ 1).1 = 1; omega
  · right; ext r; fin_cases r
    · have hlt := (σ 0).2; have hv := Fin.val_ne_of_ne h0; change (σ 0).1 = 1; omega
    · have h01 : σ 0 = 1 := Fin.ext (by have := (σ 0).2; have := Fin.val_ne_of_ne h0; omega)
      have hne : σ 1 ≠ 1 := fun h => absurd (σ.injective (h.trans h01.symm)) (by norm_num)
      have hlt := (σ 1).2; have hv := Fin.val_ne_of_ne hne; change (σ 1).1 = 0; omega

private lemma contAlt_map_perm {m : ℕ} (A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (v : Fin m → ComplexSpace 2) (σ : Equiv.Perm (Fin m)) :
    A (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * A v := by
  have h : A (v ∘ σ) = Equiv.Perm.sign σ • A v := A.toAlternatingMap.map_perm v σ
  rw [h, Units.smul_def, zsmul_eq_mul]

/-! ### Real/complex coordinates, alternating forms on `ComplexSpace 2`, and exterior derivative -/

private lemma realToComplex_complexToReal (z : ComplexSpace 2) :
    realToComplex 2 (complexToReal 2 z) = z := by
  ext j
  fin_cases j <;> apply Complex.ext <;> simp [realToComplex, complexToReal]

private lemma complexToReal_realToComplex (x : Fin 4 → ℝ) :
    complexToReal 2 (realToComplex 2 x) = x := by
  funext k
  fin_cases k <;> simp [realToComplex, complexToReal]

private lemma realToComplex_single (k : Fin 4) :
    realToComplex 2 (Pi.single k 1) = stdComplexFrame 2 k := by
  ext j
  fin_cases k <;> fin_cases j <;> apply Complex.ext <;>
    simp [realToComplex, stdComplexFrame, Pi.single_apply]

private lemma complexToReal_stdComplexFrame (k l : Fin 4) :
    complexToReal 2 (stdComplexFrame 2 k) l = if k = l then 1 else 0 := by
  rw [← realToComplex_single, complexToReal_realToComplex]
  by_cases h : k = l
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne' h]

private def complexToRealCLE : ComplexSpace 2 ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := complexToReal 2
      map_add' := fun u v => by funext k; fin_cases k <;> simp [complexToReal]
      map_smul' := fun r u => by funext k; fin_cases k <;> simp [complexToReal]
      invFun := realToComplex 2
      left_inv := realToComplex_complexToReal
      right_inv := complexToReal_realToComplex }

private def realCoordCLM (k : Fin 4) : ComplexSpace 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).comp
    complexToRealCLE.toContinuousLinearMap

private lemma realCoordCLM_apply (k : Fin 4) (u : ComplexSpace 2) :
    realCoordCLM k u = complexToReal 2 u k := rfl

private lemma complexSpace2_expand (u : ComplexSpace 2) :
    u = ∑ k : Fin 4, (complexToReal 2 u k) • stdComplexFrame 2 k := by
  conv_lhs => rw [← realToComplex_complexToReal u]
  have hx : complexToReal 2 u = ∑ k : Fin 4, (complexToReal 2 u k) • Pi.single k (1 : ℝ) := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro k _ hkl; have h0 : (Pi.single k (1 : ℝ) : Fin 4 → ℝ) l = 0 :=
        Pi.single_eq_of_ne (Ne.symm hkl) 1
      rw [Pi.smul_apply, h0, smul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hmap : realToComplex 2 (complexToReal 2 u) =
      ∑ k : Fin 4, (complexToReal 2 u k) • realToComplex 2 (Pi.single k 1) := by
    change complexToRealCLE.symm (complexToReal 2 u) =
      ∑ k : Fin 4, (complexToReal 2 u k) • complexToRealCLE.symm (Pi.single k 1)
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul complexToRealCLE.symm _ _
  rw [hmap]
  exact Finset.sum_congr rfl fun k _ => by rw [realToComplex_single]

/-- Continuous alternating `m`-form obtained by antisymmetrizing `m` continuous real-linear
`ℂ`-valued `1`-forms on `ComplexSpace 2`. -/
private def mkWedgeOneForms {m : ℕ} (ℓ : Fin m → (ComplexSpace 2 →L[ℝ] ℂ)) :
    ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ :=
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin m => ComplexSpace 2) ℂ :=
    ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).restrictScalars
          ℝ).compContinuousLinearMap
          (fun i => ℓ (σ.symm i))
  { toContinuousMultilinearMap := M
    map_eq_zero_of_eq' := fun v i j hvivj hij => by
      have hM : M v = ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin m, ℓ (σ.symm r) (v r) := by
        simp [M]
      change M v = 0; rw [hM]
      have hrew : ∀ σ : Equiv.Perm (Fin m),
          (∏ r : Fin m, ℓ (σ.symm r) (v r)) = ∏ r : Fin m, ℓ r (v (σ r)) := fun σ =>
        by simpa using Equiv.prod_comp σ.symm (fun r => ℓ r (v (σ r)))
      simp_rw [hrew]
      let τ : Equiv.Perm (Fin m) := Equiv.swap i j
      have hsum : (∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin m, ℓ r (v (σ r))) =
        ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * ∏ r : Fin m, ℓ r (v ((τ * σ) r)) :=
        (Equiv.sum_comp (Equiv.mulLeft τ) _).symm
      have hneg : ∀ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * (∏ r : Fin m, ℓ r (v ((τ * σ) r))) =
            -(((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin m, ℓ r (v (σ r))) := by
        intro σ
        have hsign : Equiv.Perm.sign (τ * σ) = -Equiv.Perm.sign σ := by
          rw [map_mul, Equiv.Perm.sign_swap hij, neg_one_mul]
        have hvτ : ∀ r : Fin m, v ((τ * σ) r) = v (σ r) := by
          intro r
          change v (Equiv.swap i j (σ r)) = v (σ r)
          by_cases h1 : σ r = i
          · rw [h1, Equiv.swap_apply_left, hvivj]
          · by_cases h2 : σ r = j
            · rw [h2, Equiv.swap_apply_right, hvivj]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp_rw [hsign, hvτ, Units.val_neg, Int.cast_neg, neg_mul]
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum
      linear_combination hsum / 2 }

private lemma mkWedgeOneForms_apply {m : ℕ} (ℓ : Fin m → (ComplexSpace 2 →L[ℝ] ℂ))
    (v : Fin m → ComplexSpace 2) :
    mkWedgeOneForms ℓ v =
      ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin m, ℓ r (v (σ r)) := by
  have hM : mkWedgeOneForms ℓ v = ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin m, ℓ (σ.symm r) (v r) := by
    simp [mkWedgeOneForms]
  rw [hM]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  exact by simpa using Equiv.prod_comp σ.symm (fun r => ℓ r (v (σ r)))

/-- Standard elementary alternating `m`-form `dx_{f 0} ∧ ⋯ ∧ dx_{f (m-1)}` on `ComplexSpace 2`. -/
private def basisAltForm {m : ℕ} (f : Fin m → Fin 4) :
    ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ :=
  mkWedgeOneForms fun r => Complex.ofRealCLM.comp (realCoordCLM (f r))

private lemma basisAltForm_on_frame {m : ℕ} {f g : Fin m → Fin 4}
    (hf : StrictMono f) (hg : StrictMono g) :
    basisAltForm f (fun r => stdComplexFrame 2 (g r)) = if f = g then 1 else 0 := by
  rw [basisAltForm, mkWedgeOneForms_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ r : Fin m, ((complexToReal 2 (stdComplexFrame 2 (g (σ r))) (f r) : ℝ) : ℂ)) =
      if f = g ∧ σ = 1 then 1 else 0 := by
    intro σ
    by_cases hall : ∀ r : Fin m, g (σ r) = f r
    · have hfg : f = g := by
        have hrange : Finset.image f Finset.univ = Finset.image g Finset.univ := by
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => ⟨σ r, (hall r).trans hr⟩,
            fun ⟨r, hr⟩ => ⟨σ.symm r, by rw [← hall (σ.symm r), Equiv.apply_symm_apply, hr]⟩⟩
        have hfeq : ∀ r : Fin m, f r = g r := by
          intro r
          have hcard : ∀ s : Fin m,
              ((Finset.image f Finset.univ).filter (· < f s)).card = s.1 := by
            intro s
            have hfil : (Finset.image f Finset.univ).filter (· < f s) =
                Finset.image f (Finset.univ.filter (· < s)) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨t, rfl⟩, hlt⟩
                exact ⟨t, hf.lt_iff_lt.mp hlt, rfl⟩
              · rintro ⟨t, hlt, rfl⟩
                exact ⟨⟨t, rfl⟩, hf hlt⟩
            rw [hfil, Finset.card_image_of_injective _ hf.injective]
            have hbij : (Finset.univ.filter (· < s)).card = (Finset.Iio s).card := by
              congr 1; ext t; simp
            rw [hbij, Fin.card_Iio]
          have hcardg : ∀ s : Fin m,
              ((Finset.image g Finset.univ).filter (· < g s)).card = s.1 := by
            intro s
            have hfil : (Finset.image g Finset.univ).filter (· < g s) =
                Finset.image g (Finset.univ.filter (· < s)) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨t, rfl⟩, hlt⟩; exact ⟨t, hg.lt_iff_lt.mp hlt, rfl⟩
              · rintro ⟨t, hlt, rfl⟩; exact ⟨⟨t, rfl⟩, hg hlt⟩
            rw [hfil, Finset.card_image_of_injective _ hg.injective]
            have hbij : (Finset.univ.filter (· < s)).card = (Finset.Iio s).card := by
              congr 1; ext t; simp
            rw [hbij, Fin.card_Iio]
          obtain ⟨s, hs⟩ := Finset.mem_image.mp
            (hrange ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))
          have hsr : s = r := Fin.ext (by
            rw [← hcardg s, hs.2, ← hrange, hcard r])
          rw [← hs.2, hsr]
        funext r; exact hfeq r
      have hσ : σ = 1 := by
        ext r
        exact congrArg Fin.val (hg.injective ((hall r).trans (congrFun hfg r)))
      rw [if_pos ⟨hfg, hσ⟩, hσ]
      simp [complexToReal_stdComplexFrame, hfg]
    · have hnot : ¬ (f = g ∧ σ = 1) := by
        rintro ⟨rfl, rfl⟩
        exact hall fun _ => rfl
      rw [if_neg hnot]
      have hex : ∃ r : Fin m, g (σ r) ≠ f r := by
        by_contra h; exact hall fun r => not_not.mp fun hr => h ⟨r, hr⟩
      obtain ⟨r₀, hr₀⟩ := hex
      have hp0 : (∏ r : Fin m,
          ((complexToReal 2 (stdComplexFrame 2 (g (σ r))) (f r) : ℝ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by
          simp [complexToReal_stdComplexFrame, hr₀])
      rw [hp0, mul_zero]
  change (∑ σ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ r : Fin m, ((complexToReal 2 (stdComplexFrame 2 (g (σ r))) (f r) : ℝ) : ℂ)) = _
  simp_rw [hterm]
  by_cases hfg : f = g
  · simp [hfg]
  · simp [hfg]

private lemma altForm_eq_of_on_strictMono {m : ℕ}
    {A B : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (h : ∀ f : Fin m → Fin 4, StrictMono f →
      A (fun r => stdComplexFrame 2 (f r)) = B (fun r => stdComplexFrame 2 (f r))) :
    A = B := by
  have hall : ∀ g : Fin m → Fin 4,
      A (fun r => stdComplexFrame 2 (g r)) = B (fun r => stdComplexFrame 2 (g r)) := by
    intro g
    by_cases hinj : Function.Injective g
    · let s : Finset (Fin 4) := Finset.image g Finset.univ
      have hs : s.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let e : Fin m ≃o s := s.orderIsoOfFin hs
      let f : Fin m → Fin 4 := fun r => (e r).1
      have hf : StrictMono f := fun a b hab => e.lt_iff_lt.mpr hab
      let σfun : Fin m → Fin m := fun r =>
        e.symm ⟨g r, Finset.mem_image_of_mem g (Finset.mem_univ r)⟩
      have hσ_inj : Function.Injective σfun := by
        intro a b hab
        apply hinj
        have := congrArg (fun x => (e x).1) hab
        simpa [σfun] using this
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σfun
        ((Finite.injective_iff_bijective).mp hσ_inj)
      have hg_eq : (fun r => stdComplexFrame 2 (g r)) =
          (fun r => stdComplexFrame 2 (f r)) ∘ σ := by
        funext r
        change stdComplexFrame 2 (g r) = stdComplexFrame 2 (e (σfun r)).1
        simp [σfun]
      rw [hg_eq, contAlt_map_perm A _ σ, contAlt_map_perm B _ σ, h f hf]
    · have hex : ∃ i j : Fin m, g i = g j ∧ i ≠ j := by
        by_contra hno
        exact hinj fun i j hij => by_contra fun hne => hno ⟨i, j, hij, hne⟩
      obtain ⟨i, j, hgij, hij⟩ := hex
      rw [A.map_eq_zero_of_eq _ (by rw [hgij]) hij,
          B.map_eq_zero_of_eq _ (by rw [hgij]) hij]
  ext v
  have hv : v = fun r => ∑ k : Fin 4, (complexToReal 2 (v r) k) • stdComplexFrame 2 k :=
    funext fun r => complexSpace2_expand (v r)
  change A.toContinuousMultilinearMap v = B.toContinuousMultilinearMap v
  rw [hv, ContinuousMultilinearMap.map_sum_finset, ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [ContinuousMultilinearMap.map_smul_univ]
  exact congrArg _ (hall g)

private lemma altForm_eq_sum_basis {m : ℕ} (A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) :
    A = ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin 4 => StrictMono f),
      A (fun r => stdComplexFrame 2 (f r)) • basisAltForm f := by
  refine altForm_eq_of_on_strictMono fun g hg => ?_
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  have hcongr : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin 4 => StrictMono f),
      A (fun r => stdComplexFrame 2 (f r)) *
        basisAltForm f (fun r => stdComplexFrame 2 (g r)) =
      if f = g then A (fun r => stdComplexFrame 2 (g r)) else 0 := by
    intro f hf
    rw [basisAltForm_on_frame (Finset.mem_filter.mp hf).2 hg]
    by_cases hfg : f = g <;> simp [hfg]
  rw [Finset.sum_congr rfl hcongr]
  simp [hg]

private lemma altForm_five_eq_zero (A : ComplexSpace 2 [⋀^Fin 5]→L[ℝ] ℂ) : A = 0 := by
  rw [altForm_eq_sum_basis A]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hle := Fintype.card_le_of_injective f (Finset.mem_filter.mp hf).2.injective
  simp at hle

private lemma altForm_four_apply (A : ComplexSpace 2 [⋀^Fin 4]→L[ℝ] ℂ)
    (v : Fin 4 → ComplexSpace 2) :
    A v = A (stdComplexFrame 2) *
      ((Matrix.det (fun r s : Fin 4 => complexToReal 2 (v s) r) : ℝ) : ℂ) := by
  have huniq : Finset.univ.filter (fun f : Fin 4 → Fin 4 => StrictMono f) = {id} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hf => funext fun r => ?_, fun h => h ▸ strictMono_id⟩
    have hge : ∀ k : ℕ, (hk : k < 4) → k ≤ (f ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
          (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
    have hle : ∀ d : ℕ, ∀ k : ℕ, k + d = 3 → (hk : k < 4) → (f ⟨k, hk⟩).1 ≤ k := by
      intro d
      induction d with
      | zero => intro k hkd hk; omega
      | succ d ih =>
        intro k hkd hk
        have h1 : (f ⟨k, hk⟩).1 < (f ⟨k + 1, by omega⟩).1 :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have h2 := ih (k + 1) (by omega) (by omega)
        omega
    exact Fin.ext (le_antisymm (hle (3 - r.1) r.1 (by omega) r.2) (hge r.1 r.2))
  have happ := congrArg (fun B : ComplexSpace 2 [⋀^Fin 4]→L[ℝ] ℂ => B v)
    (altForm_eq_sum_basis A)
  rw [huniq] at happ
  simp only [Finset.sum_singleton, ContinuousAlternatingMap.smul_apply, id_eq,
    smul_eq_mul] at happ
  rw [happ]
  congr 1
  rw [basisAltForm, mkWedgeOneForms_apply]
  have hd : Matrix.det (Matrix.of fun r s : Fin 4 => complexToReal 2 (v s) r) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin 4,
        complexToReal 2 (v (σ r)) r := by
    rw [Matrix.det_apply, ← (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4))) _ _ (fun _ =>
      rfl))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← (Fintype.prod_equiv σ _ _ (fun _ => rfl))]
    exact Finset.prod_congr rfl fun r _ => by simp [Matrix.of_apply]
  change _ = ((Matrix.det (Matrix.of fun r s : Fin 4 => complexToReal 2 (v s) r) : ℝ) : ℂ)
  rw [hd, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod]
  rfl

private def altFormToMultilinearCLM (m : ℕ) :
    (ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => ComplexSpace 2) ℂ where
  toFun := ContinuousAlternatingMap.toContinuousMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_induced_dom

private def altFormEvalCLM {m : ℕ} (v : Fin m → ComplexSpace 2) :
    (ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ComplexSpace 2) ℂ v).comp
    (altFormToMultilinearCLM m)

private lemma altFormEvalCLM_apply {m : ℕ} (v : Fin m → ComplexSpace 2)
    (A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) : altFormEvalCLM v A = A v := rfl

private lemma contDiffOn_altForm_iff {m : ℕ} {S : Set (ComplexSpace 2)}
    {α : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ} :
    ContDiffOn ℝ (⊤ : ℕ∞) α S ↔
      ∀ v : Fin m → ComplexSpace 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => α u v) S := by
  constructor
  · intro hα v
    exact (altFormEvalCLM v).contDiff.comp_contDiffOn hα
  · intro hv
    have heq : α = fun u =>
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin 4 => StrictMono f),
          α u (fun r => stdComplexFrame 2 (f r)) • basisAltForm f :=
      funext fun u => altForm_eq_sum_basis (α u)
    rw [heq]
    exact ContDiffOn.sum fun f _ => (hv _).smul contDiffOn_const

private lemma contDiff_altForm_iff {m : ℕ}
    {α : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ} :
    ContDiff ℝ (⊤ : ℕ∞) α ↔
      ∀ v : Fin m → ComplexSpace 2, ContDiff ℝ (⊤ : ℕ∞) (fun u => α u v) := by
  simp_rw [← contDiffOn_univ, contDiffOn_altForm_iff]

private lemma fderiv_altForm_apply {m : ℕ}
    {α : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    {u : ComplexSpace 2} (hα : DifferentiableAt ℝ α u)
    (w : ComplexSpace 2) (v : Fin m → ComplexSpace 2) :
    (fderiv ℝ α u w) v = fderiv ℝ (fun u' => α u' v) u w := by
  have h := ((altFormEvalCLM v).hasFDerivAt.comp u hα.hasFDerivAt).fderiv
  exact (congrArg (fun L : ComplexSpace 2 →L[ℝ] ℂ => L w) h).symm

private lemma contDiffOn_pullbackAltForm {m : ℕ} {S T : Set (ComplexSpace 2)}
    {τ : ComplexSpace 2 → ComplexSpace 2}
    {β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (hS : IsOpen S) (hτ : ContDiffOn ℝ (⊤ : ℕ∞) τ S) (hST : Set.MapsTo τ S T)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (β (τ u)).compContinuousLinearMap (fderiv ℝ τ u)) S := by
  rw [contDiffOn_altForm_iff]
  intro v
  have hfderiv : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ τ) S :=
    (hτ.fderivWithin hS.uniqueDiffOn (m := (⊤ : ℕ∞)) (show ((⊤ : ℕ∞) +
      1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).congr
      fun u hu => (fderivWithin_of_isOpen hS hu).symm
  have hdv : ∀ r : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ τ u (v r)) S := fun r =>
    (ContinuousLinearMap.apply ℝ (ComplexSpace 2) (v r)).contDiff.comp_contDiffOn hfderiv
  have heq : (fun u => (β (τ u)).compContinuousLinearMap (fderiv ℝ τ u) v) =
      fun u => ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin 4 => StrictMono f),
        β (τ u) (fun r => stdComplexFrame 2 (f r)) *
          basisAltForm f (fun r => fderiv ℝ τ u (v r)) := by
    funext u
    have h1 := congrArg (fun A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ =>
      A (fun r => fderiv ℝ τ u (v r))) (altForm_eq_sum_basis (β (τ u)))
    change (β (τ u)) (fun r => fderiv ℝ τ u (v r)) = _
    rw [h1]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun f _ => ?_
  have hcoef : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => β (τ u) (fun r => stdComplexFrame 2 (f r))) S :=
    ((contDiffOn_altForm_iff.mp hβ) _).comp hτ hST
  have hbas : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => basisAltForm f (fun r => fderiv ℝ τ u (v r))) S := by
    simp only [basisAltForm, mkWedgeOneForms_apply]
    refine ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun r _ => ?_)
    exact (Complex.ofRealCLM.comp (realCoordCLM (f r))).contDiff.comp_contDiffOn (hdv (σ r))
  exact hcoef.mul hbas

/-- Model Cartan exterior derivative on `ComplexSpace 2`. -/
private def extDerivModel {m : ℕ}
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (u : ComplexSpace 2) : ComplexSpace 2 [⋀^Fin (m + 1)]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ β u)

private lemma extDerivModel_apply {m : ℕ}
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (u : ComplexSpace 2) (v : Fin (m + 1) → ComplexSpace 2) :
    extDerivModel β u v =
      ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
        (fderiv ℝ β u (v j)) (Fin.removeNth j v) := by
  rw [extDerivModel, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zsmul_eq_mul]

private lemma contDiffOn_extDerivModel {m : ℕ} {S : Set (ComplexSpace 2)} (hS : IsOpen S)
    {β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extDerivModel β) S := by
  rw [contDiffOn_altForm_iff]
  intro v
  simp only [extDerivModel_apply]
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ β) S :=
    (hβ.fderivWithin hS.uniqueDiffOn (m := (⊤ : ℕ∞)) (show ((⊤ : ℕ∞) +
      1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).congr
      fun u hu => (fderivWithin_of_isOpen hS hu).symm
  refine ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_
  let ev : (ComplexSpace 2 →L[ℝ] ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    (altFormEvalCLM (Fin.removeNth j v)).comp
      (ContinuousLinearMap.apply ℝ (ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) (v j))
  exact ev.contDiff.comp_contDiffOn hfd

private lemma contDiff_extDerivModel {m : ℕ}
    {β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) :
    ContDiff ℝ (⊤ : ℕ∞) (extDerivModel β) := by
  rw [← contDiffOn_univ] at hβ ⊢
  exact contDiffOn_extDerivModel isOpen_univ hβ

/-- Double alternating sum cancellation `∑_{j} ∑_{i} (-1)^{j+i} S(v_j, (removeNth j v)_i) = 0`
when `S(a, b) = S(b, a)`. -/
private lemma alternating_double_sum_eq_zero {m : ℕ}
    (F : ∀ j : Fin (m + 2), Fin (m + 1) → ℂ)
    (hsym : ∀ (a b : Fin (m + 2)) (hab : a < b),
      F b ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ =
      F a ⟨b.1 - 1, by omega⟩) :
    (∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.1 : ℂ) *
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.1 : ℂ) * F j i) = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  let P := Fin (m + 2) × Fin (m + 1)
  let term : P → ℂ := fun p => (((-1 : ℤ) ^ p.1.1 : ℂ) * ((-1 : ℤ) ^ p.2.1 : ℂ)) * F p.1 p.2
  change (∑ j : Fin (m + 2), ∑ i : Fin (m + 1), term (j, i)) = 0
  rw [← Fintype.sum_prod_type']
  let inv : P → P := fun p =>
    if h : p.2.1 < p.1.1 then
      (⟨p.2.1, Nat.lt_trans h p.1.2⟩, ⟨p.1.1 - 1, by omega⟩)
    else
      (⟨p.2.1 + 1, Nat.succ_lt_succ p.2.2⟩, ⟨p.1.1, by omega⟩)
  have hinv : ∀ p : P, inv (inv p) = p := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases h : i < j
    · have h2 : ¬ j - 1 < i := by omega
      dsimp only [inv]; rw [dif_pos h, dif_neg h2]
      exact Prod.ext (Fin.ext (show j - 1 + 1 = j by omega)) rfl
    · have h2 : j < i + 1 := by omega
      dsimp only [inv]; rw [dif_neg h, dif_pos h2]
      exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel i 1))
  have hneg : ∀ p : P, term (inv p) = -term p := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases h : i < j
    · simp only [inv, dif_pos h, term]
      have hF := hsym ⟨i, Nat.lt_trans h hj⟩ ⟨j, hj⟩ h
      simp only at hF
      rw [← hF]
      have hpow : ((-1 : ℤ) ^ j : ℂ) = -((-1 : ℤ) ^ (j - 1) : ℂ) := by
        have hj1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj1]
        push_cast [pow_succ]; ring
      rw [hpow]; ring
    · simp only [inv, dif_neg h, term]
      have hlt : (⟨j, hj⟩ : Fin (m + 2)) < ⟨i + 1, Nat.succ_lt_succ hi⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hF := hsym ⟨j, hj⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩ hlt
      simp only [Nat.add_sub_cancel] at hF
      rw [hF]; push_cast [pow_succ]; ring
  have hbij : Function.Bijective inv := Function.Involutive.bijective hinv
  have hsum : (∑ p : P, term p) = ∑ p : P, term (inv p) :=
    (Equiv.sum_comp (Equiv.ofBijective inv hbij) term).symm
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linear_combination hsum / 2

private lemma removeNth_removeNth_eq {m : ℕ} {α : Type*} (v : Fin (m + 2) → α)
    (a b : Fin (m + 2)) (hab : a < b) :
    Fin.removeNth ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ (Fin.removeNth b v) =
    Fin.removeNth ⟨b.1 - 1, by omega⟩ (Fin.removeNth a v) := by
  funext k
  simp only [Fin.removeNth, Fin.succAbove]
  have hab' : a.1 < b.1 := hab
  change v (b.succAbove ((⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ : Fin (m +
    1)).succAbove k)) =
    v (a.succAbove ((⟨b.1 - 1, by omega⟩ : Fin (m + 1)).succAbove k))
  congr 1; apply Fin.ext
  have hval : ∀ {r : ℕ} (p : Fin (r + 1)) (q : Fin r),
      (p.succAbove q).1 = if q.1 < p.1 then q.1 else q.1 + 1 := by
    intro r p q; simp only [Fin.succAbove]
    by_cases h : q.1 < p.1
    · rw [if_pos (show q.castSucc < p from h), if_pos h]; rfl
    · rw [if_neg (show ¬ q.castSucc < p from h), if_neg h]; rfl
  simp only [hval]
  split_ifs <;> omega

/-- `d (d β) = 0` for any smooth `m`-form `β` on an open set in `ComplexSpace 2`. -/
private lemma extDerivModel_extDerivModel {m : ℕ} {S : Set (ComplexSpace 2)} (hS : IsOpen S)
    {β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β S) {u : ComplexSpace 2} (hu : u ∈ S) :
    extDerivModel (extDerivModel β) u = 0 := by
  ext v
  rw [extDerivModel_apply]; change _ = (0 : ℂ)
  have hdβ : DifferentiableAt ℝ (extDerivModel β) u :=
    ((contDiffOn_extDerivModel hS hβ).contDiffAt (hS.mem_nhds hu)).differentiableAt (by simp)
  have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) β u := hβ.contDiffAt (hS.mem_nhds hu)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ β) u :=
    ((hβ.fderivWithin hS.uniqueDiffOn (m := (⊤ : ℕ∞)) (show ((⊤ : ℕ∞) +
      1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).congr
      (fun w hw => (fderivWithin_of_isOpen hS hw).symm) |>.contDiffAt
        (hS.mem_nhds hu)).differentiableAt (by simp)
  have hsym2 := hβ_at.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have hstep : ∀ j : Fin (m + 2),
      (fderiv ℝ (extDerivModel β) u (v j)) (Fin.removeNth j v) =
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.1 : ℂ) *
        ((fderiv ℝ (fderiv ℝ β) u (v j)) (Fin.removeNth j v i))
          (Fin.removeNth i (Fin.removeNth j v)) := by
    intro j
    rw [fderiv_altForm_apply hdβ]
    simp_rw [extDerivModel_apply]
    let wj := Fin.removeNth j v
    have hdiff_i : ∀ i : Fin (m + 1),
        HasFDerivAt (fun u' => ((-1 : ℤ) ^ i.1 : ℂ) * (fderiv ℝ β u' (wj i)) (Fin.removeNth i wj))
          (((-1 : ℤ) ^ i.1 : ℂ) •
            ((altFormEvalCLM (Fin.removeNth i wj)).comp
              ((fderiv ℝ (fderiv ℝ β) u).flip (wj i)))) u := fun i => by
      have h1 : HasFDerivAt (fun u' => fderiv ℝ β u' (wj i))
          ((fderiv ℝ (fderiv ℝ β) u).flip (wj i)) u := by
        simpa using hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const (wj i) u)
      exact ((altFormEvalCLM (Fin.removeNth i wj)).hasFDerivAt.comp u h1).const_mul
        ((-1 : ℤ) ^ i.1 : ℂ)
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hdiff_i i).fderiv
    change fderiv ℝ (fun u' => ∑ i : Fin (m + 1), _) u (v j) = _
    rw [hsum]
    simp [wj, altFormEvalCLM]; rfl
  simp_rw [hstep]
  refine alternating_double_sum_eq_zero
    (fun j i => ((fderiv ℝ (fderiv ℝ β) u (v j)) (Fin.removeNth j v i))
      (Fin.removeNth i (Fin.removeNth j v))) ?_
  intro a b hab
  have hv1 : Fin.removeNth b v ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ = v a := by
    simp [Fin.removeNth, Fin.succAbove, Fin.mk_lt_mk.mpr hab]
  have hv2 : Fin.removeNth a v ⟨b.1 - 1, by omega⟩ = v b := by
    have hab' : a.1 < b.1 := hab
    have hnot : ¬ ((⟨b.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < a) :=
      not_lt.mpr (show a.1 ≤ b.1 - 1 by omega)
    simp only [Fin.removeNth, Fin.succAbove, if_neg hnot]
    exact congrArg v (Fin.ext (show b.1 - 1 + 1 = b.1 by omega))
  rw [hv1, hv2, removeNth_removeNth_eq v a b hab, hsym2.eq (v b) (v a)]

/-- Pullback commutes with exterior derivative: `d(τ^* β) = τ^* (dβ)`. -/
private lemma extDerivModel_pullback {m : ℕ} {S T : Set (ComplexSpace 2)}
    (hS : IsOpen S) (hT : IsOpen T)
    {τ : ComplexSpace 2 → ComplexSpace 2}
    {β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ}
    (hτ : ContDiffOn ℝ (⊤ : ℕ∞) τ S) (hST : Set.MapsTo τ S T) (hβ : ContDiffOn ℝ (⊤ : ℕ∞) β T)
    {u : ComplexSpace 2} (hu : u ∈ S) :
    extDerivModel (fun w => (β (τ w)).compContinuousLinearMap (fderiv ℝ τ w)) u =
      (extDerivModel β (τ u)).compContinuousLinearMap (fderiv ℝ τ u) := by
  let pb : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ :=
    fun w => (β (τ w)).compContinuousLinearMap (fderiv ℝ τ w)
  have hpb_diff : DifferentiableAt ℝ pb u :=
    ((contDiffOn_pullbackAltForm hS hτ hST hβ).contDiffAt (hS.mem_nhds hu)).differentiableAt
      (by simp)
  have hτ_at : ContDiffAt ℝ (⊤ : ℕ∞) τ u := hτ.contDiffAt (hS.mem_nhds hu)
  have hτ_diff : DifferentiableAt ℝ τ u := hτ_at.differentiableAt (by simp)
  have hdτ_diff : DifferentiableAt ℝ (fderiv ℝ τ) u :=
    ((hτ.fderivWithin hS.uniqueDiffOn (m := (⊤ : ℕ∞)) (show ((⊤ : ℕ∞) +
      1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).congr
      (fun w hw => (fderivWithin_of_isOpen hS hw).symm) |>.contDiffAt
        (hS.mem_nhds hu)).differentiableAt (by simp)
  have hβ_diff : DifferentiableAt ℝ β (τ u) :=
    (hβ.contDiffAt (hT.mem_nhds (hST hu))).differentiableAt (show ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 by
      simp)
  have hsymτ := hτ_at.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  -- Product/chain rule for `w ↦ (β (τ w)) (fun r => fderiv ℝ τ w (a r))`
  have hprod : ∀ (a : Fin m → ComplexSpace 2) (ξ : ComplexSpace 2),
      fderiv ℝ (fun w => pb w a) u ξ =
        (fderiv ℝ β (τ u) (fderiv ℝ τ u ξ)) (fun r => fderiv ℝ τ u (a r)) +
        ∑ i : Fin m, (β (τ u))
          (Function.update (fun r => fderiv ℝ τ u (a r)) i
            ((fderiv ℝ (fderiv ℝ τ) u ξ) (a i))) := by
    intro a ξ
    let g : ComplexSpace 2 → Fin m → ComplexSpace 2 := fun w r => fderiv ℝ τ w (a r)
    have hg : ∀ r : Fin m, HasFDerivAt (fun w => g w r)
        ((ContinuousLinearMap.apply ℝ (ComplexSpace 2) (a r)).comp (fderiv ℝ (fderiv ℝ τ) u)) u :=
      fun r => (ContinuousLinearMap.apply ℝ (ComplexSpace 2) (a r)).hasFDerivAt.comp u
        hdτ_diff.hasFDerivAt
    have hβτ : HasFDerivAt (β ∘ τ) ((fderiv ℝ β (τ u)).comp (fderiv ℝ τ u)) u :=
      hβ_diff.hasFDerivAt.comp u hτ_diff.hasFDerivAt
    -- Expand `β (τ w)` in `basisAltForm`
    have h1 : ∀ f : Fin m → Fin 4,
        HasFDerivAt (fun w => basisAltForm f (g w))
          (∑ i : Fin m,
            ((basisAltForm f).toContinuousMultilinearMap.toContinuousLinearMap (g u) i).comp
              ((ContinuousLinearMap.apply ℝ _ (a i)).comp (fderiv ℝ (fderiv ℝ τ) u))) u := by
      intro f
      let ℓ : Fin m → ComplexSpace 2 →L[ℝ] ℂ :=
        fun r => Complex.ofRealCLM.comp (realCoordCLM (f r))
      have hfn_b : (fun w => basisAltForm f (g w)) = fun w =>
          ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin m, ℓ r (g w (σ r)) := by
        funext w; exact mkWedgeOneForms_apply ℓ (g w)
      have hpr_σ : ∀ σ : Equiv.Perm (Fin m),
          HasFDerivAt (fun w => ∏ r : Fin m, ℓ r (g w (σ r)))
            (∑ r : Fin m, (∏ s ∈ Finset.univ.erase r, ℓ s (g u (σ s))) •
              (ℓ r).comp ((ContinuousLinearMap.apply ℝ _ (a (σ r))).comp
                (fderiv ℝ (fderiv ℝ τ) u))) u := fun σ =>
        HasFDerivAt.finsetProd fun r _ => (ℓ r).hasFDerivAt.comp u (hg (σ r))
      rw [hfn_b]
      refine (HasFDerivAt.fun_sum (fun σ (_ : σ ∈ Finset.univ) =>
        (hpr_σ σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun z => ?_
      simp only [sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
        ContinuousMultilinearMap.toContinuousLinearMap_apply, Finset.mul_sum]
      have hupd : ∀ i : Fin m, basisAltForm f
          (Function.update (g u) i (((fderiv ℝ (fderiv ℝ τ) u) z) (a i))) =
          ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ s ∈ Finset.univ.erase (σ.symm i), ℓ s (g u (σ s))) *
              ℓ (σ.symm i) (((fderiv ℝ (fderiv ℝ τ) u) z) (a i))) := by
        intro i
        rw [basisAltForm, mkWedgeOneForms_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm i)), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun s hs => ?_
          have hne : σ s ≠ i := fun h => (Finset.mem_erase.mp hs).1 (by rw [← h,
            σ.symm_apply_apply])
          rw [Function.update_of_ne hne]
        · rw [Equiv.apply_symm_apply, Function.update_self]
      change _ = ∑ x : Fin m, basisAltForm f
        (Function.update (g u) x (((fderiv ℝ (fderiv ℝ τ) u) z) (a x)))
      simp_rw [hupd]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ =>
        Fintype.sum_equiv σ _ _ fun r => by simp [σ.symm_apply_apply]
    let S_idx := Finset.univ.filter (fun f : Fin m → Fin 4 => StrictMono f)
    have hfn : (fun w => pb w a) = fun w =>
        ∑ f ∈ S_idx, (β (τ w) (fun r => stdComplexFrame 2 (f r))) * basisAltForm f (g w) := by
      funext w
      have := congrArg (fun A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ => A (g w))
        (altForm_eq_sum_basis (β (τ w)))
      change β (τ w) (g w) = _
      rw [this]
      simp only [S_idx, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
    have hterm : ∀ f ∈ S_idx,
        HasFDerivAt (fun w => (β (τ w) (fun r => stdComplexFrame 2 (f r))) * basisAltForm f (g w))
          ((basisAltForm f (g u)) •
              ((altFormEvalCLM (fun r => stdComplexFrame 2 (f r))).comp
                ((fderiv ℝ β (τ u)).comp (fderiv ℝ τ u))) +
           (β (τ u) (fun r => stdComplexFrame 2 (f r))) •
              (∑ i : Fin m,
                ((basisAltForm f).toContinuousMultilinearMap.toContinuousLinearMap (g u) i).comp
                  ((ContinuousLinearMap.apply ℝ _ (a i)).comp (fderiv ℝ (fderiv ℝ τ) u)))) u := by
      intro f _
      have hc : HasFDerivAt (fun w => β (τ w) (fun r => stdComplexFrame 2 (f r)))
          ((altFormEvalCLM (fun r => stdComplexFrame 2 (f r))).comp
            ((fderiv ℝ β (τ u)).comp (fderiv ℝ τ u))) u :=
        (altFormEvalCLM _).hasFDerivAt.comp u hβτ
      have hmul := hc.mul (h1 f)
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    rw [hfn, (HasFDerivAt.fun_sum hterm).fderiv]
    simp only [sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    · have := congrArg (fun A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ => A (g u))
        (altForm_eq_sum_basis (fderiv ℝ β (τ u) (fderiv ℝ τ u ξ)))
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrArg (fun A : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ =>
        A (Function.update (g u) i ((fderiv ℝ (fderiv ℝ τ) u ξ) (a i))))
        (altForm_eq_sum_basis (β (τ u)))
      rw [this]
      simp only [S_idx, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      rfl
  ext v
  change extDerivModel pb u v = extDerivModel β (τ u) (fun j => fderiv ℝ τ u (v j))
  rw [extDerivModel_apply, extDerivModel_apply]
  simp_rw [fderiv_altForm_apply hpb_diff, hprod, mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
      (fderiv ℝ β (τ u) (fderiv ℝ τ u (v j)))
        (fun r => fderiv ℝ τ u (Fin.removeNth j v r))) =
    ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
      (fderiv ℝ β (τ u) (fderiv ℝ τ u (v j)))
        (Fin.removeNth j (fun k => fderiv ℝ τ u (v k))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
  rw [hfirst]
  suffices hzero : (∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
      ∑ i : Fin m, (β (τ u))
        (Function.update (fun r => fderiv ℝ τ u (Fin.removeNth j v r)) i
          ((fderiv ℝ (fderiv ℝ τ) u (v j)) (Fin.removeNth j v i)))) = 0 by
    rw [hzero, add_zero]
  cases m with
  | zero => simp
  | succ m' =>
    -- Shift the replaced slot `i` to slot `0` with sign `(-1)^i`
    have hshift : ∀ (A : ComplexSpace 2 [⋀^Fin (m' + 1)]→L[ℝ] ℂ)
        (w : Fin (m' + 1) → ComplexSpace 2) (i : Fin (m' + 1)) (z : ComplexSpace 2),
        A (Function.update w i z) =
          ((-1 : ℤ) ^ i.1 : ℂ) * A (Fin.cons z (Fin.removeNth i w)) := by
      intro A w i z
      have hcons : Fin.cons z (Fin.removeNth i w) =
          (Function.update w i z) ∘ (Fin.cycleRange i).symm := by
        funext r
        refine Fin.cases ?_ ?_ r
        · simp
        · intro s
          simp only [Fin.cons_succ, Fin.removeNth, Function.comp_apply]
          have hsym : (Fin.cycleRange i).symm s.succ = i.succAbove s := by
            apply (Fin.cycleRange i).injective
            rw [Equiv.apply_symm_apply, Fin.cycleRange_succAbove]
          rw [hsym, Function.update_of_ne (Fin.succAbove_ne i s)]
      rw [hcons, contAlt_map_perm A _ _, Equiv.Perm.sign_symm, Fin.sign_cycleRange, ← mul_assoc]
      have hpm : ((-1 : ℤ) ^ i.1 : ℂ) * ((((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) : ℤ) : ℂ) = 1 := by
        push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hpm, one_mul]
    simp_rw [hshift (β (τ u))]
    refine alternating_double_sum_eq_zero
      (fun j i => (β (τ u)) (Fin.cons
        ((fderiv ℝ (fderiv ℝ τ) u (v j)) (Fin.removeNth j v i))
        (Fin.removeNth i (fun r => fderiv ℝ τ u (Fin.removeNth j v r))))) ?_
    intro a b hab
    have hv1 : Fin.removeNth b v ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ = v a := by
      simp [Fin.removeNth, Fin.succAbove, Fin.mk_lt_mk.mpr hab]
    have hv2 : Fin.removeNth a v ⟨b.1 - 1, by omega⟩ = v b := by
      have hab' : a.1 < b.1 := hab
      have hnot : ¬ ((⟨b.1 - 1, by omega⟩ : Fin (m' + 1)).castSucc < a) :=
        not_lt.mpr (show a.1 ≤ b.1 - 1 by omega)
      simp only [Fin.removeNth, Fin.succAbove, if_neg hnot]
      exact congrArg v (Fin.ext (show b.1 - 1 + 1 = b.1 by omega))
    have hrem := removeNth_removeNth_eq (fun k => fderiv ℝ τ u (v k)) a b hab
    rw [hv1, hv2, hsymτ.eq (v b) (v a)]
    congr 2

/-! ### Glueing smooth forms on `ℂP²`, local chart forms, and exterior derivative -/

private lemma contMDiff_cp2ChartInv_real (j : Fin 3) :
    ContMDiff (modelReal 2) (modelReal 2) (⊤ : ℕ∞) (cp2Chart j).symm := by
  intro u
  let i : Fin 3 := cp2ChartIdx ((cp2Chart j).symm u)
  have hui : (cp2Chart j).symm u ∈ cp2Open i := mem_cp2Open_chartIdx _
  rw [contMDiffAt_iff]
  exact ⟨(continuous_cp2ChartInv j).continuousAt,
    ((contDiffOn_cp2Trans_real j i).contDiffAt
      ((isOpen_cp2TransDom j i).mem_nhds hui)).contDiffWithinAt⟩

private lemma mfderiv_cp2ChartInv_eq (j : Fin 3) (u : ComplexSpace 2) :
    mfderiv (modelReal 2) (modelReal 2) (cp2Chart j).symm u =
      fderiv ℝ (cp2Trans j (cp2ChartIdx ((cp2Chart j).symm u))) u := by
  let i : Fin 3 := cp2ChartIdx ((cp2Chart j).symm u)
  have hui : (cp2Chart j).symm u ∈ cp2Open i := mem_cp2Open_chartIdx _
  have hfd : HasFDerivAt (cp2Trans j i) (fderiv ℝ (cp2Trans j i) u) u :=
    (((contDiffOn_cp2Trans_real j i).contDiffAt
      ((isOpen_cp2TransDom j i).mem_nhds hui)).differentiableAt (by simp)).hasFDerivAt
  have hmfd : HasMFDerivAt (modelReal 2) (modelReal 2) (cp2Chart j).symm u
      (fderiv ℝ (cp2Trans j i) u) :=
    ⟨(continuous_cp2ChartInv j).continuousAt, hfd.hasFDerivWithinAt⟩
  exact hmfd.mfderiv

private lemma fderiv_cp2Trans_comp (i j k : Fin 3) {u : ComplexSpace 2}
    (huj : (cp2Chart i).symm u ∈ cp2Open j) (huk : (cp2Chart i).symm u ∈ cp2Open k) :
    fderiv ℝ (cp2Trans i k) u =
      (fderiv ℝ (cp2Trans j k) (cp2Trans i j u)).comp (fderiv ℝ (cp2Trans i j) u) := by
  have hev : cp2Trans i k =ᶠ[nhds u] cp2Trans j k ∘ cp2Trans i j := by
    filter_upwards [(isOpen_cp2TransDom i j).mem_nhds huj] with w hw
    exact (congrArg (cp2Chart k) (cp2Chart_left_inv j hw)).symm
  have h1 : DifferentiableAt ℝ (cp2Trans i j) u :=
    ((contDiffOn_cp2Trans_real i j).contDiffAt
      ((isOpen_cp2TransDom i j).mem_nhds huj)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (cp2Trans j k) (cp2Trans i j u) := by
    have hmem : (cp2Chart j).symm (cp2Trans i j u) ∈ cp2Open k := by
      have hl : (cp2Chart j).symm (cp2Trans i j u) = (cp2Chart i).symm u := cp2Chart_left_inv j huj
      rwa [hl]
    exact ((contDiffOn_cp2Trans_real j k).contDiffAt
      ((isOpen_cp2TransDom j k).mem_nhds hmem)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp u h2 h1]

private lemma cp2Trans_self (j : Fin 3) : cp2Trans j j = id := by
  funext u; exact cp2Chart_right_inv j u

private lemma fderiv_cp2Trans_self (j : Fin 3) (u : ComplexSpace 2) :
    fderiv ℝ (cp2Trans j j) u = ContinuousLinearMap.id ℝ (ComplexSpace 2) := by
  rw [cp2Trans_self]; exact fderiv_id

private lemma fderiv_cp2Trans_eq_complex (i j : Fin 3) {u : ComplexSpace 2}
    (hu : (cp2Chart i).symm u ∈ cp2Open j) :
    fderiv ℝ (cp2Trans i j) u = (fderiv ℂ (cp2Trans i j) u).restrictScalars ℝ :=
  ((((contDiffOn_cp2Trans_complex i j).contDiffAt
    ((isOpen_cp2TransDom i j).mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv

private lemma pullFormToModel_cp2Trans {m : ℕ}
    (ω : ∀ x : CP2, TangentSpace (modelComplex 2) x [⋀^Fin m]→L[ℝ] ℂ)
    (i j : Fin 3) {u : ComplexSpace 2} (hu : (cp2Chart i).symm u ∈ cp2Open j) :
    pullFormToModel 2 CP2 (cp2Chart i) ω u =
      (pullFormToModel 2 CP2 (cp2Chart j) ω (cp2Trans i j u)).compContinuousLinearMap
        (fderiv ℝ (cp2Trans i j) u) := by
  let p : CP2 := (cp2Chart i).symm u
  let k : Fin 3 := cp2ChartIdx p
  have hpj : (cp2Chart j).symm (cp2Trans i j u) = p := cp2Chart_left_inv j hu
  have hpk : p ∈ cp2Open k := mem_cp2Open_chartIdx p
  unfold pullFormToModel
  rw [mfderiv_cp2ChartInv_eq, mfderiv_cp2ChartInv_eq, hpj, fderiv_cp2Trans_comp i j k hu hpk]
  ext v; rfl

private lemma pullFormToModel_chartIdx {m : ℕ}
    (ω : ∀ x : CP2, TangentSpace (modelComplex 2) x [⋀^Fin m]→L[ℝ] ℂ) (p : CP2) :
    pullFormToModel 2 CP2 (cp2Chart (cp2ChartIdx p)) ω (cp2Chart (cp2ChartIdx p) p) = ω p := by
  let k : Fin 3 := cp2ChartIdx p
  have hpk : p ∈ cp2Open k := mem_cp2Open_chartIdx p
  have hinv : (cp2Chart k).symm (cp2Chart k p) = p := cp2Chart_left_inv k hpk
  have h1 : ∀ v, pullFormToModel 2 CP2 (cp2Chart k) ω (cp2Chart k p) v =
      ω ((cp2Chart k).symm (cp2Chart k p)) (fun r =>
        fderiv ℝ (cp2Trans k (cp2ChartIdx ((cp2Chart k).symm (cp2Chart k p)))) (cp2Chart k p) (v
          r)) := by
    intro v; unfold pullFormToModel; rw [mfderiv_cp2ChartInv_eq]; rfl
  have hk_eq : cp2ChartIdx ((cp2Chart k).symm (cp2Chart k p)) = k := congrArg cp2ChartIdx hinv
  ext v
  change (pullFormToModel 2 CP2 (cp2Chart k) ω (cp2Chart k p)) v = ω p v
  rw [h1 v]
  have hfun : (fun r =>
    fderiv ℝ (cp2Trans k (cp2ChartIdx ((cp2Chart k).symm (cp2Chart k p)))) (cp2Chart k p) (v r)) =
      v := by
    funext r
    have hfe : fderiv ℝ (cp2Trans k (cp2ChartIdx ((cp2Chart k).symm (cp2Chart k p)))) (cp2Chart k
      p) (v r) = v r := by
      rw [hk_eq]; exact congrArg (fun M => M (v r)) (fderiv_cp2Trans_self k (cp2Chart k p))
    exact hfe
  rw [hfun]; exact congrArg (fun q => ω q v) hinv

private lemma cp2Chart_dom_eq (j : Fin 3) (U : Set CP2) :
    (cp2Chart j).target ∩ (cp2Chart j).symm ⁻¹' (U ∩ (cp2Chart j).source) =
      (cp2Chart j).symm ⁻¹' U := by
  ext u
  simp [cp2Chart, cp2ChartInv_mem]

/-- Assemble a `SmoothFormOn 2 CP2 U m` from cocycle-compatible chart forms `α j`. -/
private def mkSmoothFormOn {m : ℕ} (U : Set CP2)
    (α : Fin 3 → ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (hsmooth : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (α j) ((cp2Chart j).symm ⁻¹' U))
    (hcompat : ∀ (i j : Fin 3) (u : ComplexSpace 2),
      (cp2Chart i).symm u ∈ U → (cp2Chart i).symm u ∈ cp2Open j →
      α i u = (α j (cp2Trans i j u)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j) u)) :
    SmoothFormOn 2 CP2 U m where
  toFun p := α (cp2ChartIdx p) (cp2Chart (cp2ChartIdx p) p)
  smooth_on := by
    rintro _ ⟨i, rfl⟩
    rw [cp2Chart_dom_eq]
    refine (hsmooth i).congr fun u hu => ?_
    let p : CP2 := (cp2Chart i).symm u
    let k : Fin 3 := cp2ChartIdx p
    simp only [pullFormToModel, mfderiv_cp2ChartInv_eq]
    exact (hcompat i k u hu (mem_cp2Open_chartIdx p)).symm

private lemma pullFormToModel_mkSmoothFormOn {m : ℕ} (U : Set CP2)
    (α : Fin 3 → ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (hsmooth : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (α j) ((cp2Chart j).symm ⁻¹' U))
    (hcompat : ∀ (i j : Fin 3) (u : ComplexSpace 2),
      (cp2Chart i).symm u ∈ U → (cp2Chart i).symm u ∈ cp2Open j →
      α i u = (α j (cp2Trans i j u)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j) u))
    (i : Fin 3) {u : ComplexSpace 2} (hu : (cp2Chart i).symm u ∈ U) :
    pullFormToModel 2 CP2 (cp2Chart i) (mkSmoothFormOn U α hsmooth hcompat).toFun u = α i u := by
  simp only [mkSmoothFormOn, pullFormToModel, mfderiv_cp2ChartInv_eq]
  exact (hcompat i (cp2ChartIdx ((cp2Chart i).symm u)) u hu (mem_cp2Open_chartIdx _)).symm

/-- Push a model smooth `m`-form `β` on `ComplexSpace 2` to `cp2Open j₀`. -/
private def mkLocalForm {m : ℕ} (j₀ : Fin 3)
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) : SmoothFormOn 2 CP2 (cp2Open j₀) m :=
  mkSmoothFormOn (cp2Open j₀)
    (fun i u => (β (cp2Trans i j₀ u)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j₀) u))
    (fun i => contDiffOn_pullbackAltForm (isOpen_cp2TransDom i j₀)
      (contDiffOn_cp2Trans_real i j₀) (fun _ _ => Set.mem_univ _) hβ.contDiffOn)
    (fun i j u hu₀ huj => by
      have htr : cp2Trans j j₀ (cp2Trans i j u) = cp2Trans i j₀ u :=
        congrArg (cp2Chart j₀) (cp2Chart_left_inv j huj)
      rw [htr, fderiv_cp2Trans_comp i j j₀ huj hu₀]
      ext v; rfl)

private lemma pullFormToModel_mkLocalForm {m : ℕ} (j₀ : Fin 3)
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (i : Fin 3) {u : ComplexSpace 2} (hu : (cp2Chart i).symm u ∈ cp2Open j₀) :
    pullFormToModel 2 CP2 (cp2Chart i) (mkLocalForm j₀ β hβ).toFun u =
      (β (cp2Trans i j₀ u)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j₀) u) :=
  pullFormToModel_mkSmoothFormOn _ _ _ _ i hu

private lemma pullFormToModel_mkLocalForm_self {m : ℕ} (j₀ : Fin 3)
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (u : ComplexSpace 2) :
    pullFormToModel 2 CP2 (cp2Chart j₀) (mkLocalForm j₀ β hβ).toFun u = β u := by
  rw [pullFormToModel_mkLocalForm j₀ β hβ j₀ (cp2ChartInv_mem j₀ u),
    cp2Trans_self]
  have hid : fderiv ℝ (id : ComplexSpace 2 → ComplexSpace 2) u = ContinuousLinearMap.id ℝ _ :=
    fderiv_id
  rw [hid]
  ext v; rfl

private lemma isExteriorDerivOn_mkLocalForm {m : ℕ} (j₀ : Fin 3)
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) :
    IsExteriorDerivOn (cp2Open j₀) (mkLocalForm j₀ β hβ)
      (mkLocalForm j₀ (extDerivModel β) (contDiff_extDerivModel hβ)) := by
  rintro _ ⟨i, rfl⟩ u hu v
  rw [cp2Chart_dom_eq] at hu
  rw [pullFormToModel_mkLocalForm j₀ (extDerivModel β) _ i hu]
  have hpb := extDerivModel_pullback (isOpen_cp2TransDom i j₀) isOpen_univ
    (contDiffOn_cp2Trans_real i j₀) (fun _ _ => Set.mem_univ _) hβ.contDiffOn hu
  rw [← hpb, extDerivModel_apply]
  have hev : pullFormToModel 2 CP2 (cp2Chart i) (mkLocalForm j₀ β hβ).toFun =ᶠ[nhds u]
      fun w => (β (cp2Trans i j₀ w)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j₀) w) := by
    filter_upwards [(isOpen_cp2TransDom i j₀).mem_nhds hu] with w hw
    exact pullFormToModel_mkLocalForm j₀ β hβ i hw
  rw [hev.fderiv_eq]

private lemma isBidegree_mkLocalForm_one_zero (j₀ : Fin 3)
    (ℓ : ComplexSpace 2 → (ComplexSpace 2 →L[ℂ] ℂ))
    (β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 1]→L[ℝ] ℂ)
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hβℓ : ∀ u v, β u v = ℓ u (v 0)) :
    (mkLocalForm j₀ β hβ).IsBidegree 1 0 := by
  intro p hp
  let k : Fin 3 := cp2ChartIdx p
  have hpk : p ∈ cp2Open k := mem_cp2Open_chartIdx p
  have hinv : (cp2Chart k).symm (cp2Chart k p) = p := cp2Chart_left_inv k hpk
  have hu : (cp2Chart k).symm (cp2Chart k p) ∈ cp2Open j₀ := by rwa [hinv]
  let L : ComplexSpace 2 →L[ℂ] ℂ :=
    (ℓ (cp2Trans k j₀ (cp2Chart k p))).comp (fderiv ℂ (cp2Trans k j₀) (cp2Chart k p))
  refine ⟨rfl, 1, fun _ => 1, fun _ _ => L, fun _ j => Fin.elim0 j, ?_⟩
  intro v
  have hto : (mkLocalForm j₀ β hβ).toFun p v = L (v 0) := by
    rw [← pullFormToModel_chartIdx (mkLocalForm j₀ β hβ).toFun p,
      pullFormToModel_mkLocalForm j₀ β hβ k hu]
    change β (cp2Trans k j₀ (cp2Chart k p)) (fun r =>
      fderiv ℝ (cp2Trans k j₀) (cp2Chart k p) (v r))
      = L (v 0)
    rw [hβℓ, fderiv_cp2Trans_eq_complex k j₀ hu]
    rfl
  rw [hto]
  have hrhs : (∑ _ : Fin 1, (1 : ℂ) * wedgeOneForms
      (Fin.addCases (m := 1) (n := 0) (fun _ : Fin 1 => fun w => L w)
        (fun j : Fin 0 => fun w => starRingEnd ℂ ((Fin.elim0 j : ComplexSpace 2 →L[ℂ] ℂ) w)))
      (fun i : Fin (1 + 0) => v (Fin.cast rfl i))) = L (v 0) := by
    rw [Fin.sum_univ_one, one_mul]
    unfold wedgeOneForms
    rw [perm_fin_one_univ, Finset.sum_singleton, Fin.prod_univ_one]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq]
    rfl
  exact hrhs.symm

/-- Constant zero smooth `m`-form on `U ⊆ ℂP²`. -/
private def zeroFormOn (U : Set CP2) (m : ℕ) : SmoothFormOn 2 CP2 U m where
  toFun _ := 0
  smooth_on _ _ := (contDiffOn_const (c := (0 : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ))).congr
    fun _ _ => by ext; rfl

private lemma zeroFormOn_isBidegree (U : Set CP2) (p q m : ℕ) (hpq : p + q = m) :
    (zeroFormOn U m).IsBidegree p q :=
  fun _ _ => ⟨hpq, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => by simp [zeroFormOn]⟩

private lemma zeroFormOn_isClosed (U : Set CP2) (m : ℕ) :
    (zeroFormOn U m).IsClosed := by
  intro e _ u _ v
  have h0 : pullFormToModel 2 CP2 e (zeroFormOn U m).toFun = fun _ => 0 := by
    funext w; ext a; rfl
  rw [h0]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [fderiv_const_apply]; simp

private lemma isExteriorDerivOn_zero (U : Set CP2) (m : ℕ) :
    IsExteriorDerivOn U (zeroFormOn U m) (zeroFormOn U (m + 1)) := by
  intro e _ u _ v
  have h0 : pullFormToModel 2 CP2 e (zeroFormOn U m).toFun = fun _ => 0 := by
    funext w; ext a; rfl
  rw [h0]
  change (0 : ℂ) = _
  symm; refine Finset.sum_eq_zero fun j _ => ?_
  rw [fderiv_const_apply]; simp

/-- Constant `1` smooth `0`-form on `ℂP²`. -/
private def oneForm : SmoothForm 2 CP2 0 where
  toFun _ := ContinuousAlternatingMap.constOfIsEmpty ℝ (ComplexSpace 2) (Fin 0) (1 : ℂ)
  smooth_on e _ :=
    (contDiffOn_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ (ComplexSpace 2)
      (Fin 0) (1 : ℂ))).congr fun _ _ => by ext; rfl

private lemma oneForm_isClosed : oneForm.IsClosed := by
  intro e _ u _ v
  have hc : pullFormToModel 2 CP2 e oneForm.toFun =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (ComplexSpace 2) (Fin 0) (1 : ℂ) := by
    funext w; ext a; rfl
  rw [hc]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [fderiv_const_apply]; simp

private lemma oneForm_isBidegree : oneForm.IsBidegree 0 0 := by
  intro _ _
  refine ⟨rfl, 1, fun _ => 1, fun _ i => Fin.elim0 i, fun _ j => Fin.elim0 j, fun v => ?_⟩
  have hp0 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  change (1 : ℂ) = ∑ _ : Fin 1, (1 : ℂ) * wedgeOneForms _ _
  rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
  unfold wedgeOneForms; rw [hp0, Finset.sum_singleton]; simp

/-- Global exterior derivative of any global smooth `m`-form on `ℂP²`. -/
private def globalExtDeriv {m : ℕ} (ω : SmoothForm 2 CP2 m) : SmoothForm 2 CP2 (m + 1) :=
  mkSmoothFormOn Set.univ
    (fun j => extDerivModel (pullFormToModel 2 CP2 (cp2Chart j) ω.toFun))
    (fun j => contDiffOn_extDerivModel isOpen_univ
      (by have h := ω.smooth_on (cp2Chart j) ⟨j, rfl⟩; rwa [cp2Chart_dom_eq,
        Set.preimage_univ] at h))
    (fun i j u _ huj => by
      have hωj : ContDiffOn ℝ (⊤ : ℕ∞) (pullFormToModel 2 CP2 (cp2Chart j) ω.toFun) Set.univ := by
        have h := ω.smooth_on (cp2Chart j) ⟨j, rfl⟩; rwa [cp2Chart_dom_eq, Set.preimage_univ] at h
      have hev : pullFormToModel 2 CP2 (cp2Chart i) ω.toFun =ᶠ[nhds u]
          fun w => (pullFormToModel 2 CP2 (cp2Chart j) ω.toFun (cp2Trans i j
            w)).compContinuousLinearMap
            (fderiv ℝ (cp2Trans i j) w) := by
        filter_upwards [(isOpen_cp2TransDom i j).mem_nhds huj] with w hw
        exact pullFormToModel_cp2Trans ω.toFun i j hw
      have hfeq : extDerivModel (pullFormToModel 2 CP2 (cp2Chart i) ω.toFun) u =
          extDerivModel (fun w => (pullFormToModel 2 CP2 (cp2Chart j) ω.toFun
            (cp2Trans i j w)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j) w)) u := by
        simp only [extDerivModel, hev.fderiv_eq]
      rw [hfeq]
      exact extDerivModel_pullback (isOpen_cp2TransDom i j) isOpen_univ
        (contDiffOn_cp2Trans_real i j) (fun _ _ => Set.mem_univ _) hωj huj)

private lemma isExteriorDerivOn_globalExtDeriv {m : ℕ} (ω : SmoothForm 2 CP2 m) :
    IsExteriorDerivOn Set.univ ω (globalExtDeriv ω) := by
  rintro _ ⟨i, rfl⟩ u _ v
  have hp : pullFormToModel 2 CP2 (cp2Chart i) (globalExtDeriv ω).toFun u =
      extDerivModel (pullFormToModel 2 CP2 (cp2Chart i) ω.toFun) u :=
    pullFormToModel_mkSmoothFormOn Set.univ _ _ _ i (Set.mem_univ u)
  rw [hp, extDerivModel_apply]

/-! ### Wedge product identities -/

private lemma wedgeEval_one_self {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (α : E [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin (1 + 1) → E) :
    wedgeEval α α v = 0 := by
  unfold wedgeEval
  simp only [Nat.factorial_one]
  have huniv := perm_fin_two_univ
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h; norm_num at this
  rw [huniv, Finset.sum_pair hne]
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap (by norm_num)
  have h01 : (fun i : Fin 1 => v ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 i))) = fun _ => v 1 :=
    by
    funext i; fin_cases i; rfl
  have h10 : (fun j : Fin 1 => v ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 1 j))) = fun _ => v 0 :=
    by
    funext j; fin_cases j; rfl
  have h00 : (fun i : Fin 1 => v (Fin.castAdd 1 i)) = fun _ => v 0 := by funext i; fin_cases i; rfl
  have h11 : (fun j : Fin 1 => v (Fin.natAdd 1 j)) = fun _ => v 1 := by funext j; fin_cases j; rfl
  simp only [Equiv.Perm.sign_one, hs, Equiv.Perm.coe_one, id_eq, h01, h10, h00, h11,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  ring

private lemma wedgeEval_one_left {m : ℕ}
    (α : ComplexSpace 2 [⋀^Fin 0]→L[ℝ] ℂ) (β : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ)
    (hα : α Fin.elim0 = 1) (v : Fin (0 + m) → ComplexSpace 2) :
    wedgeEval α β v = β (fun j => v (Fin.natAdd 0 j)) := by
  have hα' : ∀ w : Fin 0 → ComplexSpace 2, α w = 1 := fun w => by
    rw [Subsingleton.elim w Fin.elim0]; exact hα
  unfold wedgeEval
  simp only [Nat.factorial_zero, one_mul, hα']
  let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (0 + m)) :=
    Equiv.permCongr (finCongr (Nat.zero_add m).symm)
  have hsum : (∑ σ : Equiv.Perm (Fin (0 + m)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * β (fun j => v (σ (Fin.natAdd 0 j)))) =
    ∑ τ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * β ((fun j => v (Fin.natAdd 0 j)) ∘ τ) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Equiv.Perm.sign_permCongr]
    have hfj : (fun j : Fin m => v ((e τ) (Fin.natAdd 0 j))) = (fun j => v (Fin.natAdd 0 j)) ∘ τ :=
      by
      funext j; congr 1; apply Fin.ext
      simp [e, Equiv.permCongr_apply]
    rw [hfj]
  rw [hsum]
  have hterm : ∀ τ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * β ((fun j => v (Fin.natAdd 0 j)) ∘ τ) =
        β (fun j => v (Fin.natAdd 0 j)) := by
    intro τ
    rw [contAlt_map_perm β _ τ, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
    rw [hsq, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma wedgeEval_one_right {m : ℕ}
    (β : ComplexSpace 2 [⋀^Fin m]→L[ℝ] ℂ) (α : ComplexSpace 2 [⋀^Fin 0]→L[ℝ] ℂ)
    (hα : α Fin.elim0 = 1) (v : Fin (m + 0) → ComplexSpace 2) :
    wedgeEval β α v = β (fun i => v (Fin.castAdd 0 i)) := by
  have hα' : ∀ w : Fin 0 → ComplexSpace 2, α w = 1 := fun w => by
    rw [Subsingleton.elim w Fin.elim0]; exact hα
  unfold wedgeEval
  simp only [Nat.factorial_zero, mul_one, hα']
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 0)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * β (fun i => v (σ (Fin.castAdd 0 i))) =
        β (fun i => v (Fin.castAdd 0 i)) := by
    intro σ
    let τ : Equiv.Perm (Fin m) := Equiv.permCongr (finCongr (Nat.add_zero m)) σ
    have hfn : (fun i : Fin m => v (σ (Fin.castAdd 0 i))) = (fun i => v (Fin.castAdd 0 i)) ∘ τ :=
      funext fun _ => rfl
    have hsgn : Equiv.Perm.sign τ = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr _ σ
    rw [hfn, contAlt_map_perm β _ τ, hsgn, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsq, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.add_zero, nsmul_eq_mul]
  have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma wedgeTwoForms_one (ωs : Fin 1 → ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ)
    (v : Fin 2 → ComplexSpace 2) :
    wedgeTwoForms 1 ωs v = ωs 0 v := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 :=
    fun h => absurd (congrArg (· (0 : Fin 2)) h) (by norm_num)
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap (by norm_num)
  have hsw : ωs 0 (v ∘ Equiv.swap 0 1) = -ωs 0 v := by
    rw [contAlt_map_perm (ωs 0) v (Equiv.swap 0 1), hs]; simp
  unfold wedgeTwoForms
  have hrew : (∑ σ : Equiv.Perm (Fin (2 * 0 + 2)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (wedgeTwoForms 0 (fun i : Fin 0 => ωs i.castSucc)
        (fun i => v (σ (Fin.castAdd 2 i))) * ωs (Fin.last 0) (fun j =>
          v (σ (Fin.natAdd (2 * 0) j))))) =
    ∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (1 * ωs 0 (v ∘ σ)) :=
    Finset.sum_congr rfl fun σ _ => by
      change _ * (1 * ωs 0 (fun j : Fin 2 => v (σ (Fin.natAdd 0 j)))) = _
      congr 3; funext j; fin_cases j <;> rfl
  rw [hrew]
  have hfac : (((2 * (2 * 0).factorial : ℕ) : ℂ))⁻¹ = (((2 : ℕ) : ℂ))⁻¹ := by norm_num
  rw [hfac]
  rw [perm_fin_two_univ, Finset.sum_pair hne]
  simp only [Equiv.Perm.sign_one, hs, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul, Equiv.Perm.coe_one, Function.comp_id, hsw]
  norm_num; ring

private lemma wedgeTwoForms_two_same (η : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ)
    (v : Fin 4 → ComplexSpace 2) :
    wedgeTwoForms 2 (fun _ => η) v =
      2 * (η ![v 0, v 1] * η ![v 2, v 3] -
           η ![v 0, v 2] * η ![v 1, v 3] +
           η ![v 0, v 3] * η ![v 1, v 2]) := by
  have h1 : ∀ w : Fin 2 → ComplexSpace 2, wedgeTwoForms 1 (fun _ => η) w = η w :=
    fun w => wedgeTwoForms_one _ w
  unfold wedgeTwoForms; simp only [h1]
  have h2 : ∀ a b : ComplexSpace 2, (fun j : Fin 2 => ![a, b] j) = ![a, b] := fun _ _ => rfl
  -- Partition `Perm (Fin 4)` by `(σ 0, σ 1)` into 12 ordered pairs of distinct elements,
  -- each with 2 choices of `(σ 2, σ 3)` contributing the exact same signed product.
  have hpair : ∀ (i j : Fin 2), i ≠ j → ∀ a b : Fin 4,
      η ![v a, v b] = -η ![v b, v a] := by
    intro _ _ _ a b
    have hsw : (![v a, v b] : Fin 2 → ComplexSpace 2) = ![v b, v a] ∘ Equiv.swap 0 1 := by
      funext r; fin_cases r <;> rfl
    rw [hsw, contAlt_map_perm η ![v b, v a] (Equiv.swap 0 1), Equiv.Perm.sign_swap (by norm_num)]
    simp
  have halt : ∀ a b : Fin 4, η ![v b, v a] = -η ![v a, v b] :=
    fun a b => (hpair 0 1 (by norm_num) b a)
  let term : Equiv.Perm (Fin 4) → ℂ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (η ![v (σ 0), v (σ 1)] * η ![v (σ 2), v (σ 3)])
  have hrew : (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (η (fun i : Fin 2 => v (σ (Fin.castAdd 2 i))) *
         η (fun j : Fin 2 => v (σ (Fin.natAdd 2 j))))) =
      ∑ σ : Equiv.Perm (Fin 4), term σ := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    · congr 1; funext i; fin_cases i <;> rfl
    · congr 1; funext j; fin_cases j <;> rfl
  rw [hrew]
  -- Evaluate each of the 6 unordered `{σ 0, σ 1}` fibers via canonical coset reps
  let c01 : Equiv.Perm (Fin 4) := 1
  let c02 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let c03 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let c12 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c13 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
  let c23 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hmul_s01 : ∀ σ : Equiv.Perm (Fin 4), term (σ * s01) = term σ := by
    intro σ
    have hs : Equiv.Perm.sign (σ * s01) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap (by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)), mul_neg, mul_one]
    dsimp only [term, s01]; rw [hs]
    change (((-Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      (η ![v (σ 1), v (σ 0)] * η ![v (σ 2), v (σ 3)]) = _
    rw [halt (σ 1) (σ 0), Units.val_neg, Int.cast_neg]; ring
  have hmul_s23 : ∀ σ : Equiv.Perm (Fin 4), term (σ * s23) = term σ := by
    intro σ
    have hs : Equiv.Perm.sign (σ * s23) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap (by
        intro h
        exact absurd (congrArg Fin.val h) (by norm_num)), mul_neg, mul_one]
    dsimp only [term, s23]; rw [hs]
    change (((-Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      (η ![v (σ 0), v (σ 1)] * η ![v (σ 3), v (σ 2)]) = _
    rw [halt (σ 3) (σ 2), Units.val_neg, Int.cast_neg]; ring
  let reps : Fin 6 → Equiv.Perm (Fin 4) := ![c01, c02, c03, c12, c13, c23]
  let klein : Fin 4 → Equiv.Perm (Fin 4) := ![1, s01, s23, s01 * s23]
  let φ : Fin 6 × Fin 4 → Equiv.Perm (Fin 4) := fun p => reps p.1 * klein p.2
  have hφ_inj : Function.Injective φ := by
    have hset : ∀ (a : Fin 6) (b : Fin 4),
        ({(φ (a, b)) 0, (φ (a, b)) 1} : Finset (Fin 4)) = {(reps a) 0, (reps a) 1} := by
      intro a b
      fin_cases b
      · rfl
      · exact Finset.pair_comm _ _
      · rfl
      · exact Finset.pair_comm _ _
    have hreps : ∀ a a' : Fin 6,
        ({(reps a) 0, (reps a) 1} : Finset (Fin 4)) = {(reps a') 0, (reps a') 1} → a = a' := by
      let tag : Finset (Fin 4) → ℕ := fun s =>
        (if (0 : Fin 4) ∈ s then 1 else 0) + (if (1 : Fin 4) ∈ s then 2 else 0) +
        (if (2 : Fin 4) ∈ s then 4 else 0) + (if (3 : Fin 4) ∈ s then 8 else 0)
      have htag : ∀ a : Fin 6, tag {(reps a) 0, (reps a) 1} = ![3, 5, 9, 6, 10, 12] a := by
        intro a; fin_cases a <;> rfl
      intro a a' hs
      have ht := congrArg tag hs; rw [htag a, htag a'] at ht
      fin_cases a <;> fin_cases a' <;> first | rfl | (exfalso; norm_num at ht)
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha : a = a' := hreps a a' (by rw [← hset a b, ← hset a' b', h])
    subst ha
    have hk : klein b = klein b' := mul_left_cancel h
    have h0 := congrArg (· (0 : Fin 4)) hk
    have h2 := congrArg (· (2 : Fin 4)) hk
    refine Prod.ext rfl ?_
    have hbval : ∀ x : Fin 4, ((klein x 0).1, (klein x 2).1) = ![(0, 2), (1, 2), (0, 3), (1,
      3)] x := by
      intro x; fin_cases x <;> rfl
    have hpair : ((klein b 0).1, (klein b 2).1) = ((klein b' 0).1, (klein b' 2).1) := by rw [hk]
    rw [hbval b, hbval b'] at hpair
    fin_cases b <;> fin_cases b' <;> first | rfl | (exfalso; simp at hpair)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [Fintype.card_prod, Fintype.card_perm]; norm_num⟩
  rw [← (Equiv.ofBijective φ hφ_bij).sum_comp, Fintype.sum_prod_type]
  have hklein : ∀ a : Fin 6, (∑ b : Fin 4, term ((Equiv.ofBijective φ hφ_bij) (a,
    b))) = 4 * term (reps a) := by
    intro a
    change (∑ b : Fin 4, term (φ (a, b))) = _
    rw [Fin.sum_univ_four]
    simp only [φ, klein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, ← mul_assoc, hmul_s23, hmul_s01]
    ring
  simp_rw [hklein]
  rw [Fin.sum_univ_six]
  have hs_c01 : Equiv.Perm.sign c01 = 1 := rfl
  have hs_c02 : Equiv.Perm.sign c02 = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num))
  have hs_c03 : Equiv.Perm.sign c03 = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num))
  have hs_c12 : Equiv.Perm.sign c12 = 1 := by
    simp [c12,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (0 : Fin 4).1 ≠ (1 : Fin 4).1 by norm_num)),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (1 : Fin 4).1 ≠ (2 : Fin 4).1 by norm_num))]
  have hs_c13 : Equiv.Perm.sign c13 = 1 := by
    simp [c13,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (0 : Fin 4).1 ≠ (1 : Fin 4).1 by norm_num)),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (1 : Fin 4).1 ≠ (3 : Fin 4).1 by norm_num))]
  have hs_c23 : Equiv.Perm.sign c23 = 1 := by
    simp [c23,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (0 : Fin 4).1 ≠ (2 : Fin 4).1 by norm_num)),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (show (1 : Fin 4).1 ≠ (3 : Fin 4).1 by norm_num))]
  simp only [reps, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hs_c01, hs_c02, hs_c03, hs_c12, hs_c13, hs_c23]
  have heval :
      (c01 0, c01 1, c01 2, c01 3) = (0, 1, 2, 3) ∧
      (c02 0, c02 1, c02 2, c02 3) = (0, 2, 1, 3) ∧
      (c03 0, c03 1, c03 2, c03 3) = (0, 3, 2, 1) ∧
      (c12 0, c12 1, c12 2, c12 3) = (1, 2, 0, 3) ∧
      (c13 0, c13 1, c13 2, c13 3) = (1, 3, 2, 0) ∧
      (c23 0, c23 1, c23 2, c23 3) = (2, 3, 0, 1) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases heval with ⟨e1, e2, e3, e4, e5, e6⟩
  simp only [Prod.mk.injEq] at e1 e2 e3 e4 e5 e6
  simp only [e1, e2, e3, e4, e5, e6,
    halt (2 : Fin 4) 1, halt (2 : Fin 4) 0, halt (3 : Fin 4) 0, halt (3 : Fin 4) 1,
    halt (3 : Fin 4) 2, halt (1 : Fin 4) 0]
  have hfac : (((2 * (2 * 1).factorial : ℕ) : ℂ))⁻¹ = (1 / 4 : ℂ) := by norm_num
  rw [hfac]; push_cast; ring

private lemma wedgeTwoForms_two_pullback
    (η : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ)
    (L : ComplexSpace 2 →L[ℝ] ComplexSpace 2)
    (v : Fin 4 → ComplexSpace 2) :
    wedgeTwoForms 2 (fun _ => η.compContinuousLinearMap L) v =
      wedgeTwoForms 2 (fun _ => η) (fun k => L (v k)) := by
  rw [wedgeTwoForms_two_same, wedgeTwoForms_two_same]
  have hp : ∀ a b : Fin 4, (η.compContinuousLinearMap L) ![v a, v b] = η ![L (v a), L (v b)] := by
    intro a b; change η (fun r => L (![v a, v b] r)) = _; congr 1; funext r; fin_cases r <;> rfl
  simp only [hp]

/-! ### Inherited Chern-Weil form `c₂ = 0` on `ℂP² \ {p₀} = U₁ ∪ U₂` -/

private lemma fderiv_normSq_complex (z w : ℂ) :
    fderiv ℝ (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) z w =
      starRingEnd ℂ z * w + z * starRingEnd ℂ w := by
  have heq : (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
      fun ζ : ℂ => Complex.ofRealCLM (Complex.reCLM ζ * Complex.reCLM ζ +
        Complex.imCLM ζ * Complex.imCLM ζ) := by
    funext ζ; simp [Complex.sq_norm, Complex.normSq_apply]
  have hd : HasFDerivAt (fun ζ : ℂ => Complex.reCLM ζ * Complex.reCLM ζ +
      Complex.imCLM ζ * Complex.imCLM ζ)
      ((Complex.reCLM z • Complex.reCLM + Complex.reCLM z • Complex.reCLM) +
       (Complex.imCLM z • Complex.imCLM + Complex.imCLM z • Complex.imCLM)) z :=
    (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp z hd).fderiv
  rw [heq]; change (fderiv ℝ (Complex.ofRealCLM ∘ _) z) w = _; rw [hcomp]
  apply Complex.ext <;> simp <;> ring

private def dzAlt (idx : Fin 2) : ComplexSpace 2 [⋀^Fin 1]→L[ℝ] ℂ :=
  mkWedgeOneForms fun _ => (EuclideanSpace.proj (𝕜 := ℂ) idx).restrictScalars ℝ

private lemma dzAlt_apply (idx : Fin 2) (v : Fin 1 → ComplexSpace 2) :
    dzAlt idx v = v 0 idx := by
  rw [dzAlt, mkWedgeOneForms_apply, perm_fin_one_univ, Finset.sum_singleton]; simp

private def oneCoordConnModel (idx : Fin 2) (u : ComplexSpace 2) :
    ComplexSpace 2 [⋀^Fin 1]→L[ℝ] ℂ :=
  ((((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (u idx))) • dzAlt idx

private lemma contDiff_oneCoordConnModel (idx : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (oneCoordConnModel idx) := by
  have hpr : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => u idx) :=
    (contDiff_proj_real idx)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_normSq_complex.comp hpr))
  have hne : ∀ u : ComplexSpace 2, ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hcoef : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : ComplexSpace 2 => (((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (u idx))) :=
    (hden.inv hne).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hpr)
  exact hcoef.smul contDiff_const

private lemma fderiv_oneCoordGram (idx : Fin 2) (u v : ComplexSpace 2) :
    fderiv ℝ (fun w : ComplexSpace 2 => ((1 + ‖w idx‖ ^ 2 : ℝ) : ℂ)) u v =
      ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) * oneCoordConnModel idx u (fun _ => v) +
      ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (oneCoordConnModel idx u (fun _ => v)) := by
  let pr : ComplexSpace 2 →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) idx).restrictScalars ℝ
  have hfn : (fun w : ComplexSpace 2 => ((1 + ‖w idx‖ ^ 2 : ℝ) : ℂ)) =
      fun w => (1 : ℂ) + (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (pr w) := by
    funext w; push_cast; rfl
  have hdiff : DifferentiableAt ℝ (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (u idx) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_normSq_complex).contDiffAt (x :=
      _)).differentiableAt
      (by simp)
  have hcomp : HasFDerivAt (fun w : ComplexSpace 2 => (1 : ℂ) +
      (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (pr w))
      ((fderiv ℝ (fun ζ : ℂ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (u idx)).comp pr) u := by
    simpa using (hdiff.hasFDerivAt.comp u pr.hasFDerivAt).const_add (1 : ℂ)
  rw [hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_normSq_complex]
  have hne : ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hconj_den : starRingEnd ℂ ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) = ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  simp only [oneCoordConnModel, ContinuousAlternatingMap.smul_apply, dzAlt_apply, smul_eq_mul,
    map_mul, map_inv₀, hconj_den, RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, pr]
  rfl

private lemma oneCoordCurv_wedge_self_eq_zero (idx : Fin 2) (u : ComplexSpace 2)
    (v : Fin 4 → ComplexSpace 2) :
    wedgeTwoForms 2 (fun _ => extDerivModel (oneCoordConnModel idx) u) v = 0 := by
  -- `extDerivModel (oneCoordConnModel idx) u ![a, b]` is a multiple of
  -- `a idx * conj (b idx) - b idx * conj (a idx)`.
  let g : ℂ → ℂ := fun ζ => (((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ ζ)
  let pr : ComplexSpace 2 →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) idx).restrictScalars ℝ
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_normSq_complex)).inv
      (fun _ => Complex.ofReal_ne_zero.mpr (by positivity))).mul
      Complex.conjCLE.toContinuousLinearMap.contDiff
  have hcurv : ∀ w : Fin 2 → ComplexSpace 2,
      extDerivModel (oneCoordConnModel idx) u w =
        fderiv ℝ g (u idx) (w 0 idx) * (w 1 idx) -
        fderiv ℝ g (u idx) (w 1 idx) * (w 0 idx) := by
    intro w
    rw [extDerivModel_apply, Fin.sum_univ_two]
    have hdiff := (contDiff_oneCoordConnModel idx).contDiffAt (x :=
      u) |>.differentiableAt (by simp)
    rw [fderiv_altForm_apply hdiff, fderiv_altForm_apply hdiff]
    have hfd : ∀ a b : ComplexSpace 2,
        fderiv ℝ (fun u' => g (pr u') * (b idx)) u a =
          fderiv ℝ g (u idx) (a idx) * (b idx) := by
      intro a b
      have hg_at : HasFDerivAt g (fderiv ℝ g (u idx)) (u idx) :=
        ((hg_smooth.contDiffAt (x := u idx)).differentiableAt (by simp)).hasFDerivAt
      have h1 := (hg_at.comp u pr.hasFDerivAt).mul_const (b idx)
      have h2 := congrArg (fun M : ComplexSpace 2 →L[ℝ] ℂ => M a) h1.fderiv
      refine h2.trans ?_; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      exact mul_comm _ _
    have h0 : fderiv ℝ (fun u' => oneCoordConnModel idx u' (Fin.removeNth 0 w)) u (w 0) =
        fderiv ℝ g (u idx) (w 0 idx) * (w 1 idx) := by
      have he : (fun u' => oneCoordConnModel idx u' (Fin.removeNth 0 w)) = fun u' =>
        g (pr u') * (w 1 idx) :=
        funext fun u' => by
          simp only [oneCoordConnModel, ContinuousAlternatingMap.smul_apply, dzAlt_apply,
            smul_eq_mul, g, pr]; rfl
      rw [he]; exact hfd (w 0) (w 1)
    have h1' : fderiv ℝ (fun u' => oneCoordConnModel idx u' (Fin.removeNth 1 w)) u (w 1) =
        fderiv ℝ g (u idx) (w 1 idx) * (w 0 idx) := by
      have he : (fun u' => oneCoordConnModel idx u' (Fin.removeNth 1 w)) = fun u' =>
        g (pr u') * (w 0 idx) :=
        funext fun u' => by
          simp only [oneCoordConnModel, ContinuousAlternatingMap.smul_apply, dzAlt_apply,
            smul_eq_mul, g, pr]; rfl
      rw [he]; exact hfd (w 1) (w 0)
    rw [h0, h1']; norm_num; ring
  rw [wedgeTwoForms_two_same]
  simp only [hcurv, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- Expand the `ℝ`-linear map `L := fderiv ℝ g (u idx) : ℂ →L[ℝ] ℂ` as
  -- `L ζ = ζ.re * L 1 + ζ.im * L I` and `ζ = ζ.re + I * ζ.im`:
  let L := fderiv ℝ g (u idx)
  have hL : ∀ a b : ℂ, L a * b - L b * a =
      (((a.re * b.im - a.im * b.re : ℝ) : ℂ)) * (L 1 * Complex.I - L Complex.I) := by
    intro a b
    have hexp : ∀ ζ : ℂ, L ζ = (ζ.re : ℂ) * L 1 + (ζ.im : ℂ) * L Complex.I := by
      intro ζ
      conv_lhs => rw [← Complex.re_add_im ζ]
      have h1 : L (ζ.re : ℂ) = ζ.re • L 1 := by
        rw [show (ζ.re : ℂ) = ζ.re • (1 : ℂ) by simp [Complex.real_smul]]; exact L.map_smul ζ.re 1
      have h2 : L ((ζ.im : ℂ) * Complex.I) = ζ.im • L Complex.I := by
        rw [show (ζ.im : ℂ) * Complex.I = ζ.im • Complex.I by simp [Complex.real_smul]]
        exact L.map_smul ζ.im Complex.I
      rw [map_add, h1, h2, Complex.real_smul, Complex.real_smul]
    have h1a := hexp a; have h1b := hexp b
    have ha : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
    have hb : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
    calc L a * b - L b * a
        = ((a.re : ℂ) * L 1 + (a.im : ℂ) * L Complex.I) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I) -
          ((b.re : ℂ) * L 1 + (b.im : ℂ) * L Complex.I) * ((a.re : ℂ) + (a.im : ℂ) * Complex.I) :=
            by
            rw [← h1a, ← h1b, ← ha, ← hb]
      _ = (((a.re * b.im - a.im * b.re : ℝ) : ℂ)) * (L 1 * Complex.I - L Complex.I) := by
            push_cast; ring
  rw [hL, hL, hL, hL, hL, hL]; push_cast; ring

private def metricSreg : SmoothHermitianMetric bundleF0Reg where
  inner p u v := metricE.inner p (augFun p u) (augFun p v)
  add_left p _ u v w := by
    exact (congrArg (fun z =>
      metricE.inner p z (augFun p w)) (augFun_add p u v)).trans (metricE.add_left p (Set.mem_univ
        p) _ _ _)
  smul_left p _ c v w := by
    exact (congrArg (fun z =>
      metricE.inner p z (augFun p w)) (augFun_smul p c v)).trans (metricE.smul_left p (Set.mem_univ
        p) c _ _)
  conj_symm p _ v w := metricE.conj_symm p (Set.mem_univ p) _ _
  pos_def p hp v := by
    obtain ⟨h1, h2, h3⟩ := metricE.pos_def p (Set.mem_univ p) (augFun p v)
    refine ⟨h1, h2, fun hv => h3 fun h0 => hv (augFun_injective_of_ne_p0 hp.2 ?_)⟩
    exact h0.trans (by funext k; fin_cases k <;> rfl)
  smooth_gram _ ht := by
    have hgram : ∀ (j₀ : Fin 3) (idx : Fin 2),
        (∀ u : ComplexSpace 2, ∀ b a : Fin 2,
          metricE.inner (cp2ChartInv j₀ u)
            (augFun (cp2ChartInv j₀ u) ((tautFrame j₀).frame (cp2ChartInv j₀ u) a))
            (augFun (cp2ChartInv j₀ u) ((tautFrame j₀).frame (cp2ChartInv j₀ u) b)) =
          if a = b then ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) else 0) →
        ContMDiffOn (modelReal 2) (modelWithCornersSelf ℝ (Fin 2 → Fin 2 → ℂ)) (⊤ : ℕ∞)
          (fun x : CP2 => fun b a : Fin 2 =>
            metricE.inner x (augFun x ((tautFrame j₀).frame x a))
              (augFun x ((tautFrame j₀).frame x b)))
          (cp2Open j₀) := by
      intro j₀ idx hval
      refine contMDiffOn_cp2_real fun i => ?_
      have hmat : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => fun b a : Fin 2 =>
          if a = b then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0)
          ((cp2Chart i).symm ⁻¹' cp2Open j₀) := by
        refine contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr fun a => ?_
        by_cases hab : a = b
        · rw [show (fun u : ComplexSpace 2 => if a = b then ((1 +
            ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) =
              (fun w : ComplexSpace 2 => ((1 + ‖w idx‖ ^ 2 : ℝ) : ℂ)) ∘ cp2Trans i j₀ from
              funext fun _ => if_pos hab]
          exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
            (contDiff_normSq_complex.comp (contDiff_proj_real idx)))).comp_contDiffOn
            (contDiffOn_cp2Trans_real i j₀)
        · rw [show (fun u : ComplexSpace 2 => if a = b then ((1 +
            ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) =
              fun _ => 0 from funext fun _ => if_neg hab]
          exact contDiffOn_const
      refine hmat.congr fun u hu => funext fun b => funext fun a => ?_
      have h1 := hval (cp2Trans i j₀ u) b a
      have hl : cp2ChartInv j₀ (cp2Trans i j₀ u) = (cp2Chart i).symm u := cp2Chart_left_inv j₀ hu
      rw [hl] at h1; exact h1
    rcases ht with rfl | rfl
    · refine hgram 1 1 fun u b a => ?_
      have htv := tautGen_val_of_chartInv 1 u
      have hz : ∀ k : Fin 3, (0 : TautLine (cp2ChartInv 1 u)).1 k = 0 := fun _ => rfl
      have hv1 : cp2ChartInvVec 1 u 1 = 1 := rfl
      have hv2 : cp2ChartInvVec 1 u 2 = u 1 := rfl
      fin_cases b <;> fin_cases a <;>
        (change (∑ k : Fin 4, augFun _ _ k * starRingEnd ℂ (augFun _ _ k)) = _
         rw [Fin.sum_univ_four]; dsimp only [augFun, tautFrame]
         simp [htv, hz, hv1, hv2, Complex.mul_conj', add_comm])
    · refine hgram 2 1 fun u b a => ?_
      have htv := tautGen_val_of_chartInv 2 u
      have hz : ∀ k : Fin 3, (0 : TautLine (cp2ChartInv 2 u)).1 k = 0 := fun _ => rfl
      have hv1 : cp2ChartInvVec 2 u 1 = u 1 := rfl
      have hv2 : cp2ChartInvVec 2 u 2 = 1 := rfl
      fin_cases b <;> fin_cases a <;>
        (change (∑ k : Fin 4, augFun _ _ k * starRingEnd ℂ (augFun _ _ k)) = _
         rw [Fin.sum_univ_four]; dsimp only [augFun, tautFrame]
         simp [htv, hz, hv1, hv2, Complex.mul_conj', add_comm])

private lemma sreg_gram_chartInv (j₀ : Fin 3) (idx : Fin 2)
    (hpair : (j₀ = 1 ∧ idx = 1) ∨ (j₀ = 2 ∧ idx = 1))
    (u : ComplexSpace 2) (b a : Fin 2) :
    metricSreg.inner (cp2ChartInv j₀ u)
      ((tautFrame j₀).frame (cp2ChartInv j₀ u) a)
      ((tautFrame j₀).frame (cp2ChartInv j₀ u) b) =
    if a = b then ((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have htv := tautGen_val_of_chartInv 1 u
    have hz : ∀ k : Fin 3, (0 : TautLine (cp2ChartInv 1 u)).1 k = 0 := fun _ => rfl
    have hv1 : cp2ChartInvVec 1 u 1 = 1 := rfl
    have hv2 : cp2ChartInvVec 1 u 2 = u 1 := rfl
    fin_cases b <;> fin_cases a <;>
      (change (∑ k : Fin 4, augFun _ _ k * starRingEnd ℂ (augFun _ _ k)) = _
       rw [Fin.sum_univ_four]; dsimp only [augFun, tautFrame]
       simp [htv, hz, hv1, hv2, Complex.mul_conj', add_comm])
  · have htv := tautGen_val_of_chartInv 2 u
    have hz : ∀ k : Fin 3, (0 : TautLine (cp2ChartInv 2 u)).1 k = 0 := fun _ => rfl
    have hv1 : cp2ChartInvVec 2 u 1 = u 1 := rfl
    have hv2 : cp2ChartInvVec 2 u 2 = 1 := rfl
    fin_cases b <;> fin_cases a <;>
      (change (∑ k : Fin 4, augFun _ _ k * starRingEnd ℂ (augFun _ _ k)) = _
       rw [Fin.sum_univ_four]; dsimp only [augFun, tautFrame]
       simp [htv, hz, hv1, hv2, Complex.mul_conj', add_comm])

private lemma inheritedChernWeil_zero :
    IsInheritedChernWeilFormOn bundleE metricE (Set.univ \ {p0}) subbundleSreg 2
      (zeroFormOn (Set.univ \ {p0}) 4) := by
  refine ⟨metricSreg, fun _ _ _ _ => rfl, ?_⟩
  have hframe : ∀ (j₀ : Fin 3) (idx : Fin 2),
      ((j₀ = 1 ∧ idx = 1) ∨ (j₀ = 2 ∧ idx = 1)) →
      ∃ (θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 1)
        (Θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 2),
        IsLocalChernConnection bundleF0Reg metricSreg (tautFrame j₀) θ ∧
        IsLocalChernCurvature (cp2Open j₀) θ Θ ∧
        ∀ x ∈ cp2Open j₀, ∀ v : Fin 4 → TangentSpace (modelComplex 2) x,
          (zeroFormOn (Set.univ \ {p0}) 4).toFun x v =
            (Complex.I / (2 * (Real.pi : ℂ))) ^ 2 *
              ∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 => StrictMono f),
                ∑ σ : Equiv.Perm (Fin 2),
                  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                    wedgeTwoForms 2 (fun j : Fin 2 => (Θ (f j) (f (σ j))).toFun x) v := by
    intro j₀ idx hpair
    let θdiag := mkLocalForm j₀ (oneCoordConnModel idx) (contDiff_oneCoordConnModel idx)
    let Θdiag := mkLocalForm j₀ (extDerivModel (oneCoordConnModel idx))
      (contDiff_extDerivModel (contDiff_oneCoordConnModel idx))
    let θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 1 :=
      fun b a => if b = a then θdiag else zeroFormOn (cp2Open j₀) 1
    let Θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 2 :=
      fun b a => if b = a then Θdiag else zeroFormOn (cp2Open j₀) 2
    refine ⟨θ, Θ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b a
      by_cases hba : b = a
      · simp only [θ, hba, ↓reduceIte]
        exact isBidegree_mkLocalForm_one_zero j₀
          (fun u => (((1 + ‖u idx‖ ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (u idx)) •
            EuclideanSpace.proj (𝕜 := ℂ) idx)
          (oneCoordConnModel idx) (contDiff_oneCoordConnModel idx)
          (fun u v => by simp [oneCoordConnModel, dzAlt_apply])
      · simp only [θ, hba, ↓reduceIte]
        exact zeroFormOn_isBidegree _ 1 0 1 rfl
    · rintro b a _ ⟨i, rfl⟩ u hu v
      rw [cp2Chart_dom_eq] at hu
      have hev : (fun u' : ComplexSpace 2 =>
          metricSreg.inner ((cp2Chart i).symm u')
            ((tautFrame j₀).frame ((cp2Chart i).symm u') a)
            ((tautFrame j₀).frame ((cp2Chart i).symm u') b)) =ᶠ[nhds u]
          fun u' => if a = b then ((1 + ‖cp2Trans i j₀ u' idx‖ ^ 2 : ℝ) : ℂ) else 0 := by
        filter_upwards [(isOpen_cp2TransDom i j₀).mem_nhds hu] with w hw
        have h1 := sreg_gram_chartInv j₀ idx hpair (cp2Trans i j₀ w) b a
        have hl : cp2ChartInv j₀ (cp2Trans i j₀ w) = (cp2Chart i).symm w := cp2Chart_left_inv j₀ hw
        rwa [hl] at h1
      rw [hev.fderiv_eq]
      have hgram_u : ∀ d e : Fin 2,
          metricSreg.inner ((cp2Chart i).symm u)
            ((tautFrame j₀).frame ((cp2Chart i).symm u) d)
            ((tautFrame j₀).frame ((cp2Chart i).symm u) e) =
          if d = e then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0 := fun d e => by
        have h1 := sreg_gram_chartInv j₀ idx hpair (cp2Trans i j₀ u) e d
        have hl : cp2ChartInv j₀ (cp2Trans i j₀ u) = (cp2Chart i).symm u := cp2Chart_left_inv j₀ hu
        rwa [hl] at h1
      simp_rw [hgram_u]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        let G : ComplexSpace 2 → ℂ := fun w => ((1 + ‖w idx‖ ^ 2 : ℝ) : ℂ)
        have hG : DifferentiableAt ℝ G (cp2Trans i j₀ u) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
            (contDiff_normSq_complex.comp
              (contDiff_proj_real idx)))).contDiffAt).differentiableAt
            (by simp)
        have hτ : DifferentiableAt ℝ (cp2Trans i j₀) u :=
          ((contDiffOn_cp2Trans_real i j₀).contDiffAt
            ((isOpen_cp2TransDom i j₀).mem_nhds hu)).differentiableAt (by simp)
        change fderiv ℝ (G ∘ cp2Trans i j₀) u v = _
        rw [fderiv_comp u hG hτ, ContinuousLinearMap.comp_apply,
          fderiv_oneCoordGram idx (cp2Trans i j₀ u) (fderiv ℝ (cp2Trans i j₀) u v)]
        have hpθ := pullFormToModel_mkLocalForm j₀ (oneCoordConnModel idx)
          (contDiff_oneCoordConnModel idx) i hu
        have hs1 : (∑ c : Fin 2, (if c = a then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) *
            pullFormToModel 2 CP2 (cp2Chart i) (θ c a).toFun u (fun _ => v)) =
            ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) *
              oneCoordConnModel idx (cp2Trans i j₀ u) (fun _ => fderiv ℝ (cp2Trans i j₀) u v) := by
          rw [Finset.sum_eq_single a (fun c _ hc => by rw [if_neg hc, zero_mul])
            (fun h => absurd (Finset.mem_univ a) h)]
          simp only [↓reduceIte, θ, θdiag]; rw [hpθ]; rfl
        have hs2 : (∑ c : Fin 2, (if a = c then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) *
            starRingEnd ℂ (pullFormToModel 2 CP2 (cp2Chart i) (θ c a).toFun u (fun _ => v))) =
            ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) *
              starRingEnd ℂ (oneCoordConnModel idx (cp2Trans i j₀ u)
                (fun _ => fderiv ℝ (cp2Trans i j₀) u v)) := by
          rw [Finset.sum_eq_single a (fun c _ hc => by rw [if_neg (Ne.symm hc), zero_mul])
            (fun h => absurd (Finset.mem_univ a) h)]
          simp only [↓reduceIte, θ, θdiag]; rw [hpθ]; rfl
        rw [hs1, hs2]
      · have hba : b ≠ a := Ne.symm hab
        have h0c : fderiv ℝ (fun _ : ComplexSpace 2 => (0 : ℂ)) u v = 0 := by simp
        simp only [if_neg hab]; rw [h0c]
        have hs1 : (∑ c : Fin 2, (if c = b then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) *
            pullFormToModel 2 CP2 (cp2Chart i) (θ c a).toFun u (fun _ => v)) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            by_cases hcb : c = b
            · subst hcb; simp only [↓reduceIte, θ, if_neg hba]; exact mul_zero _
            · simp [hcb]
        have hs2 : (∑ c : Fin 2, (if a = c then ((1 + ‖cp2Trans i j₀ u idx‖ ^ 2 : ℝ) : ℂ) else 0) *
            starRingEnd ℂ (pullFormToModel 2 CP2 (cp2Chart i) (θ c b).toFun u (fun _ => v))) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            by_cases hac : a = c
            · subst hac; simp only [↓reduceIte, θ, if_neg hab]
              change _ * starRingEnd ℂ (0 : ℂ) = 0; simp
            · simp [hac]
        rw [hs1, hs2, add_zero]
    · intro b a
      by_cases hba : b = a
      · subst hba
        dsimp only [θ, Θ]; simp only [↓reduceIte]
        refine ⟨Θdiag, isExteriorDerivOn_mkLocalForm j₀ _ _, fun x _ v => ?_⟩
        have hw : ∀ c : Fin 2, wedgeEval ((if b = c then θdiag else zeroFormOn _ 1).toFun x)
            ((if c = b then θdiag else zeroFormOn _ 1).toFun x) v = 0 := by
          intro c
          by_cases hbc : b = c
          · subst hbc; simp [wedgeEval_one_self]
          · simp [hbc, zeroFormOn, wedgeEval]
        simp [hw]
      · simp only [θ, Θ, hba, ↓reduceIte]
        refine ⟨zeroFormOn (cp2Open j₀) 2, isExteriorDerivOn_zero _ 1, fun x _ v => ?_⟩
        have hw : ∀ c : Fin 2, wedgeEval ((if b = c then θdiag else zeroFormOn _ 1).toFun x)
            ((if c = a then θdiag else zeroFormOn _ 1).toFun x) v = 0 := by
          intro c
          by_cases hbc : b = c
          · subst hbc; simp [hba, zeroFormOn, wedgeEval]
          · simp [hbc, zeroFormOn, wedgeEval]
        simp [hw]
    · intro x hx v
      suffices hsum : ∀ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 => StrictMono f),
          ∀ σ : Equiv.Perm (Fin 2),
            wedgeTwoForms 2 (fun j : Fin 2 => (Θ (f j) (f (σ j))).toFun x) v = 0 by
        change (0 : ℂ) = _
        rw [Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun σ _ =>
          by rw [hsum f hf σ, mul_zero], mul_zero]
      intro f hf σ
      have hf_inj := (Finset.mem_filter.mp hf).2.injective
      by_cases hσ : σ = 1
      · subst hσ
        simp only [Equiv.Perm.coe_one, id_eq, Θ, ↓reduceIte]
        let k := cp2ChartIdx x
        have hxk : (cp2Chart k).symm (cp2Chart k x) = x :=
          cp2Chart_left_inv k (mem_cp2Open_chartIdx x)
        have hu : (cp2Chart k).symm (cp2Chart k x) ∈ cp2Open j₀ := by rwa [hxk]
        have hΘx : Θdiag.toFun x =
            (extDerivModel (oneCoordConnModel idx) (cp2Trans k j₀ (cp2Chart k
              x))).compContinuousLinearMap
              (fderiv ℝ (cp2Trans k j₀) (cp2Chart k x)) := by
          rw [← pullFormToModel_chartIdx Θdiag.toFun x]
          exact pullFormToModel_mkLocalForm j₀ _ _ k hu
        have hfnΘ : (fun j : Fin 2 => Θdiag.toFun x) = fun _ =>
          (extDerivModel (oneCoordConnModel idx) (cp2Trans k j₀ (cp2Chart k
            x))).compContinuousLinearMap (fderiv ℝ (cp2Trans k j₀) (cp2Chart k x)) :=
              funext fun _ => hΘx
        exact (congrArg (fun F =>
          wedgeTwoForms 2 F v) hfnΘ).trans ((wedgeTwoForms_two_pullback _ _ _).trans
            (oneCoordCurv_wedge_self_eq_zero idx _ _))
      · have h0 : σ 0 ≠ 0 := by
          intro h0
          have hmem := Finset.mem_insert.mp (perm_fin_two_univ ▸ Finset.mem_univ σ)
          rcases hmem with h1 | h2
          · exact hσ h1
          · exact absurd (h0.symm.trans (congrArg (· (0 : Fin 2)) (Finset.mem_singleton.mp h2)))
              (by norm_num)
        have hf0 : f 0 ≠ f (σ 0) := fun he => h0 (hf_inj he).symm
        have hΘ0 : (Θ (f 0) (f (σ 0))).toFun x = 0 := by simp [Θ, hf0, zeroFormOn]
        unfold wedgeTwoForms
        suffices ∀ σ' : Equiv.Perm (Fin 4), wedgeTwoForms 1 (fun i : Fin 1 =>
          (Θ (f i.castSucc) (f (σ i.castSucc))).toFun x)
            (fun i => v (σ' (Fin.castAdd 2 i))) = 0 by simp [this]
        intro σ'; exact (wedgeTwoForms_one _ _).trans (by
          change (Θ (f 0) (f (σ 0))).toFun x _ = 0
          rw [hΘ0]; rfl)
  intro t ht
  rcases ht with rfl | rfl
  · exact hframe 1 1 (Or.inl ⟨rfl, rfl⟩)
  · exact hframe 2 1 (Or.inr ⟨rfl, rfl⟩)

/-! ### Fubini-Study Chern-Weil forms `c(F₀)` and `resS.HasChernClasses cS` -/

private def fsDenom (u : ComplexSpace 2) : ℂ :=
  ((1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ)

private lemma fsDenom_ne_zero (u : ComplexSpace 2) : fsDenom u ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private def fsConnModel (u : ComplexSpace 2) : ComplexSpace 2 [⋀^Fin 1]→L[ℝ] ℂ :=
  (fsDenom u)⁻¹ • (starRingEnd ℂ (u 0) • dzAlt 0 + starRingEnd ℂ (u 1) • dzAlt 1)

private lemma contDiff_fsConnModel : ContDiff ℝ (⊤ : ℕ∞) fsConnModel := by
  have hpr : ∀ l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => starRingEnd ℂ (u l)) :=
    fun l => Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      (contDiff_proj_real l)
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => (fsDenom u)⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fsDenom).inv fsDenom_ne_zero
  exact hinv.smul (((hpr 0).smul contDiff_const).add ((hpr 1).smul contDiff_const))

private lemma fderiv_fsDenom (u v : ComplexSpace 2) :
    fderiv ℝ fsDenom u v =
      (starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1) +
      (u 0 * starRingEnd ℂ (v 0) + u 1 * starRingEnd ℂ (v 1)) := by
  let nsq : ℂ → ℂ := fun ζ => ((‖ζ‖ ^ 2 : ℝ) : ℂ)
  have hnsq : ∀ ζ : ℂ, DifferentiableAt ℝ nsq ζ := fun _ =>
    ((Complex.ofRealCLM.contDiff.comp contDiff_normSq_complex).contDiffAt (x :=
      _)).differentiableAt
      (by simp)
  let pr : Fin 2 → ComplexSpace 2 →L[ℝ] ℂ :=
    fun l => (EuclideanSpace.proj (𝕜 := ℂ) l).restrictScalars ℝ
  have hd : HasFDerivAt fsDenom
      (((fderiv ℝ nsq (u 0)).comp (pr 0)) + ((fderiv ℝ nsq (u 1)).comp (pr 1))) u := by
    have h1 := (((hnsq (u 0)).hasFDerivAt.comp u (pr 0).hasFDerivAt).const_add (1 : ℂ)).add
      ((hnsq (u 1)).hasFDerivAt.comp u (pr 1).hasFDerivAt)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      by simp [fsDenom, nsq, pr])
  rw [hd.fderiv]
  change fderiv ℝ nsq (u 0) (v 0) + fderiv ℝ nsq (u 1) (v 1) = _
  rw [fderiv_normSq_complex, fderiv_normSq_complex]; ring

private lemma fderiv_fsDenom_conn (u v : ComplexSpace 2) :
    fderiv ℝ fsDenom u v =
      fsDenom u * fsConnModel u (fun _ => v) +
      fsDenom u * starRingEnd ℂ (fsConnModel u (fun _ => v)) := by
  rw [fderiv_fsDenom]
  have hconj : starRingEnd ℂ (fsDenom u) = fsDenom u := Complex.conj_ofReal _
  simp only [fsConnModel, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, dzAlt_apply, smul_eq_mul, map_mul, map_inv₀, map_add,
    hconj, RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc,
    mul_inv_cancel₀ (fsDenom_ne_zero u), one_mul]

private def fsCurvModel : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ :=
  extDerivModel fsConnModel

private lemma contDiff_fsCurvModel : ContDiff ℝ (⊤ : ℕ∞) fsCurvModel :=
  contDiff_extDerivModel contDiff_fsConnModel

/-- Holomorphic transition invariance of the Fubini-Study curvature `2`-form `fsCurvModel`. -/
private lemma fsCurvModel_pullback (i j : Fin 3) {u : ComplexSpace 2}
    (hu : (cp2Chart i).symm u ∈ cp2Open j) :
    (fsCurvModel (cp2Trans i j u)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j) u) =
      fsCurvModel u := by
  let S : Set (ComplexSpace 2) := (cp2Chart i).symm ⁻¹' cp2Open j
  have hS : IsOpen S := isOpen_cp2TransDom i j
  let g : ComplexSpace 2 → ℂ := fun w => cp2ChartInvVec i w j
  have hg_hol : ContDiff ℂ (⊤ : ℕ∞) g := contDiff_cp2ChartInvVec i j
  have hg_ne : ∀ w ∈ S, g w ≠ 0 := fun w hw =>
    (mem_cp2Open_v3Proj j ⟨cp2ChartInvVec i w, cp2ChartInvVec_ne_zero i w⟩).mp hw
  -- Key identity: `fsDenom (cp2Trans i j w) = ‖g w‖⁻² * fsDenom w` and hence
  -- `τ^* fsConnModel = fsConnModel - g⁻¹ dg` on `S`.
  have hconn_tr : ∀ w ∈ S,
      (fsConnModel (cp2Trans i j w)).compContinuousLinearMap (fderiv ℝ (cp2Trans i j) w) =
        fsConnModel w -
          mkWedgeOneForms (fun _ => (g w)⁻¹ • (fderiv ℂ g w).restrictScalars ℝ) := by
    intro w hw
    ext v
    have hvec : ∀ k : Fin 3,
        cp2ChartInvVec j (cp2Trans i j w) k = (g w)⁻¹ * cp2ChartInvVec i w k := by
      intro k
      refine @Fin.succAboveCases 2 (fun k =>
        cp2ChartInvVec j (cp2Trans i j w) k = (g w)⁻¹ * cp2ChartInvVec i w k) j ?_ ?_ k
      · change cp2ChartInvVec j (cp2Trans i j w) j = (g w)⁻¹ * g w
        rw [inv_mul_cancel₀ (hg_ne w hw)]; exact @Fin.insertNth_apply_same 2 (fun _ =>
          ℂ) j (1 : ℂ) _
      · intro l
        have htr := cp2ChartTo_v3Proj j ⟨cp2ChartInvVec i w, cp2ChartInvVec_ne_zero i w⟩
        have h1 : cp2ChartInvVec j (cp2Trans i j w) (j.succAbove l) =
            cp2ChartTo j (v3Proj ⟨cp2ChartInvVec i w, cp2ChartInvVec_ne_zero i w⟩) l :=
          @Fin.insertNth_apply_succAbove 2 (fun _ => ℂ) j (1 : ℂ) _ l
        rw [h1, htr]; change cp2ChartInvVec i w (j.succAbove l) / g w = _; rw [div_eq_inv_mul]
    have hnorm : fsDenom w = ((‖g w‖ ^ 2 : ℝ) : ℂ) * fsDenom (cp2Trans i j w) := by
      have hsum : ∀ (idx : Fin 3) (z : ComplexSpace 2),
          (∑ k : Fin 3, cp2ChartInvVec idx z k * starRingEnd ℂ (cp2ChartInvVec idx z k)) =
            fsDenom z := by
        intro idx z
        rw [Fin.sum_univ_succAbove _ idx]
        simp only [cp2ChartInvVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Fin.sum_univ_two, fsDenom, Complex.mul_conj', ← Complex.ofReal_pow, map_one, mul_one,
            Complex.ofReal_add, Complex.ofReal_one]
        ring
      rw [← hsum i w, ← hsum j (cp2Trans i j w)]
      have hgg : g w * starRingEnd ℂ (g w) = ((‖g w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hvec k, map_mul, map_inv₀]
      have h1 : g w ≠ 0 := hg_ne w hw
      have h2 : starRingEnd ℂ (g w) ≠ 0 := (map_ne_zero _).mpr h1
      rw [← hgg]
      field_simp [h1, h2]
    have hdot : (∑ k : Fin 3, starRingEnd ℂ (cp2ChartInvVec j (cp2Trans i j w) k) *
        fderiv ℂ (fun w' => cp2ChartInvVec j (cp2Trans i j w') k) w (v 0)) =
      starRingEnd ℂ (cp2Trans i j w 0) * fderiv ℝ (cp2Trans i j) w (v 0) 0 +
      starRingEnd ℂ (cp2Trans i j w 1) * fderiv ℝ (cp2Trans i j) w (v 0) 1 := by
      rw [Fin.sum_univ_succAbove _ j]
      have h0 : (fun w' => cp2ChartInvVec j (cp2Trans i j w') j) = fun _ => (1 : ℂ) := by
        funext w'; simp [cp2ChartInvVec]
      have hl : ∀ l : Fin 2,
          fderiv ℂ (fun w' => cp2ChartInvVec j (cp2Trans i j w') (j.succAbove l)) w (v 0) =
            fderiv ℝ (cp2Trans i j) w (v 0) l := by
        intro l
        have hfn : (fun w' => cp2ChartInvVec j (cp2Trans i j w') (j.succAbove l)) =
            (EuclideanSpace.proj (𝕜 := ℂ) l) ∘ cp2Trans i j := by
          funext w'; simp [cp2ChartInvVec]
        have hd : DifferentiableAt ℂ (cp2Trans i j) w :=
          ((contDiffOn_cp2Trans_complex i j).contDiffAt (hS.mem_nhds hw)).differentiableAt
            (by simp)
        have hc := ((EuclideanSpace.proj (𝕜 := ℂ) l).hasFDerivAt.comp w hd.hasFDerivAt).fderiv
        rw [hfn, hc, ContinuousLinearMap.comp_apply, fderiv_cp2Trans_eq_complex i j hw]; rfl
      rw [h0, fderiv_const_apply]; simp only [zero_apply, mul_zero, zero_add, Fin.sum_univ_two,
        hl]; simp only [cp2ChartInvVec, Fin.insertNth_apply_succAbove]
    have hdot_rhs : (∑ k : Fin 3, starRingEnd ℂ (cp2ChartInvVec j (cp2Trans i j w) k) *
        fderiv ℂ (fun w' => cp2ChartInvVec j (cp2Trans i j w') k) w (v 0)) =
      (((‖g w‖ ^ 2 : ℝ) : ℂ))⁻¹ *
        ((starRingEnd ℂ (w 0) * v 0 0 + starRingEnd ℂ (w 1) * v 0 1) -
         fsDenom w * ((g w)⁻¹ * fderiv ℂ g w (v 0))) := by
      have hfd_k : ∀ k : Fin 3,
          fderiv ℂ (fun w' => cp2ChartInvVec j (cp2Trans i j w') k) w (v 0) =
            -(g w ^ 2)⁻¹ * fderiv ℂ g w (v 0) * cp2ChartInvVec i w k +
            (g w)⁻¹ * fderiv ℂ (fun w' => cp2ChartInvVec i w' k) w (v 0) := by
        intro k
        have hevk : (fun w' => cp2ChartInvVec j (cp2Trans i j w') k) =ᶠ[nhds w]
            fun w' => (g w')⁻¹ * cp2ChartInvVec i w' k := by
          filter_upwards [hS.mem_nhds hw] with w' hw'
          refine @Fin.succAboveCases 2 (fun k =>
            cp2ChartInvVec j (cp2Trans i j w') k = (g w')⁻¹ * cp2ChartInvVec i w' k) j ?_ ?_ k
          · change cp2ChartInvVec j (cp2Trans i j w') j = (g w')⁻¹ * g w'
            rw [inv_mul_cancel₀ (hg_ne w' hw')]; exact @Fin.insertNth_apply_same 2 (fun _ =>
              ℂ) j (1 : ℂ) _
          · intro l
            have htr := cp2ChartTo_v3Proj j ⟨cp2ChartInvVec i w', cp2ChartInvVec_ne_zero i w'⟩
            have h1 : cp2ChartInvVec j (cp2Trans i j w') (j.succAbove l) =
                cp2ChartTo j (v3Proj ⟨cp2ChartInvVec i w', cp2ChartInvVec_ne_zero i w'⟩) l :=
              @Fin.insertNth_apply_succAbove 2 (fun _ => ℂ) j (1 : ℂ) _ l
            rw [h1, htr]; change cp2ChartInvVec i w' (j.succAbove l) / g w' = _
            rw [div_eq_inv_mul]
        have hdg : HasFDerivAt g (fderiv ℂ g w) w :=
          ((hg_hol.contDiffAt (x := _)).differentiableAt (by simp)).hasFDerivAt
        have hdk : HasFDerivAt (fun w' => cp2ChartInvVec i w' k)
            (fderiv ℂ (fun w' => cp2ChartInvVec i w' k) w) w :=
          (((contDiff_cp2ChartInvVec i k).contDiffAt (x :=
            w)).differentiableAt (by simp)).hasFDerivAt
        have hinvg : HasFDerivAt (fun w' => (g w')⁻¹) (-(g w ^ 2)⁻¹ • fderiv ℂ g w) w :=
          ((hasDerivAt_inv (hg_ne w hw)).comp_hasFDerivAt w hdg).congr_fderiv
            (ContinuousLinearMap.ext fun z => by simp only [smul_apply, smul_eq_mul])
        rw [hevk.fderiv_eq]
        refine (congrArg (fun M => M (v 0)) (hinvg.mul hdk).fderiv).trans ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hsum1 : (∑ k : Fin 3, starRingEnd ℂ (cp2ChartInvVec i w k) *
          cp2ChartInvVec i w k) = fsDenom w := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [cp2ChartInvVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Fin.sum_univ_two, fsDenom, mul_comm (starRingEnd ℂ _), Complex.mul_conj',
            ← Complex.ofReal_pow, map_one, mul_one, Complex.ofReal_add, Complex.ofReal_one]
        ring
      have hsum2 : (∑ k : Fin 3, starRingEnd ℂ (cp2ChartInvVec i w k) *
          fderiv ℂ (fun w' => cp2ChartInvVec i w' k) w (v 0)) =
          starRingEnd ℂ (w 0) * v 0 0 + starRingEnd ℂ (w 1) * v 0 1 := by
        rw [Fin.sum_univ_succAbove _ i]
        have hi0 : (fun w' => cp2ChartInvVec i w' i) = fun _ => (1 : ℂ) := by
          funext w'; simp [cp2ChartInvVec]
        have hil : ∀ l : Fin 2,
            fderiv ℂ (fun w' => cp2ChartInvVec i w' (i.succAbove l)) w (v 0) = v 0 l := by
          intro l
          have hfn : (fun w' => cp2ChartInvVec i w' (i.succAbove l)) =
              EuclideanSpace.proj (𝕜 := ℂ) l := by funext w'; simp [cp2ChartInvVec]
          rw [hfn, (EuclideanSpace.proj (𝕜 := ℂ) l).fderiv]; rfl
        rw [hi0, fderiv_const_apply]; simp only [zero_apply, mul_zero, zero_add, Fin.sum_univ_two,
          hil]; simp only [cp2ChartInvVec, Fin.insertNth_apply_succAbove]
      have hgg : g w * starRingEnd ℂ (g w) = ((‖g w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have h1 : g w ≠ 0 := hg_ne w hw
      have h2 : starRingEnd ℂ (g w) ≠ 0 := (map_ne_zero _).mpr h1
      have hterm : ∀ k : Fin 3,
          starRingEnd ℂ (cp2ChartInvVec j (cp2Trans i j w) k) *
            fderiv ℂ (fun w' => cp2ChartInvVec j (cp2Trans i j w') k) w (v 0) =
          (((‖g w‖ ^ 2 : ℝ) : ℂ))⁻¹ *
            (starRingEnd ℂ (cp2ChartInvVec i w k) *
               fderiv ℂ (fun w' => cp2ChartInvVec i w' k) w (v 0) -
             ((g w)⁻¹ * fderiv ℂ g w (v 0)) *
               (starRingEnd ℂ (cp2ChartInvVec i w k) * cp2ChartInvVec i w k)) := by
        intro k
        rw [hvec k, hfd_k k, map_mul, map_inv₀, ← hgg]
        field_simp [h1, h2]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum1, hsum2]
      ring
    have hgn2 : ((‖g w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_ne w hw)))
    have hfs1 := fsDenom_ne_zero w
    have hfs2 := fsDenom_ne_zero (cp2Trans i j w)
    have hcomb := hdot.symm.trans hdot_rhs
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sub_apply, fsConnModel, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, dzAlt_apply, smul_eq_mul]
    have hmk : mkWedgeOneForms (fun _ : Fin 1 => (g w)⁻¹ • (fderiv ℂ g w).restrictScalars ℝ) v =
        (g w)⁻¹ * fderiv ℂ g w (v 0) := by
      rw [mkWedgeOneForms_apply, perm_fin_one_univ, Finset.sum_singleton]; simp
    rw [hmk]
    change (fsDenom (cp2Trans i j w))⁻¹ *
        (starRingEnd ℂ (cp2Trans i j w 0) * (fderiv ℝ (cp2Trans i j) w (v 0)) 0 +
         starRingEnd ℂ (cp2Trans i j w 1) * (fderiv ℝ (cp2Trans i j) w (v 0)) 1) =
      (fsDenom w)⁻¹ * (starRingEnd ℂ (w 0) * (v 0) 0 + starRingEnd ℂ (w 1) * (v 0) 1) -
        (g w)⁻¹ * fderiv ℂ g w (v 0)
    rw [hcomb, hnorm]; field_simp [hgn2, hfs1]
  -- Take exterior derivative of `hconn_tr` at `u`; `d(g⁻¹ dg) = 0` since `g` is holomorphic
  let dlog : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 1]→L[ℝ] ℂ :=
    fun w => mkWedgeOneForms (fun _ => (g w)⁻¹ • (fderiv ℂ g w).restrictScalars ℝ)
  have hpb := extDerivModel_pullback hS isOpen_univ (contDiffOn_cp2Trans_real i j)
    (fun _ _ => Set.mem_univ _) contDiff_fsConnModel.contDiffOn hu
  change (extDerivModel fsConnModel (cp2Trans i j u)).compContinuousLinearMap _ = _
  rw [← hpb]
  have hev : (fun w => (fsConnModel (cp2Trans i j w)).compContinuousLinearMap
      (fderiv ℝ (cp2Trans i j) w)) =ᶠ[nhds u] fun w => fsConnModel w - dlog w := by
    filter_upwards [hS.mem_nhds hu] with w hw
    exact hconn_tr w hw
  have hdlog_closed : extDerivModel dlog u = 0 := by
    -- `g` is holomorphic (`ContDiff ℂ ⊤`), in fact affine-linear on `ComplexSpace 2`,
    -- so `fderiv ℂ g` is constant!
    have hdg_const : ∃ L : ComplexSpace 2 →L[ℂ] ℂ, ∀ w, fderiv ℂ g w = L := by
      refine @Fin.succAboveCases 2 (fun k => ∃ L : ComplexSpace 2 →L[ℂ] ℂ, ∀ w, fderiv ℂ (fun w' =>
        cp2ChartInvVec i w' k) w = L) i ?_ ?_ j
      · refine ⟨0, fun w => ?_⟩
        have hc : (fun w' : ComplexSpace 2 => cp2ChartInvVec i w' i) = fun _ => (1 : ℂ) :=
          funext fun w' => @Fin.insertNth_apply_same 2 (fun _ => ℂ) i (1 : ℂ) (fun l => w' l)
        rw [hc]; exact fderiv_const_apply (1 : ℂ)
      · intro l
        refine ⟨EuclideanSpace.proj (𝕜 := ℂ) l, fun w => ?_⟩
        have hc : (fun w' : ComplexSpace 2 => cp2ChartInvVec i w' (i.succAbove l)) =
          EuclideanSpace.proj (𝕜 := ℂ) l :=
          funext fun w' => @Fin.insertNth_apply_succAbove 2 (fun _ => ℂ) i (1 : ℂ) (fun r =>
            w' r) l
        rw [hc]; exact (EuclideanSpace.proj (𝕜 := ℂ) l).fderiv
    obtain ⟨L, hL⟩ := hdg_const
    have hdlog_eq : dlog = fun w => (g w)⁻¹ • mkWedgeOneForms (fun _ => L.restrictScalars ℝ) := by
      funext w; ext v
      simp only [dlog, ContinuousAlternatingMap.smul_apply, mkWedgeOneForms_apply,
        perm_fin_one_univ, Finset.sum_singleton, hL]; simp
    have hg_diff : HasFDerivAt g (L.restrictScalars ℝ) u :=
      (((hg_hol.contDiffAt (x := u)).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ) |>
        fun h => by rwa [hL u] at h
    have hinv : HasFDerivAt (fun w => (g w)⁻¹) (-(g u ^ 2)⁻¹ • L.restrictScalars ℝ) u := by
      have h0 := (hasDerivAt_inv (hg_ne u hu)).comp_hasFDerivAt u hg_diff
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun z => by
        simp only [smul_apply, smul_eq_mul])
    let ωL := mkWedgeOneForms (fun _ : Fin 1 => L.restrictScalars ℝ)
    have hdlog_diff : DifferentiableAt ℝ dlog u := by
      rw [hdlog_eq]
      exact hinv.differentiableAt.smul_const ωL
    ext v
    rw [extDerivModel_apply, Fin.sum_univ_two, fderiv_altForm_apply hdlog_diff,
      fderiv_altForm_apply hdlog_diff]
    have hval : ∀ a b : ComplexSpace 2,
        fderiv ℝ (fun w => dlog w (fun _ => b)) u a =
          -(g u ^ 2)⁻¹ * L a * L b := by
      intro a b
      have hfn : (fun w => dlog w (fun _ => b)) = fun w => (g w)⁻¹ * L b := by
        funext w
        rw [hdlog_eq, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          mkWedgeOneForms_apply, perm_fin_one_univ, Finset.sum_singleton]
        simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
          Finset.univ_unique, Finset.prod_singleton, ContinuousLinearMap.coe_restrictScalars']
      rw [hfn, (hinv.mul_const (L b)).fderiv]; simp only [smul_apply,
        ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]; ring
    have hr0 : (fun w => dlog w (Fin.removeNth 0 v)) = fun w => dlog w (fun _ => v 1) :=
      funext fun w => congrArg (dlog w) (funext fun r => by rw [Subsingleton.elim r 0]; rfl)
    have hr1 : (fun w => dlog w (Fin.removeNth 1 v)) = fun w => dlog w (fun _ => v 0) :=
      funext fun w => congrArg (dlog w) (funext fun r => by rw [Subsingleton.elim r 0]; rfl)
    rw [hr0, hr1, hval (v 0) (v 1), hval (v 1) (v 0)]
    have hz0 : (0 : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ) v = 0 := rfl
    rw [hz0]; norm_num; ring
  have hdlog_diff : DifferentiableAt ℝ dlog u := by
    have h1 : DifferentiableAt ℝ fsConnModel u :=
      (contDiff_fsConnModel.contDiffAt (x := u)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun w => fsConnModel w - dlog w) u :=
      ((contDiffOn_pullbackAltForm hS (contDiffOn_cp2Trans_real i j) (fun _ _ => Set.mem_univ _)
        contDiff_fsConnModel.contDiffOn).contDiffAt (hS.mem_nhds hu)).differentiableAt
          (by simp) |>.congr_of_eventuallyEq hev.symm
    have : dlog = fun w => fsConnModel w - (fsConnModel w - dlog w) := by funext w; abel
    rw [this]; exact h1.sub h2
  ext v
  have hfs_sub : fderiv ℝ (fun w => fsConnModel w - dlog w) u =
    fderiv ℝ fsConnModel u - fderiv ℝ dlog u :=
    ((contDiff_fsConnModel.contDiffAt (x :=
      u)).differentiableAt (by simp) |>.hasFDerivAt.sub hdlog_diff.hasFDerivAt).fderiv
  simp only [extDerivModel, hev.fderiv_eq, hfs_sub]
  have hsub : ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ fsConnModel u -
    fderiv ℝ dlog u) v =
      extDerivModel fsConnModel u v - extDerivModel dlog u v := by
    simp only [extDerivModel, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      sub_apply, ContinuousAlternatingMap.sub_apply, smul_sub,
      Finset.sum_sub_distrib]
  have h0v : (extDerivModel dlog u) v = 0 := by rw [hdlog_closed]; rfl
  exact hsub.trans (by rw [h0v, sub_zero]; rfl)

/-- Global smooth closed Fubini-Study curvature `2`-form `η_FS` on `ℂP²`. -/
private def etaFSForm : SmoothForm 2 CP2 2 :=
  mkSmoothFormOn Set.univ (fun _ => fsCurvModel)
    (fun _ => contDiff_fsCurvModel.contDiffOn)
    (fun i j _ _ huj => (fsCurvModel_pullback i j huj).symm)

private lemma pullFormToModel_etaFSForm (j : Fin 3) (u : ComplexSpace 2) :
    pullFormToModel 2 CP2 (cp2Chart j) etaFSForm.toFun u = fsCurvModel u :=
  pullFormToModel_mkSmoothFormOn _ _ _ _ j (Set.mem_univ _)

private lemma etaFSForm_isClosed : etaFSForm.IsClosed := by
  rintro _ ⟨j, rfl⟩ u _ v
  have heq : pullFormToModel 2 CP2 (cp2Chart j) etaFSForm.toFun = fsCurvModel :=
    funext (pullFormToModel_etaFSForm j)
  rw [heq, ← extDerivModel_apply]
  have h0 := extDerivModel_extDerivModel isOpen_univ contDiff_fsConnModel.contDiffOn
    (Set.mem_univ u)
  change extDerivModel (extDerivModel fsConnModel) u v = 0
  rw [h0]; rfl

/-- Wedge square `η ∧ η` as a `ContinuousAlternatingMap` of degree `4` on `ComplexSpace 2`. -/
private def wedgeSqAlt (η : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ) :
    ComplexSpace 2 [⋀^Fin 4]→L[ℝ] ℂ :=
  (wedgeTwoForms 2 (fun _ => η) (stdComplexFrame 2)) • basisAltForm id

private lemma wedgeSqAlt_apply (η : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ)
    (v : Fin 4 → ComplexSpace 2) :
    wedgeSqAlt η v = wedgeTwoForms 2 (fun _ => η) v := by
  let S2 := Finset.univ.filter (fun f : Fin 2 → Fin 4 => StrictMono f)
  let W : ComplexSpace 2 [⋀^Fin 4]→L[ℝ] ℂ :=
    ∑ f ∈ S2, ∑ g ∈ S2,
      (η (fun r => stdComplexFrame 2 (f r)) * η (fun r => stdComplexFrame 2 (g r))) •
        mkWedgeOneForms (Fin.addCases
          (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
          (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j))))
  suffices hW : ∀ w : Fin 4 → ComplexSpace 2, W w = wedgeTwoForms 2 (fun _ => η) w by
    rw [← hW v]
    have h4 := altForm_four_apply W v
    have hbas : basisAltForm (id : Fin 4 → Fin 4) v =
        ((Matrix.det (fun r s : Fin 4 => complexToReal 2 (v s) r) : ℝ) : ℂ) := by
      have hb := altForm_four_apply (basisAltForm (id : Fin 4 → Fin 4)) v
      have h1 : basisAltForm (id : Fin 4 → Fin 4) (stdComplexFrame 2) = 1 := by
        simpa using basisAltForm_on_frame (strictMono_id : StrictMono (id : Fin 4 →
          Fin 4)) strictMono_id
      rw [h1, one_mul] at hb; exact hb
    rw [h4, hW (stdComplexFrame 2), ← hbas]; rfl
  intro v
  have hη : ∀ a b : ComplexSpace 2, η ![a, b] =
      ∑ f ∈ S2, η (fun r => stdComplexFrame 2 (f r)) *
        (((complexToReal 2 a (f 0) : ℝ) : ℂ) * ((complexToReal 2 b (f 1) : ℝ) : ℂ) -
         ((complexToReal 2 b (f 0) : ℝ) : ℂ) * ((complexToReal 2 a (f 1) : ℝ) : ℂ)) := by
    intro a b
    have h1 := congrArg (fun A : ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℂ => A ![a, b])
      (altForm_eq_sum_basis η)
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    rw [basisAltForm, mkWedgeOneForms_apply, perm_fin_two_univ,
      Finset.sum_pair (fun h => absurd (congrArg (· (0 : Fin 2)) h) (by norm_num))]
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
      Equiv.Perm.sign_swap (by norm_num)
    have h01 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
    have h10 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
    simp only [Fin.prod_univ_two, Equiv.Perm.sign_one, hs, Equiv.Perm.coe_one, id_eq,
      h01, h10, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, realCoordCLM_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hsum4 : wedgeTwoForms 2 (fun _ => η) v =
      (((4 : ℕ) : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (η ![v (σ 0), v (σ 1)] * η ![v (σ 2), v (σ 3)]) := by
    unfold wedgeTwoForms
    have hf4 : (((2 * (2 * 1).factorial : ℕ) : ℂ))⁻¹ = (((4 : ℕ) : ℂ))⁻¹ := by norm_num
    rw [hf4]; congr 1
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [wedgeTwoForms_one]
      congr 2 <;> congr 1 <;> funext r <;> fin_cases r <;> rfl
  have h4 : ∀ f g : Fin 2 → Fin 4,
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((complexToReal 2 (v (σ 0)) (f 0) : ℝ) : ℂ) *
          ((complexToReal 2 (v (σ 1)) (f 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 1)) (f 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 0)) (f 1) : ℝ) : ℂ)) *
         (((complexToReal 2 (v (σ 2)) (g 0) : ℝ) : ℂ) *
           ((complexToReal 2 (v (σ 3)) (g 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 3)) (g 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 2)) (g 1) : ℝ) : ℂ)))) =
      4 * ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ r : Fin 4, (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ)
          (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
          (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j))) r) (v (σ r))) := by
    intro f g
    let A : Equiv.Perm (Fin 4) → ℂ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((((complexToReal 2 (v (σ 0)) (f 0) : ℝ) : ℂ) *
        ((complexToReal 2 (v (σ 1)) (f 1) : ℝ) : ℂ)) *
       (((complexToReal 2 (v (σ 2)) (g 0) : ℝ) : ℂ) * ((complexToReal 2 (v (σ 3)) (g 1) : ℝ) : ℂ)))
    have hpr : ∀ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ r : Fin 4, (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ)
          (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
          (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j))) r) (v (σ r))) = A σ := by
      intro σ; rw [Fin.prod_univ_four]
      have ha0 : ∀ (P : Fin 2 → ComplexSpace 2 →L[ℝ] ℂ) (Q : Fin 2 → ComplexSpace 2 →L[ℝ] ℂ),
          (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ) P Q 0 =
            P 0) ∧
          (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ) P Q 1 =
            P 1) ∧
          (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ) P Q 2 =
            Q 0) ∧
          (Fin.addCases (m := 2) (n := 2) (motive := fun _ => ComplexSpace 2 →L[ℝ] ℂ) P Q 3 =
            Q 1) := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
      rcases ha0 (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
        (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j))) with ⟨e0, e1, e2, e3⟩
      simp only [e0, e1, e2, e3, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        realCoordCLM_apply, A]
      ring
    simp_rw [hpr]
    have hs1 : (∑ σ : Equiv.Perm (Fin 4), A (σ * Equiv.swap 0 1)) = ∑ σ, A σ :=
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ (fun _ => rfl)
    have hs2 : (∑ σ : Equiv.Perm (Fin 4), A (σ * Equiv.swap 2 3)) = ∑ σ, A σ :=
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (2 : Fin 4) 3)) _ _ (fun _ => rfl)
    have hs3 : (∑ σ : Equiv.Perm (Fin 4), A (σ * (Equiv.swap 0 1 * Equiv.swap 2 3))) = ∑ σ, A σ :=
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1 *
        Equiv.swap (2 : Fin 4) 3)) _ _ (fun _ => rfl)
    have hdec : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((complexToReal 2 (v (σ 0)) (f 0) : ℝ) : ℂ) *
          ((complexToReal 2 (v (σ 1)) (f 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 1)) (f 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 0)) (f 1) : ℝ) : ℂ)) *
         (((complexToReal 2 (v (σ 2)) (g 0) : ℝ) : ℂ) *
           ((complexToReal 2 (v (σ 3)) (g 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 3)) (g 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 2)) (g 1) : ℝ) : ℂ)))) =
      (∑ σ, A σ) + (∑ σ, A (σ * Equiv.swap 0 1)) + (∑ σ, A (σ * Equiv.swap 2 3)) +
        (∑ σ, A (σ * (Equiv.swap 0 1 * Equiv.swap 2 3))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hq1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
        Equiv.Perm.sign_swap (by norm_num)
      have hq2 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 :=
        Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num))
      have hq12 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1 := by
        rw [map_mul, hq1, hq2]; rfl
      have hs_1 : Equiv.Perm.sign (σ * Equiv.swap 0 1) = -Equiv.Perm.sign σ :=
        by rw [map_mul, hq1, mul_neg, mul_one]
      have hs_2 : Equiv.Perm.sign (σ * Equiv.swap 2 3) = -Equiv.Perm.sign σ :=
        by rw [map_mul, hq2, mul_neg, mul_one]
      have hs_3 : Equiv.Perm.sign (σ * (Equiv.swap 0 1 * Equiv.swap 2 3)) = Equiv.Perm.sign σ :=
        by rw [map_mul, hq12, mul_one]
      simp only [A, hs_1, hs_2, hs_3]
      let q12 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
      have hsw12 : ∀ k : Fin 4, q12 k = ![1, 0, 3, 2] k := by
        intro k; fin_cases k <;> rfl
      have hsw1 : ∀ k : Fin 4, Equiv.swap (0 : Fin 4) 1 k = ![1, 0, 2, 3] k := by
        intro k
        fin_cases k <;> rfl
      have hsw2 : ∀ k : Fin 4, Equiv.swap (2 : Fin 4) 3 k = ![0, 1, 3, 2] k := by
        intro k
        fin_cases k <;> rfl
      simp only [show Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 = q12 from rfl,
        Equiv.Perm.mul_apply, hsw12, hsw1, hsw2, Units.val_neg, Int.cast_neg]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdec, hs1, hs2, hs3]; ring
  rw [hsum4]
  have hexp_sum : (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (η ![v (σ 0), v (σ 1)] * η ![v (σ 2), v (σ 3)])) =
    ∑ f ∈ S2, ∑ g ∈ S2, (η (fun r => stdComplexFrame 2 (f r)) * η (fun r =>
      stdComplexFrame 2 (g r))) *
      (4 * mkWedgeOneForms (Fin.addCases
        (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
        (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j)))) v) := by
    trans ∑ f ∈ S2, ∑ g ∈ S2,
      (η (fun r => stdComplexFrame 2 (f r)) * η (fun r => stdComplexFrame 2 (g r))) *
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((complexToReal 2 (v (σ 0)) (f 0) : ℝ) : ℂ) *
          ((complexToReal 2 (v (σ 1)) (f 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 1)) (f 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 0)) (f 1) : ℝ) : ℂ)) *
         (((complexToReal 2 (v (σ 2)) (g 0) : ℝ) : ℂ) *
           ((complexToReal 2 (v (σ 3)) (g 1) : ℝ) : ℂ) -
          ((complexToReal 2 (v (σ 3)) (g 0) : ℝ) : ℂ) *
            ((complexToReal 2 (v (σ 2)) (g 1) : ℝ) : ℂ)))
    · simp_rw [hη, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun σ _ => by ring
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      rw [mkWedgeOneForms_apply, h4 f g]
  rw [hexp_sum]
  simp only [W, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  set Mv : ℂ := mkWedgeOneForms (Fin.addCases
    (fun i : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (f i)))
    (fun j : Fin 2 => Complex.ofRealCLM.comp (realCoordCLM (g j)))) v
  set cf : ℂ := η (fun r => stdComplexFrame 2 (f r))
  set cg : ℂ := η (fun r => stdComplexFrame 2 (g r))
  calc (cf * cg) * Mv = (((4 : ℕ) : ℂ))⁻¹ * ((cf * cg) * (4 * Mv)) := by norm_num; ring

/-- Scalar multiple of a global smooth form on `ℂP²`. -/
private def smulSmoothForm {m : ℕ} (c : ℂ) (ω : SmoothForm 2 CP2 m) : SmoothForm 2 CP2 m where
  toFun p := c • ω.toFun p
  smooth_on e he := by
    have heq : pullFormToModel 2 CP2 e (fun p => c • ω.toFun p) =
        fun u => c • pullFormToModel 2 CP2 e ω.toFun u := by
      funext u; ext v; rfl
    rw [heq]
    exact (contDiffOn_const (c := c)).smul (ω.smooth_on e he)

private lemma smulSmoothForm_isClosed {m : ℕ} (c : ℂ) {ω : SmoothForm 2 CP2 m}
    (hω : ω.IsClosed) : (smulSmoothForm c ω).IsClosed := by
  rintro e he u hu v
  have heq : pullFormToModel 2 CP2 e (smulSmoothForm c ω).toFun =
      fun w => c • pullFormToModel 2 CP2 e ω.toFun w := by funext w; ext a; rfl
  have hdiff : DifferentiableAt ℝ (pullFormToModel 2 CP2 e ω.toFun) u := by
    obtain ⟨j, rfl⟩ := he
    exact ((ω.smooth_on (cp2Chart j) ⟨j, rfl⟩).contDiffAt
      (by
        rw [cp2Chart_dom_eq, Set.preimage_univ]
        exact Filter.univ_mem)).differentiableAt (by simp)
  have hstep : ∀ j : Fin (m + 1),
    (fderiv ℝ (pullFormToModel 2 CP2 e (smulSmoothForm c ω).toFun) u (v j))
      (Fin.removeNth j v) = c *
        (fderiv ℝ (pullFormToModel 2 CP2 e ω.toFun) u (v j)) (Fin.removeNth j v) := by
    intro j; have hcs : fderiv ℝ (fun w => c • pullFormToModel 2 CP2 e ω.toFun w) u =
      c • fderiv ℝ (pullFormToModel 2 CP2 e ω.toFun) u := (hdiff.hasFDerivAt.const_smul c).fderiv
    rw [heq, hcs]; rfl
  simp_rw [hstep]
  have hmul : (∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
      (c * (fderiv ℝ (pullFormToModel 2 CP2 e ω.toFun) u (v j)) (Fin.removeNth j v))) =
    c * ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
      (fderiv ℝ (pullFormToModel 2 CP2 e ω.toFun) u (v j)) (Fin.removeNth j v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, hω e he u hu v, mul_zero]

/-- Global smooth closed `4`-form `η_FS ∧ η_FS` on `ℂP²`. -/
private lemma contDiff_fsCurvSq : ContDiff ℝ (⊤ : ℕ∞) (fun u => wedgeSqAlt (fsCurvModel u)) := by
  rw [contDiff_altForm_iff]
  intro v
  have hfn : (fun u => wedgeSqAlt (fsCurvModel u) v) = fun u =>
      2 * (fsCurvModel u ![v 0, v 1] * fsCurvModel u ![v 2, v 3] -
           fsCurvModel u ![v 0, v 2] * fsCurvModel u ![v 1, v 3] +
           fsCurvModel u ![v 0, v 3] * fsCurvModel u ![v 1, v 2]) :=
    funext fun u => (wedgeSqAlt_apply (fsCurvModel u) v).trans
      (wedgeTwoForms_two_same (fsCurvModel u) v)
  rw [hfn]
  have h : ∀ a b : ComplexSpace 2, ContDiff ℝ (⊤ : ℕ∞) (fun u => fsCurvModel u ![a, b]) :=
    fun a b => (altFormEvalCLM ![a, b]).contDiff.comp contDiff_fsCurvModel
  exact contDiff_const.mul (((h (v 0) (v 1)).mul (h (v 2) (v 3)) |>.sub
    ((h (v 0) (v 2)).mul (h (v 1) (v 3)))).add ((h (v 0) (v 3)).mul (h (v 1) (v 2))))

private lemma fsCurvSq_compat (i j : Fin 3) (u : ComplexSpace 2)
    (huj : (cp2Chart i).symm u ∈ cp2Open j) :
    wedgeSqAlt (fsCurvModel u) =
      (wedgeSqAlt (fsCurvModel (cp2Trans i j u))).compContinuousLinearMap
        (fderiv ℝ (cp2Trans i j) u) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change wedgeSqAlt (fsCurvModel u) v =
    wedgeSqAlt (fsCurvModel (cp2Trans i j u)) (fun k => fderiv ℝ (cp2Trans i j) u (v k))
  have h1 := wedgeSqAlt_apply (fsCurvModel u) v
  have h2 := wedgeSqAlt_apply (fsCurvModel (cp2Trans i j u))
    (fun k => fderiv ℝ (cp2Trans i j) u (v k))
  have h3 := wedgeTwoForms_two_pullback (fsCurvModel (cp2Trans i j u))
    (fderiv ℝ (cp2Trans i j) u) v
  rw [fsCurvModel_pullback i j huj] at h3
  rw [h1, h2, ← h3]

private def etaFS2Form : SmoothForm 2 CP2 4 :=
  mkSmoothFormOn Set.univ (fun _ u => wedgeSqAlt (fsCurvModel u))
    (fun _ => contDiff_fsCurvSq.contDiffOn)
    (fun i j u _ huj => fsCurvSq_compat i j u huj)

private lemma topForm_isClosed (ω : SmoothForm 2 CP2 4) : ω.IsClosed := by
  rintro _ ⟨j, rfl⟩ u _ v
  rw [← extDerivModel_apply]
  rw [altForm_five_eq_zero (extDerivModel (pullFormToModel 2 CP2 (cp2Chart j) ω.toFun) u)]
  rfl

/-- Total Chern-Weil form sequence `c(S) = c(𝒪(-1) ⊕ 𝒪(-1)) = 1 + c₁ + c₂` on `ℂP²`. -/
private def chernS : ∀ d : ℕ, SmoothForm 2 CP2 (2 * d)
  | 0 => oneForm
  | 1 => smulSmoothForm (Complex.I / (Real.pi : ℂ)) etaFSForm
  | 2 => smulSmoothForm ((Complex.I / (2 * (Real.pi : ℂ))) ^ 2) etaFS2Form
  | d + 3 => zeroFormOn Set.univ (2 * (d + 3))

private lemma chernS_isClosed {d : ℕ} (hd : d ≤ 2) : (chernS d).IsClosed := by
  match d with
  | 0 => exact oneForm_isClosed
  | 1 => exact smulSmoothForm_isClosed _ etaFSForm_isClosed
  | 2 => exact topForm_isClosed (chernS 2)

private lemma isChernWeilFormOn_bundleF0 {d : ℕ} (hd : d ≤ 2) :
    IsChernWeilFormOn bundleF0 metricF0 d (chernS d) := by
  rintro _ ⟨j₀, rfl⟩
  let θdiag := mkLocalForm j₀ fsConnModel contDiff_fsConnModel
  let Θdiag := mkLocalForm j₀ fsCurvModel contDiff_fsCurvModel
  let θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 1 :=
    fun b a => if b = a then θdiag else zeroFormOn (cp2Open j₀) 1
  let Θ : Fin 2 → Fin 2 → SmoothFormOn 2 CP2 (cp2Open j₀) 2 :=
    fun b a => if b = a then Θdiag else zeroFormOn (cp2Open j₀) 2
  have hΘdiag_eq : ∀ x ∈ cp2Open j₀, Θdiag.toFun x = etaFSForm.toFun x := by
    intro x hx
    let k := cp2ChartIdx x
    have hxk : (cp2Chart k).symm (cp2Chart k x) = x :=
      cp2Chart_left_inv k (mem_cp2Open_chartIdx x)
    have hu : (cp2Chart k).symm (cp2Chart k x) ∈ cp2Open j₀ := by rwa [hxk]
    rw [← pullFormToModel_chartIdx Θdiag.toFun x,
      ← pullFormToModel_chartIdx etaFSForm.toFun x,
      pullFormToModel_mkLocalForm j₀ _ _ k hu,
      pullFormToModel_etaFSForm k (cp2Chart k x),
      fsCurvModel_pullback k j₀ hu]
  refine ⟨θ, Θ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro b a
    by_cases hba : b = a
    · simp only [θ, hba, ↓reduceIte]
      exact isBidegree_mkLocalForm_one_zero j₀
        (fun u => (fsDenom u)⁻¹ •
          (starRingEnd ℂ (u 0) • EuclideanSpace.proj (𝕜 := ℂ) 0 +
           starRingEnd ℂ (u 1) • EuclideanSpace.proj (𝕜 := ℂ) 1))
        fsConnModel contDiff_fsConnModel
        (fun u v => by simp [fsConnModel, dzAlt_apply])
    · simp only [θ, hba, ↓reduceIte]
      exact zeroFormOn_isBidegree _ 1 0 1 rfl
  · rintro b a _ ⟨i, rfl⟩ u hu v
    rw [cp2Chart_dom_eq] at hu
    have hev : (fun u' : ComplexSpace 2 =>
        tautPairInner ((cp2Chart i).symm u')
          ((tautFrame j₀).frame ((cp2Chart i).symm u') a)
          ((tautFrame j₀).frame ((cp2Chart i).symm u') b)) =ᶠ[nhds u]
        fun u' => if a = b then fsDenom (cp2Trans i j₀ u') else 0 := by
      filter_upwards [(isOpen_cp2TransDom i j₀).mem_nhds hu] with w hw
      have h1 := tautPairInner_tautFrame_chartInv j₀ (cp2Trans i j₀ w) a b
      have hl : cp2ChartInv j₀ (cp2Trans i j₀ w) = (cp2Chart i).symm w := cp2Chart_left_inv j₀ hw
      rw [hl] at h1; exact h1
    have hgu : ∀ p q : Fin 2,
        tautPairInner ((cp2Chart i).symm u)
          ((tautFrame j₀).frame ((cp2Chart i).symm u) p)
          ((tautFrame j₀).frame ((cp2Chart i).symm u) q) =
        if p = q then fsDenom (cp2Trans i j₀ u) else 0 := fun p q => by
      have h1 := tautPairInner_tautFrame_chartInv j₀ (cp2Trans i j₀ u) p q
      have hl : cp2ChartInv j₀ (cp2Trans i j₀ u) = (cp2Chart i).symm u := cp2Chart_left_inv j₀ hu
      rw [hl] at h1; exact h1
    change fderiv ℝ (fun u' => tautPairInner _ _ _) u v = _
    rw [hev.fderiv_eq]
    simp_rw [metricF0, hgu]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hG : DifferentiableAt ℝ fsDenom (cp2Trans i j₀ u) :=
        ((Complex.ofRealCLM.contDiff.comp contDiff_fsDenom).contDiffAt (x := _)).differentiableAt
          (by simp)
      have hτ : DifferentiableAt ℝ (cp2Trans i j₀) u :=
        ((contDiffOn_cp2Trans_real i j₀).contDiffAt
          ((isOpen_cp2TransDom i j₀).mem_nhds hu)).differentiableAt (by simp)
      change fderiv ℝ (fsDenom ∘ cp2Trans i j₀) u v = _
      rw [fderiv_comp u hG hτ, ContinuousLinearMap.comp_apply,
        fderiv_fsDenom_conn (cp2Trans i j₀ u) (fderiv ℝ (cp2Trans i j₀) u v)]
      have hpθ := pullFormToModel_mkLocalForm j₀ fsConnModel contDiff_fsConnModel i hu
      rw [Finset.sum_eq_single a (fun c _ hc => by
        rw [if_neg hc, zero_mul]) (fun h => absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single a (fun c _ hc => by
            rw [if_neg (Ne.symm hc), zero_mul]) (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, θ, θdiag]; rw [hpθ]; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp only [if_neg hab]
      rw [fderiv_const_apply 0, zero_apply]
      have hs1 : (∑ c : Fin 2, (if c = b then fsDenom (cp2Trans i j₀ u) else 0) *
          pullFormToModel 2 CP2 (cp2Chart i) (θ c a).toFun u (fun _ => v)) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          by_cases hcb : c = b
          · subst hcb; simp only [↓reduceIte, θ, if_neg hba]; exact mul_zero _
          · simp [hcb]
      have hs2 : (∑ c : Fin 2, (if a = c then fsDenom (cp2Trans i j₀ u) else 0) *
          starRingEnd ℂ (pullFormToModel 2 CP2 (cp2Chart i) (θ c b).toFun u (fun _ => v))) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          by_cases hac : a = c
          · subst hac; simp only [↓reduceIte, θ, if_neg hab]
            change _ * starRingEnd ℂ (0 : ℂ) = 0; simp
          · simp [hac]
      rw [hs1, hs2, add_zero]
  · intro b a
    by_cases hba : b = a
    · subst hba
      simp only [θ, Θ, ↓reduceIte]
      refine ⟨Θdiag, isExteriorDerivOn_mkLocalForm j₀ _ _, fun x _ v => ?_⟩
      have hw : ∀ c : Fin 2, wedgeEval ((if b = c then θdiag else zeroFormOn _ 1).toFun x)
          ((if c = b then θdiag else zeroFormOn _ 1).toFun x) v = 0 := by
        intro c
        by_cases hbc : b = c
        · subst hbc; simp [wedgeEval_one_self]
        · simp [hbc, zeroFormOn, wedgeEval]
      simp [hw]
    · simp only [θ, Θ, hba, ↓reduceIte]
      refine ⟨zeroFormOn (cp2Open j₀) 2, isExteriorDerivOn_zero _ 1, fun x _ v => ?_⟩
      have hw : ∀ c : Fin 2, wedgeEval ((if b = c then θdiag else zeroFormOn _ 1).toFun x)
          ((if c = a then θdiag else zeroFormOn _ 1).toFun x) v = 0 := by
        intro c
        by_cases hbc : b = c
        · subst hbc; simp [hba, zeroFormOn, wedgeEval]
        · simp [hbc, zeroFormOn, wedgeEval]
      simp [hw]
  · intro x hx v
    match d with
    | 0 =>
      have hfil : Finset.univ.filter (fun f : Fin 0 → Fin 2 => StrictMono f) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ a => Fin.elim0 a⟩
      have hp0 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      change (1 : ℂ) = _
      rw [hfil, Finset.sum_singleton, hp0, Finset.sum_singleton]
      simp only [pow_zero, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, wedgeTwoForms,
        mul_one]
    | 1 =>
      have hfil : Finset.univ.filter (fun f : Fin 1 → Fin 2 => StrictMono f) =
          {fun _ => 0, fun _ => 1} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun _ => ?_, fun _ a b hab => absurd (show a.1 < b.1 from hab) (by omega)⟩
        by_cases h0 : f 0 = 0
        · left; funext i; rw [Subsingleton.elim i 0, h0]
        · right; funext i; rw [Subsingleton.elim i 0]
          exact Fin.ext (by have := (f 0).2; have := Fin.val_ne_of_ne h0; omega)
      have hne : (fun _ : Fin 1 => (0 : Fin 2)) ≠ (fun _ => 1) :=
        fun h => absurd (congrFun h 0) (by norm_num)
      rw [hfil, Finset.sum_pair hne]
      have hsp : ∀ f : Fin 1 → Fin 2, (∑ σ : Equiv.Perm (Fin 1),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * wedgeTwoForms 1 (fun j =>
          (Θ (f j) (f (σ j))).toFun x) v) = (Θ (f 0) (f 0)).toFun x v :=
            fun f => by
              rw [perm_fin_one_univ, Finset.sum_singleton, Equiv.Perm.sign_one]
              simp only [Units.val_one, Int.cast_one, one_mul]; exact wedgeTwoForms_one _ v
      rw [hsp (fun _ => 0), hsp (fun _ => 1)]
      simp only [pow_one, Θ, ↓reduceIte, hΘdiag_eq x hx]
      change (Complex.I / (Real.pi : ℂ)) * etaFSForm.toFun x v = _
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]; ring
    | 2 =>
      have hfil : Finset.univ.filter (fun f : Fin 2 → Fin 2 => StrictMono f) = {id} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hf => ?_, fun h => h ▸ strictMono_id⟩
        have hlt : (f 0).1 < (f 1).1 := hf (by norm_num)
        have h0lt := (f 0).2; have h1lt := (f 1).2
        have h00 : f 0 = 0 := Fin.ext (by omega)
        have h11 : f 1 = 1 := Fin.ext (by omega)
        funext r; fin_cases r
        · exact h00
        · exact h11
      have hperm := perm_fin_two_univ
      have hpne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 :=
        fun h => absurd (congrArg (· (0 : Fin 2)) h) (by norm_num)
      rw [hfil, Finset.sum_singleton, hperm, Finset.sum_pair hpne]
      have hswap0 : wedgeTwoForms 2 (fun j : Fin 2 => (Θ j (Equiv.swap 0 1 j)).toFun x) v = 0 := by
        have h01 : (Θ 0 (Equiv.swap 0 1 0)).toFun x = 0 := by simp [Θ, zeroFormOn]
        unfold wedgeTwoForms
        suffices ∀ σ' : Equiv.Perm (Fin 4), wedgeTwoForms 1 (fun i : Fin 1 =>
          (Θ i.castSucc (Equiv.swap 0 1 i.castSucc)).toFun x)
            (fun i => v (σ' (Fin.castAdd 2 i))) = 0 by simp [this]
        intro σ'
        exact (wedgeTwoForms_one _ _).trans
          (by change (Θ 0 (Equiv.swap 0 1 0)).toFun x _ = 0; rw [h01]; rfl)
      simp only [id_eq, Equiv.Perm.coe_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
        one_mul, hswap0, mul_zero, add_zero, Θ, ↓reduceIte, hΘdiag_eq x hx, chernS,
        smulSmoothForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      congr 1
      let k := cp2ChartIdx x
      have hp2 : pullFormToModel 2 CP2 (cp2Chart k) etaFS2Form.toFun (cp2Chart k x) =
          wedgeSqAlt (fsCurvModel (cp2Chart k x)) :=
        pullFormToModel_mkSmoothFormOn Set.univ _ _ _ k (Set.mem_univ _)
      have he2 : etaFS2Form.toFun x v = wedgeTwoForms 2 (fun _ => fsCurvModel (cp2Chart k x)) v :=
        by
        rw [← pullFormToModel_chartIdx etaFS2Form.toFun x, hp2]; exact wedgeSqAlt_apply _ v
      have he1 : etaFSForm.toFun x = fsCurvModel (cp2Chart k x) := by
        rw [← pullFormToModel_chartIdx etaFSForm.toFun x, pullFormToModel_etaFSForm]
      rw [he2]; simp only [he1]; rfl

private def unitChernSeq : ∀ d : ℕ, SmoothForm 2 CP2 (2 * d)
  | 0 => oneForm
  | d + 1 => zeroFormOn Set.univ (2 * (d + 1))

private lemma areCohomologous_refl {m : ℕ} (ω : SmoothForm 2 CP2 m) :
    AreCohomologous ω ω := by
  refine ⟨zeroFormOn Set.univ m, fun x => (sub_self _).symm, ?_⟩
  cases m with
  | zero => intro _; rfl
  | succ m' => exact ⟨zeroFormOn Set.univ m', isExteriorDerivOn_zero Set.univ m'⟩

private lemma isGradedChernProduct_unit_left (c : ∀ d : ℕ, SmoothForm 2 CP2 (2 * d)) :
    IsGradedChernProduct unitChernSeq c c := by
  intro d _
  refine ⟨c d, fun x v => ?_, areCohomologous_refl (c d)⟩
  let S := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).attach.filter
    (fun pq => pq.1.1 + pq.1.2 = d)
  have hmem : (⟨(0, d), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ d), Finset.mem_range.mpr (Nat.lt_succ_self d)⟩⟩ :
      {pq // pq ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1)}) ∈ S := by
    simp [S]
  symm
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp only [Nat.zero_add, ↓reduceDIte, unitChernSeq]
    exact (wedgeEval_one_left (oneForm.toFun x) ((c d).toFun x) rfl _).trans (congrArg ((c d).toFun
      x) (funext fun j => congrArg v (Fin.ext (by simp))))
  · intro pq hpq hne
    have hsum : pq.1.1 + pq.1.2 = d := (Finset.mem_filter.mp hpq).2
    have hp0 : pq.1.1 ≠ 0 := by
      intro h0
      apply hne; apply Subtype.ext; apply Prod.ext
      · exact h0
      · dsimp at hsum ⊢; omega
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [dif_pos hsum]; unfold wedgeEval
    have hz : ∀ p : ℕ, p = p' + 1 → ∀ w, (unitChernSeq p).toFun x w = 0 := by rintro _ rfl _; rfl
    simp only [hz pq.1.1 hp', zero_mul, mul_zero, Finset.sum_const_zero]

private lemma resS_hasChernClasses : resS.HasChernClasses chernS := by
  refine ⟨fun d hd => chernS_isClosed hd, fun _ => metricF0, fun _ => chernS,
    chernS, unitChernSeq, fun _ d hd => isChernWeilFormOn_bundleF0 hd, ?_, ?_,
    isGradedChernProduct_unit_left chernS⟩
  · refine ⟨unitChernSeq, ⟨fun _ _ => rfl, fun d hd _ _ => by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
      rfl⟩, ?_⟩
    simpa using isGradedChernProduct_unit_left chernS
  · refine ⟨unitChernSeq, ⟨fun _ _ => rfl, fun d hd _ _ => by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
      rfl⟩, ?_⟩
    simpa using fun d (_ : d ≤ 2) => areCohomologous_refl (unitChernSeq d)

/-- Explicit value of `c₂(S)` on `stdComplexFrame 2` in chart `0`:
`2 / (π² (1 + ‖u 0‖² + ‖u 1‖²)³)`. -/
private lemma chernS_two_on_stdComplexFrame (u : ComplexSpace 2) :
    pullFormToModel 2 CP2 (cp2Chart 0) (chernS 2).toFun u (stdComplexFrame 2) =
      ((2 / (Real.pi ^ 2 * (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) ^ 3) : ℝ) : ℂ) := by
  have hcurv : ∀ a b : ComplexSpace 2,
      fsCurvModel u ![a, b] =
        -(fsDenom u ^ 2)⁻¹ *
          ((starRingEnd ℂ (u 0) * a 0 + starRingEnd ℂ (u 1) * a 1 +
            u 0 * starRingEnd ℂ (a 0) + u 1 * starRingEnd ℂ (a 1)) *
             (starRingEnd ℂ (u 0) * b 0 + starRingEnd ℂ (u 1) * b 1) -
           (starRingEnd ℂ (u 0) * b 0 + starRingEnd ℂ (u 1) * b 1 +
            u 0 * starRingEnd ℂ (b 0) + u 1 * starRingEnd ℂ (b 1)) *
             (starRingEnd ℂ (u 0) * a 0 + starRingEnd ℂ (u 1) * a 1)) +
        (fsDenom u)⁻¹ *
          ((starRingEnd ℂ (a 0) * b 0 + starRingEnd ℂ (a 1) * b 1) -
           (starRingEnd ℂ (b 0) * a 0 + starRingEnd ℂ (b 1) * a 1)) := by
    intro a b
    change extDerivModel fsConnModel u ![a, b] = _
    rw [extDerivModel_apply, Fin.sum_univ_two]
    have hdiff := (contDiff_fsConnModel.contDiffAt (x := u)).differentiableAt (by simp)
    rw [fderiv_altForm_apply hdiff, fderiv_altForm_apply hdiff]
    have hfd : ∀ ξ η : ComplexSpace 2,
        fderiv ℝ (fun w => fsConnModel w (fun _ => η)) u ξ =
          -(fsDenom u ^ 2)⁻¹ * fderiv ℝ fsDenom u ξ *
            (starRingEnd ℂ (u 0) * η 0 + starRingEnd ℂ (u 1) * η 1) +
          (fsDenom u)⁻¹ * (starRingEnd ℂ (ξ 0) * η 0 + starRingEnd ℂ (ξ 1) * η 1) := by
      intro ξ η
      have hD : HasFDerivAt fsDenom (fderiv ℝ fsDenom u) u :=
        (((Complex.ofRealCLM.contDiff.comp contDiff_fsDenom).contDiffAt (x := u)).differentiableAt
          (by simp)).hasFDerivAt
      have hinv : HasFDerivAt (fun w => (fsDenom w)⁻¹)
          (-(fsDenom u ^ 2)⁻¹ • fderiv ℝ fsDenom u) u := by
        have h0 := (hasDerivAt_inv (fsDenom_ne_zero u)).comp_hasFDerivAt u hD
        exact h0.congr_fderiv (ContinuousLinearMap.ext fun z =>
          by simp only [smul_apply, smul_eq_mul])
      let cpr : Fin 2 → ComplexSpace 2 →L[ℝ] ℂ := fun l =>
        Complex.conjCLE.toContinuousLinearMap.comp
          ((EuclideanSpace.proj (𝕜 := ℂ) l).restrictScalars ℝ)
      have hnum := (((cpr 0).hasFDerivAt (x := u)).mul_const (η 0)).add
        (((cpr 1).hasFDerivAt (x := u)).mul_const (η 1))
      have hfn : (fun w => fsConnModel w (fun _ => η)) =
          fun w => (fsDenom w)⁻¹ * (cpr 0 w * η 0 + cpr 1 w * η 1) := by
        funext w; simp only [fsConnModel, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.add_apply, dzAlt_apply, smul_eq_mul, cpr]; rfl
      have hmul_fd := congrArg (fun M : ComplexSpace 2 →L[ℝ] ℂ => M ξ) (hinv.mul hnum).fderiv
      rw [hfn]; refine hmul_fd.trans ?_
      have hcpr : ∀ l : Fin 2, cpr l ξ = starRingEnd ℂ (ξ l) ∧ cpr l u = starRingEnd ℂ (u l) :=
        fun _ => ⟨rfl, rfl⟩
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, sq, mul_inv]
      rw [(hcpr 0).1, (hcpr 0).2, (hcpr 1).1, (hcpr 1).2]
      ring
    have hr0 : (fun w => fsConnModel w (Fin.removeNth 0 ![a, b])) = fun w =>
      fsConnModel w (fun _ => b) :=
      funext fun w => congrArg (fsConnModel w) (funext fun r => by rw [Subsingleton.elim r 0]; rfl)
    have hr1 : (fun w => fsConnModel w (Fin.removeNth 1 ![a, b])) = fun w =>
      fsConnModel w (fun _ => a) :=
      funext fun w => congrArg (fsConnModel w) (funext fun r => by rw [Subsingleton.elim r 0]; rfl)
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, hfd,
      fderiv_fsDenom]
    ring
  have hcurv' : ∀ a b : ComplexSpace 2,
      fsCurvModel u ![a, b] =
        -(fsDenom u ^ 2)⁻¹ *
          (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (a 0 * starRingEnd ℂ (b 0) - b 0 * starRingEnd ℂ (a 0)) -
           starRingEnd ℂ (u 0) * u 1 * (a 0 * starRingEnd ℂ (b 1) - b 0 * starRingEnd ℂ (a 1)) -
           u 0 * starRingEnd ℂ (u 1) * (a 1 * starRingEnd ℂ (b 0) - b 1 * starRingEnd ℂ (a 0)) +
           ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (a 1 * starRingEnd ℂ (b 1) - b 1 * starRingEnd ℂ (a 1))) :=
             by
    intro a b
    rw [hcurv a b]
    have hD := fsDenom_ne_zero u
    have hn0 : u 0 * starRingEnd ℂ (u 0) = (‖u 0‖ : ℂ) ^ 2 := Complex.mul_conj' (u 0)
    have hn1 : u 1 * starRingEnd ℂ (u 1) = (‖u 1‖ : ℂ) ^ 2 := Complex.mul_conj' (u 1)
    have hDval : fsDenom u = 1 + ((‖u 0‖ ^ 2 : ℝ) : ℂ) + ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      simp [fsDenom]
    have hD2 : fsDenom u ^ 2 ≠ 0 := pow_ne_zero 2 hD
    apply mul_left_cancel₀ hD2
    have hc1 : fsDenom u ^ 2 * -(fsDenom u ^ 2)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hD2]
    have hc2 : fsDenom u ^ 2 * (fsDenom u)⁻¹ = fsDenom u := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hD, mul_one]
    simp only [mul_add, ← mul_assoc, hc1, hc2, neg_one_mul]
    rw [hDval]; simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, ← hn0,
      ← hn1]
    ring
  have hp : pullFormToModel 2 CP2 (cp2Chart 0) (chernS 2).toFun u (stdComplexFrame 2) =
      (Complex.I / (2 * (Real.pi : ℂ))) ^ 2 *
        wedgeTwoForms 2 (fun _ => fsCurvModel u) (stdComplexFrame 2) := by
    change (Complex.I / (2 * (Real.pi : ℂ))) ^ 2 *
      pullFormToModel 2 CP2 (cp2Chart 0) etaFS2Form.toFun u (stdComplexFrame 2) = _
    have hp2 : pullFormToModel 2 CP2 (cp2Chart 0) etaFS2Form.toFun u =
      wedgeSqAlt (fsCurvModel u) :=
      pullFormToModel_mkSmoothFormOn Set.univ _ _ _ 0 (Set.mem_univ _)
    rw [hp2, wedgeSqAlt_apply]
  rw [hp, wedgeTwoForms_two_same]
  have he :
      stdComplexFrame 2 0 0 = 1 ∧ stdComplexFrame 2 0 1 = 0 ∧
      stdComplexFrame 2 1 0 = Complex.I ∧ stdComplexFrame 2 1 1 = 0 ∧
      stdComplexFrame 2 2 0 = 0 ∧ stdComplexFrame 2 2 1 = 1 ∧
      stdComplexFrame 2 3 0 = 0 ∧ stdComplexFrame 2 3 1 = Complex.I := by
    simp [stdComplexFrame]
  simp only [hcurv', he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2, map_zero, map_one, Complex.conj_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD := fsDenom_ne_zero u
  have hn0 : u 0 * starRingEnd ℂ (u 0) = (‖u 0‖ : ℂ) ^ 2 := Complex.mul_conj' (u 0)
  have hn1 : u 1 * starRingEnd ℂ (u 1) = (‖u 1‖ : ℂ) ^ 2 := Complex.mul_conj' (u 1)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpfaff :
      fsDenom u ^ 4 *
        ((-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (1 * -Complex.I - Complex.I * 1) -
            starRingEnd ℂ (u 0) * u 1 * (1 * 0 - Complex.I * 0) -
            u 0 * starRingEnd ℂ (u 1) * (0 * -Complex.I - 0 * 1) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (0 * 0 - 0 * 0))) *
         (-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (0 * 0 - 0 * 0) -
            starRingEnd ℂ (u 0) * u 1 * (0 * -Complex.I - 0 * 1) -
            u 0 * starRingEnd ℂ (u 1) * (1 * 0 - Complex.I * 0) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (1 * -Complex.I - Complex.I * 1))) -
         (-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (1 * 0 - 0 * 1) -
            starRingEnd ℂ (u 0) * u 1 * (1 * 1 - 0 * 0) -
            u 0 * starRingEnd ℂ (u 1) * (0 * 0 - 1 * 1) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (0 * 1 - 1 * 0))) *
         (-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (Complex.I * 0 - 0 * -Complex.I) -
            starRingEnd ℂ (u 0) * u 1 * (Complex.I * -Complex.I - 0 * 0) -
            u 0 * starRingEnd ℂ (u 1) * (0 * 0 - Complex.I * -Complex.I) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (0 * -Complex.I - Complex.I * 0))) +
         (-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (1 * 0 - 0 * 1) -
            starRingEnd ℂ (u 0) * u 1 * (1 * -Complex.I - 0 * 0) -
            u 0 * starRingEnd ℂ (u 1) * (0 * 0 - Complex.I * 1) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (0 * -Complex.I - Complex.I * 0))) *
         (-(fsDenom u ^ 2)⁻¹ * (((1 + ‖u 1‖ ^ 2 : ℝ) : ℂ) * (Complex.I * 0 - 0 * -Complex.I) -
            starRingEnd ℂ (u 0) * u 1 * (Complex.I * 1 - 0 * 0) -
            u 0 * starRingEnd ℂ (u 1) * (0 * 0 - 1 * -Complex.I) +
            ((1 + ‖u 0‖ ^ 2 : ℝ) : ℂ) * (0 * 1 - 1 * 0)))) =
      -4 * fsDenom u := by
    have hD2 : fsDenom u ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hcancel : ∀ P Q R S T U : ℂ,
        fsDenom u ^ 4 * ((-(fsDenom u ^ 2)⁻¹ * P) * (-(fsDenom u ^ 2)⁻¹ * Q) -
          (-(fsDenom u ^ 2)⁻¹ * R) * (-(fsDenom u ^ 2)⁻¹ * S) +
          (-(fsDenom u ^ 2)⁻¹ * T) * (-(fsDenom u ^ 2)⁻¹ * U)) = P * Q - R * S + T * U := by
      intro P Q R S T U
      have h4 : fsDenom u ^ 4 * ((fsDenom u ^ 2)⁻¹ * (fsDenom u ^ 2)⁻¹) = 1 := by
        rw [show fsDenom u ^ 4 = fsDenom u ^ 2 * fsDenom u ^ 2 by ring]
        field_simp [hD2]
      calc _ = (fsDenom u ^ 4 * ((fsDenom u ^ 2)⁻¹ * (fsDenom u ^ 2)⁻¹)) * (P * Q - R * S +
        T * U) := by ring
        _ = P * Q - R * S + T * U := by rw [h4, one_mul]
    rw [hcancel, show fsDenom u = 1 + (‖u 0‖ : ℂ) ^ 2 + (‖u 1‖ : ℂ) ^ 2 by simp [fsDenom]]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, ← hn0, ← hn1]
    set z0 := u 0; set zb0 := starRingEnd ℂ (u 0)
    set z1 := u 1; set zb1 := starRingEnd ℂ (u 1)
    set ii := Complex.I
    have hii : ii ^ 2 = -1 := Complex.I_sq
    linear_combination
      4 * (1 + z0 * zb0 + z1 * zb1) * hii
  have hrhs : ((2 / (Real.pi ^ 2 * (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) ^ 3) : ℝ) : ℂ) =
      2 / ((Real.pi : ℂ) ^ 2 * fsDenom u ^ 3) := by simp [fsDenom]
  rw [hrhs]
  have hfinish : ∀ X : ℂ, fsDenom u ^ 4 * X = -4 * fsDenom u →
      (Complex.I / (2 * (Real.pi : ℂ))) ^ 2 * (2 * X) =
        2 / ((Real.pi : ℂ) ^ 2 * fsDenom u ^ 3) := by
    intro X hX
    have hX' : X = -4 / fsDenom u ^ 3 := by
      field_simp [hD]
      apply mul_left_cancel₀ hD
      calc fsDenom u * (X * fsDenom u ^ 3) = fsDenom u ^ 4 * X := by ring
        _ = fsDenom u * (-4) := by rw [hX]; ring
    rw [hX']
    field_simp [hpi, hD]
    rw [hI2]; ring
  exact hfinish _ hpfaff

/-! ### Smooth chart partition of unity, chart change of variables, FS integral, Stokes -/

private lemma contMDiff_cp2NormRatio (j : Fin 3) :
    ContMDiff (modelReal 2) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (cp2NormRatio j) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_cp2_real fun i => ?_
  have heq : (cp2NormRatio j ∘ (cp2Chart i).symm) = fun u : ComplexSpace 2 =>
      ‖cp2ChartInvVec i u j‖ ^ 2 / ∑ k : Fin 3, ‖cp2ChartInvVec i u k‖ ^ 2 := by
    funext u
    exact cp2NormRatio_v3Proj j ⟨cp2ChartInvVec i u, cp2ChartInvVec_ne_zero i u⟩
  rw [heq]
  have hcoord : ∀ k : Fin 3,
      ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexSpace 2 => ‖cp2ChartInvVec i u k‖ ^ 2) := fun k =>
    contDiff_normSq_complex.comp ((contDiff_cp2ChartInvVec i k).restrict_scalars ℝ)
  exact ((hcoord j).div (ContDiff.sum fun k _ => hcoord k)
    (fun u => ne_of_gt (sum_norm_sq_pos (cp2ChartInvVec_ne_zero i u)))).contDiffOn

private lemma cp2NormRatio_nonneg (j : Fin 3) (p : CP2) : 0 ≤ cp2NormRatio j p :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma cp2NormRatio_sum (p : CP2) : ∑ j : Fin 3, cp2NormRatio j p = 1 := by
  simp only [cp2NormRatio, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_norm_sq_pos p.rep_nonzero))

private def cp2RawBump (j : Fin 3) (p : CP2) : ℝ :=
  Real.smoothTransition (5 * cp2NormRatio j p - 1)

private lemma contMDiff_cp2RawBump (j : Fin 3) :
    ContMDiff (modelReal 2) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (cp2RawBump j) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 5 * t - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hst : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (5 * t - 1)) :=
    Real.smoothTransition.contDiff.comp hlin
  exact hst.contMDiff.comp (contMDiff_cp2NormRatio j)

private lemma cp2RawBump_sum_pos (p : CP2) : 0 < ∑ j : Fin 3, cp2RawBump j p := by
  have hex : ∃ j : Fin 3, (1 : ℝ) / 3 ≤ cp2NormRatio j p := by
    by_contra h
    have hlt : ∀ j : Fin 3, cp2NormRatio j p < 1 / 3 :=
      fun j => lt_of_not_ge fun hge => h ⟨j, hge⟩
    have hs := cp2NormRatio_sum p
    rw [Fin.sum_univ_three] at hs
    linarith [hlt 0, hlt 1, hlt 2]
  obtain ⟨j₀, hj₀⟩ := hex
  refine Finset.sum_pos' (fun j _ => Real.smoothTransition.nonneg _) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  exact Real.smoothTransition.pos_of_pos (by linarith)

private def cp2Weight (j : Fin 3) (p : CP2) : ℝ :=
  cp2RawBump j p / ∑ k : Fin 3, cp2RawBump k p

private lemma contMDiff_cp2Weight (j : Fin 3) :
    ContMDiff (modelReal 2) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (cp2Weight j) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_cp2_real fun i => ?_
  have hraw : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (cp2RawBump k ∘ (cp2Chart i).symm) := fun k => by
    have hm := (contMDiff_cp2RawBump k).comp (contMDiff_cp2ChartInv_real i)
    exact contMDiff_iff_contDiff.mp hm
  exact ((hraw j).div (ContDiff.sum fun k _ => hraw k)
    (fun u => ne_of_gt (cp2RawBump_sum_pos _))).contDiffOn

private lemma cp2Weight_tsupport_subset (j : Fin 3) :
    tsupport (cp2Weight j) ⊆ cp2Open j := by
  have hclosed : IsClosed {p : CP2 | (1 : ℝ) / 5 ≤ cp2NormRatio j p} :=
    isClosed_le continuous_const (contMDiff_cp2NormRatio j).continuous
  have hsupp : Function.support (cp2Weight j) ⊆ {p : CP2 | (1 : ℝ) / 5 ≤ cp2NormRatio j p} := by
    intro p hp
    by_contra hlt
    have hlt' : cp2NormRatio j p < 1 / 5 := lt_of_not_ge hlt
    have h0 : cp2RawBump j p = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hp (by simp [cp2Weight, h0])
  intro p hp
  have hge : (1 : ℝ) / 5 ≤ cp2NormRatio j p := closure_minimal hsupp hclosed hp
  intro hrep0
  have h0 : cp2NormRatio j p = 0 := by simp [cp2NormRatio, hrep0]
  linarith

/-- Explicit smooth partition of unity on `ℂP²` subordinate to `cp2Chart 0, 1, 2`. -/
private def cp2POU : SmoothChartPartitionOfUnity 2 CP2 where
  count := 3
  weight := cp2Weight
  chart := cp2Chart
  chart_mem j := ⟨j, rfl⟩
  weight_smooth := contMDiff_cp2Weight
  weight_nonneg j p :=
    div_nonneg (Real.smoothTransition.nonneg _) (le_of_lt (cp2RawBump_sum_pos p))
  weight_supp j := cp2Weight_tsupport_subset j
  weight_sum p := by
    simp only [cp2Weight, ← Finset.sum_div]
    exact div_self (ne_of_gt (cp2RawBump_sum_pos p))

private lemma pou_weight_le_one (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count)
    (p : CP2) : P.weight a p ≤ 1 := by
  rw [← P.weight_sum p]
  exact Finset.single_le_sum (fun b _ => P.weight_nonneg b p) (Finset.mem_univ a)

private lemma hasTopFormIntegral_zeroForm :
    HasTopFormIntegral 2 CP2 (Set.univ \ {p0}) (zeroFormOn (Set.univ \ {p0}) 4) 0 := by
  have hdens : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      P.localDensity a (zeroFormOn (Set.univ \ {p0}) 4) = fun _ => 0 := by
    intro P a; funext x
    simp only [SmoothChartPartitionOfUnity.localDensity]
    have hz : pullFormToModel 2 CP2 (P.chart a) (zeroFormOn (Set.univ \ {p0}) 4).toFun
        (realToComplex 2 x) (stdComplexFrame 2) = 0 := rfl
    rw [hz, mul_zero]
  refine ⟨⟨⟨cp2POU, fun a => by rw [hdens]; exact MeasureTheory.integrable_zero _ _ _⟩,
    fun P a => by rw [hdens]; exact MeasureTheory.integrable_zero _ _ _⟩, fun P => ?_⟩
  simp [hdens]

private lemma not_hasTopFormIntegral_zeroForm_one :
    ¬ HasTopFormIntegral 2 CP2 (Set.univ \ {p0}) (zeroFormOn (Set.univ \ {p0}) 4) 1 := by
  intro h1
  have heq : (0 : ℂ) = 1 :=
    (hasTopFormIntegral_zeroForm.2 cp2POU).symm.trans (h1.2 cp2POU)
  exact zero_ne_one heq

/-- Any `ℂ`-linear endomorphism of `ComplexSpace 2` has nonnegative real determinant
`= ‖a d - b c‖² ≥ 0` in the canonical complex-oriented coordinates `complexToReal 2`. -/
private lemma det_real_nonneg_of_complexLinear (L : ComplexSpace 2 →L[ℂ] ComplexSpace 2) :
    0 ≤ LinearMap.det
      (complexToRealCLE.toContinuousLinearMap.comp
        ((L.restrictScalars ℝ).comp complexToRealCLE.symm.toContinuousLinearMap)).toLinearMap := by
  let M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (complexToRealCLE.toContinuousLinearMap.comp
      ((L.restrictScalars ℝ).comp complexToRealCLE.symm.toContinuousLinearMap)).toLinearMap
  have hdet : LinearMap.det M = Matrix.det (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4))
      (Pi.basisFun ℝ (Fin 4)) M) :=
    (LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) M).symm
  let A := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) M
  have hA : ∀ r s : Fin 4, A r s = complexToReal 2 (L (stdComplexFrame 2 s)) r := by
    intro r s
    change M (Pi.single s 1) r = _
    change complexToReal 2 (L (realToComplex 2 (Pi.single s 1))) r = _
    rw [realToComplex_single]
  let e0 : ComplexSpace 2 := EuclideanSpace.single 0 1
  let e1 : ComplexSpace 2 := EuclideanSpace.single 1 1
  have hf :
      stdComplexFrame 2 0 = e0 ∧
      stdComplexFrame 2 1 = Complex.I • e0 ∧
      stdComplexFrame 2 2 = e1 ∧
      stdComplexFrame 2 3 = Complex.I • e1 := by
    refine ⟨rfl, ?_, rfl, ?_⟩ <;> (ext l; fin_cases l <;>
      simp [stdComplexFrame, e0, e1])
  let a : ℂ := L e0 0
  let b : ℂ := L e1 0
  let c : ℂ := L e0 1
  let d : ℂ := L e1 1
  have hmat : A =
      !![a.re, -a.im, b.re, -b.im;
         a.im,  a.re, b.im,  b.re;
         c.re, -c.im, d.re, -d.im;
         c.im,  c.re, d.im,  d.re] := by
    ext r s
    rw [hA r s]
    have hI0 : L (Complex.I • e0) = Complex.I • L e0 := L.map_smul Complex.I e0
    have hI1 : L (Complex.I • e1) = Complex.I • L e1 := L.map_smul Complex.I e1
    have hcol0 : ∀ r : Fin 4, complexToReal 2 (L (stdComplexFrame 2 0)) r = ![a.re, a.im, c.re,
      c.im] r := by
      intro r; rw [hf.1]; fin_cases r <;> rfl
    have hcol1 : ∀ r : Fin 4, complexToReal 2 (L (stdComplexFrame 2 1)) r = ![-a.im, a.re, -c.im,
      c.re] r := by
      intro r; rw [hf.2.1, hI0]
      fin_cases r <;> simp [complexToReal, a, c]
    have hcol2 : ∀ r : Fin 4, complexToReal 2 (L (stdComplexFrame 2 2)) r = ![b.re, b.im, d.re,
      d.im] r := by
      intro r; rw [hf.2.2.1]; fin_cases r <;> rfl
    have hcol3 : ∀ r : Fin 4, complexToReal 2 (L (stdComplexFrame 2 3)) r = ![-b.im, b.re, -d.im,
      d.re] r := by
      intro r; rw [hf.2.2.2, hI1]
      fin_cases r <;> simp [complexToReal, b, d]
    fin_cases s
    · exact (hcol0 r).trans (by fin_cases r <;> rfl)
    · exact (hcol1 r).trans (by fin_cases r <;> rfl)
    · exact (hcol2 r).trans (by fin_cases r <;> rfl)
    · exact (hcol3 r).trans (by fin_cases r <;> rfl)
  have hpoly : Matrix.det A =
      (a.re * d.re - a.im * d.im - b.re * c.re + b.im * c.im) ^ 2 +
      (a.re * d.im + a.im * d.re - b.re * c.im - b.im * c.re) ^ 2 := by
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      !![a.re, -a.im, b.re, -b.im; a.im, a.re, b.im, b.re;
         c.re, -c.im, d.re, -d.im; c.im, c.re, d.im, d.re]
    change A.det = _; rw [show A = B from hmat]
    have hsub : ∀ j : Fin 4, (B.submatrix Fin.succ j.succAbove).det =
        B 1 (j.succAbove 0) * (B 2 (j.succAbove 1) * B 3 (j.succAbove 2) -
          B 2 (j.succAbove 2) * B 3 (j.succAbove 1)) -
        B 1 (j.succAbove 1) * (B 2 (j.succAbove 0) * B 3 (j.succAbove 2) -
          B 2 (j.succAbove 2) * B 3 (j.succAbove 0)) +
        B 1 (j.succAbove 2) * (B 2 (j.succAbove 0) * B 3 (j.succAbove 1) -
          B 2 (j.succAbove 1) * B 3 (j.succAbove 0)) := by
      intro j; rw [Matrix.det_fin_three]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]; ring
    have hsub0 := hsub 0; have hsub1 := hsub 1; have hsub2 := hsub 2; have hsub3 := hsub 3
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, hsub0, hsub1, hsub2, hsub3]
    have hval : ∀ r s : Fin 4, B r s =
        (if r = 0 then (if s = 0 then a.re else if s = 1 then -a.im else if s =
          2 then b.re else -b.im)
         else if r = 1 then (if s = 0 then a.im else if s = 1 then a.re else if s =
           2 then b.im else b.re)
         else if r = 2 then (if s = 0 then c.re else if s = 1 then -c.im else if s =
           2 then d.re else -d.im)
         else (if s = 0 then c.im else if s = 1 then c.re else if s = 2 then d.im else d.re)) := by
      intro r s; fin_cases r <;> fin_cases s <;> rfl
    have hja :
        (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 ∧
        (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧
        (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
        (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hja with ⟨j00, j01, j02, j10, j11, j12, j20, j21, j22, j30, j31, j32⟩
    rw [j00, j01, j02, j10, j11, j12, j20, j21, j22, j30, j31, j32]
    simp only [hval, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl]
    ring
  change 0 ≤ LinearMap.det M
  rw [hdet]
  change 0 ≤ Matrix.det A
  rw [hpoly]
  positivity

/-- Real coordinate transition map `ℝ⁴ → ℝ⁴` from chart `i` to chart `j`. -/
private def realTrans (i j : Fin 3) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  complexToRealCLE ∘ cp2Trans i j ∘ complexToRealCLE.symm

private def realTransDom (i j : Fin 3) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | (cp2Chart i).symm (realToComplex 2 x) ∈ cp2Open j}

private lemma isOpen_realTransDom (i j : Fin 3) : IsOpen (realTransDom i j) :=
  (isOpen_cp2TransDom i j).preimage complexToRealCLE.symm.continuous

private lemma realTrans_invOn (i j : Fin 3) :
    Set.BijOn (realTrans i j) (realTransDom i j) (realTransDom j i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change (cp2Chart j).symm (realToComplex 2 (complexToReal 2
      (cp2Trans i j (realToComplex 2 x)))) ∈ cp2Open i
    rw [realToComplex_complexToReal]
    change (cp2Chart j).symm (cp2Chart j ((cp2Chart i).symm (realToComplex 2 x))) ∈ cp2Open i
    have hlj : (cp2Chart j).symm (cp2Chart j ((cp2Chart i).symm (realToComplex 2 x))) =
      (cp2Chart i).symm (realToComplex 2 x) := cp2Chart_left_inv j hx
    rw [hlj]; exact cp2ChartInv_mem i _
  · intro x hx y hy hxy
    have h1' : (cp2Chart i).symm (realToComplex 2 x) = (cp2Chart i).symm (realToComplex 2 y) := by
      have hx' : (cp2Chart j).symm (realToComplex 2 (realTrans i j x)) =
          (cp2Chart i).symm (realToComplex 2 x) := by
        change (cp2Chart j).symm (realToComplex 2 (complexToReal 2
          (cp2Chart j ((cp2Chart i).symm (realToComplex 2 x))))) = _
        rw [realToComplex_complexToReal]; exact cp2Chart_left_inv j hx
      have hy' : (cp2Chart j).symm (realToComplex 2 (realTrans i j y)) =
          (cp2Chart i).symm (realToComplex 2 y) := by
        change (cp2Chart j).symm (realToComplex 2 (complexToReal 2
          (cp2Chart j ((cp2Chart i).symm (realToComplex 2 y))))) = _
        rw [realToComplex_complexToReal]; exact cp2Chart_left_inv j hy
      exact hx'.symm.trans ((congrArg (fun z =>
        (cp2Chart j).symm (realToComplex 2 z)) hxy).trans hy')
    have h2 := congrArg (fun p => complexToReal 2 (cp2Chart i p)) h1'
    have hri : ∀ z, cp2Chart i ((cp2Chart i).symm z) = z := cp2Chart_right_inv i
    have hri : ∀ z, cp2Chart i ((cp2Chart i).symm z) = z := cp2Chart_right_inv i
    have h2' : complexToReal 2 (cp2Chart i ((cp2Chart i).symm (realToComplex 2 x))) =
        complexToReal 2 (cp2Chart i ((cp2Chart i).symm (realToComplex 2 y))) := h2
    rwa [hri, hri, complexToReal_realToComplex, complexToReal_realToComplex] at h2'
  · intro y hy
    refine ⟨realTrans j i y, ?_, ?_⟩
    · have hli : (cp2Chart i).symm (cp2Trans j i (realToComplex 2 y)) =
          (cp2Chart j).symm (realToComplex 2 y) := cp2Chart_left_inv i hy
      change (cp2Chart i).symm (realToComplex 2 (complexToReal 2
        (cp2Trans j i (realToComplex 2 y)))) ∈ cp2Open j
      rw [realToComplex_complexToReal]; exact hli.symm ▸ cp2ChartInv_mem j _
    · have hli : (cp2Chart i).symm (cp2Chart i ((cp2Chart j).symm (realToComplex 2 y))) =
          (cp2Chart j).symm (realToComplex 2 y) := cp2Chart_left_inv i hy
      have hrj : cp2Chart j ((cp2Chart j).symm (realToComplex 2 y)) = realToComplex 2 y :=
        cp2Chart_right_inv j _
      change complexToReal 2 (cp2Chart j ((cp2Chart i).symm (realToComplex 2
        (complexToReal 2 (cp2Chart i ((cp2Chart j).symm (realToComplex 2 y))))))) = y
      rw [realToComplex_complexToReal, hli, hrj, complexToReal_realToComplex]

private lemma volume_compl_realTransDom (i j : Fin 3) :
    MeasureTheory.volume ((realTransDom i j)ᶜ) = 0 := by
  by_cases hij : i = j
  · subst hij
    have hempty : (realTransDom i i)ᶜ = ∅ := by
      ext x; simp [realTransDom, cp2Chart, cp2ChartInv_mem]
    rw [hempty, MeasureTheory.measure_empty]
  · -- For `i ≠ j`, `j = i.succAbove l` for some `l : Fin 2`, so `(realTransDom i j)ᶜ`
    -- is contained in the hyperplane `{x | x (2 * l) = 0}` of Lebesgue measure `0`.
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    let k : Fin 4 := ⟨2 * l.1, by omega⟩
    have hsub : (realTransDom i (i.succAbove l))ᶜ ⊆ {x : Fin 4 → ℝ | x k = 0} := by
      intro x hx
      simp only [Set.mem_compl_iff, realTransDom] at hx ⊢
      have h0 : cp2ChartInvVec i (realToComplex 2 x) (i.succAbove l) = 0 := by
        by_contra hne
        exact hx ((mem_cp2Open_v3Proj (i.succAbove l)
          ⟨cp2ChartInvVec i (realToComplex 2 x), cp2ChartInvVec_ne_zero i _⟩).mpr hne)
      simp only [cp2ChartInvVec, Fin.insertNth_apply_succAbove] at h0
      have hre := congrArg Complex.re h0
      fin_cases l <;> exact hre
    refine MeasureTheory.measure_mono_null hsub ?_
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun t => Function.update t k 0
        map_add' := fun a b => by
          funext s; by_cases hs : s = k <;> simp [hs, Function.update]
        map_smul' := fun r a => by
          funext s; by_cases hs : s = k <;> simp [hs, Function.update] }
    have hrange : {x : Fin 4 → ℝ | x k = 0} ⊆ (LinearMap.range L : Set (Fin 4 → ℝ)) := by
      intro x hx
      refine LinearMap.mem_range.mpr ⟨x, funext fun s => ?_⟩
      change Function.update x k 0 s = x s
      by_cases hs : s = k
      · subst hs; exact (Function.update_self k 0 x).trans (show (0 : ℝ) = x k from Eq.symm hx)
      · exact Function.update_of_ne hs 0 x
    have hnot_surj : LinearMap.range L ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single k (1 : ℝ) : Fin 4 → ℝ) ∈ LinearMap.range L := htop ▸ Submodule.mem_top
      obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hmem
      have hk1 := congrFun ht k
      have hlk : L t k = 0 := Function.update_self k (0 : ℝ) t
      have hrk : (Pi.single k (1 : ℝ) : Fin 4 → ℝ) k = 1 := Pi.single_eq_same k 1
      linarith [hk1.symm.trans hlk]
    exact MeasureTheory.measure_mono_null hrange
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.range L) hnot_surj)

private lemma realTrans_jacobian_pullback (i j : Fin 3) (η : SmoothForm 2 CP2 4)
    {x : Fin 4 → ℝ} (hx : x ∈ realTransDom i j) :
    ((|(fderiv ℝ (realTrans i j) x).det| : ℝ) : ℂ) *
      pullFormToModel 2 CP2 (cp2Chart j) η.toFun (realToComplex 2 (realTrans i j x))
        (stdComplexFrame 2) =
    pullFormToModel 2 CP2 (cp2Chart i) η.toFun (realToComplex 2 x) (stdComplexFrame 2) := by
  let u : ComplexSpace 2 := realToComplex 2 x
  have hu : (cp2Chart i).symm u ∈ cp2Open j := hx
  have hd_c : DifferentiableAt ℂ (cp2Trans i j) u :=
    ((contDiffOn_cp2Trans_complex i j).contDiffAt
      ((isOpen_cp2TransDom i j).mem_nhds hu)).differentiableAt (by simp)
  let Lc : ComplexSpace 2 →L[ℂ] ComplexSpace 2 := fderiv ℂ (cp2Trans i j) u
  have hfdr : fderiv ℝ (realTrans i j) x =
      complexToRealCLE.toContinuousLinearMap.comp
        ((Lc.restrictScalars ℝ).comp complexToRealCLE.symm.toContinuousLinearMap) := by
    have h1 := complexToRealCLE.hasFDerivAt.comp x
      ((hd_c.hasFDerivAt.restrictScalars ℝ).comp x complexToRealCLE.symm.hasFDerivAt)
    exact h1.fderiv
  have hnonneg : 0 ≤ (fderiv ℝ (realTrans i j) x).det := by
    change 0 ≤ (fderiv ℝ (realTrans i j) x).toLinearMap.det
    rw [hfdr]; exact det_real_nonneg_of_complexLinear Lc
  rw [abs_of_nonneg hnonneg]
  have hru : realToComplex 2 (realTrans i j x) = cp2Trans i j u :=
    realToComplex_complexToReal _
  rw [hru, pullFormToModel_cp2Trans η.toFun i j hu]
  change _ = pullFormToModel 2 CP2 (cp2Chart j) η.toFun (cp2Trans i j u)
    (fun s => fderiv ℝ (cp2Trans i j) u (stdComplexFrame 2 s))
  conv_rhs => rw [altForm_four_apply, mul_comm]
  refine congrArg (fun t : ℝ => (t : ℂ) *
    pullFormToModel 2 CP2 (cp2Chart j) η.toFun (cp2Trans i j u) (stdComplexFrame 2)) ?_
  have hdet : (fderiv ℝ (realTrans i j) x).det =
      Matrix.det (fun r s : Fin 4 =>
        complexToReal 2 (fderiv ℝ (cp2Trans i j) u (stdComplexFrame 2 s)) r) := by
    change (fderiv ℝ (realTrans i j) x).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
    congr 1; ext r s
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (fderiv ℝ (realTrans i j) x) (Pi.single s 1) r = _
    rw [hfdr]
    have hLc : complexToReal 2 (Lc (realToComplex 2 (Pi.single s 1))) r =
        complexToReal 2 (fderiv ℝ (cp2Trans i j) u (stdComplexFrame 2 s)) r := by
      rw [realToComplex_single, fderiv_cp2Trans_eq_complex i j hu]; rfl
    exact hLc
  exact hdet

/-- Chart-`i` reduction of the global integral of any smooth `4`-form `η` on `ℂP²`. -/
private lemma hasTopFormIntegral_of_chart (i : Fin 3) (η : SmoothForm 2 CP2 4)
    (hf : MeasureTheory.Integrable
      (fun x : Fin 4 → ℝ =>
        pullFormToModel 2 CP2 (cp2Chart i) η.toFun (realToComplex 2 x) (stdComplexFrame 2))
      MeasureTheory.volume) :
    HasTopFormIntegral 2 CP2 Set.univ η
      (∫ x : Fin 4 → ℝ,
        pullFormToModel 2 CP2 (cp2Chart i) η.toFun (realToComplex 2 x) (stdComplexFrame 2)) := by
  let fi : (Fin 4 → ℝ) → ℂ := fun x =>
    pullFormToModel 2 CP2 (cp2Chart i) η.toFun (realToComplex 2 x) (stdComplexFrame 2)
  have hdom : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      P.localDomain a Set.univ = Set.univ := by
    intro P a
    obtain ⟨j, hj⟩ := P.chart_mem a
    ext y
    simp only [SmoothChartPartitionOfUnity.localDomain, ← hj, Set.univ_inter, Set.mem_image,
      Set.mem_univ, iff_true]
    refine ⟨realToComplex 2 y, ⟨(cp2Chart j).symm (realToComplex 2 y),
      cp2ChartInv_mem j _, cp2Chart_right_inv j _⟩, complexToReal_realToComplex y⟩
  have hchart : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      MeasureTheory.Integrable (P.localDensity a η) MeasureTheory.volume ∧
      (∫ y : Fin 4 → ℝ, P.localDensity a η y) =
        ∫ x : Fin 4 → ℝ,
          ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ) * fi x := by
    intro P a
    obtain ⟨j, hj⟩ := P.chart_mem a
    let S := realTransDom i j
    let T := realTransDom j i
    let hbij := realTrans_invOn i j
    have hS_meas : MeasurableSet S := (isOpen_realTransDom i j).measurableSet
    have hT_meas : MeasurableSet T := (isOpen_realTransDom j i).measurableSet
    have hS_ae : MeasureTheory.volume.restrict S = MeasureTheory.volume :=
      MeasureTheory.Measure.restrict_eq_self_of_ae_mem
        (MeasureTheory.mem_ae_iff.mpr (volume_compl_realTransDom i j))
    have hT_ae : MeasureTheory.volume.restrict T = MeasureTheory.volume :=
      MeasureTheory.Measure.restrict_eq_self_of_ae_mem
        (MeasureTheory.mem_ae_iff.mpr (volume_compl_realTransDom j i))
    have hfd_on : ∀ x ∈ S,
        HasFDerivWithinAt (realTrans i j) (fderiv ℝ (realTrans i j) x) S x := fun x hx => by
      have hd : DifferentiableAt ℝ (realTrans i j) x :=
        complexToRealCLE.differentiableAt.comp x
          ((((contDiffOn_cp2Trans_real i j).contDiffAt
            ((isOpen_cp2TransDom i j).mem_nhds hx)).differentiableAt (by simp)).comp x
              complexToRealCLE.symm.differentiableAt)
      exact hd.hasFDerivAt.hasFDerivWithinAt
    have hpw : ∀ x ∈ S,
        |(fderiv ℝ (realTrans i j) x).det| • P.localDensity a η (realTrans i j x) =
          ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ) * fi x := by
      intro x hx
      have hpt : (P.chart a).symm (realToComplex 2 (realTrans i j x)) =
          (cp2Chart i).symm (realToComplex 2 x) := by
        rw [← hj]
        change (cp2Chart j).symm (realToComplex 2 (complexToReal 2
          (cp2Chart j ((cp2Chart i).symm (realToComplex 2 x))))) = _
        have hlj : (cp2Chart j).symm (cp2Chart j ((cp2Chart i).symm (realToComplex 2 x))) =
            (cp2Chart i).symm (realToComplex 2 x) := cp2Chart_left_inv j hx
        rw [realToComplex_complexToReal, hlj]
      unfold SmoothChartPartitionOfUnity.localDensity
      dsimp only
      rw [hpt, ← hj, Complex.real_smul]
      set Jc : ℂ := ((|(fderiv ℝ (realTrans i j) x).det| : ℝ) : ℂ)
      set wc : ℂ := ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ)
      set Pj : ℂ :=
        pullFormToModel 2 CP2 (cp2Chart j) η.toFun (realToComplex 2 (realTrans i j x))
          (stdComplexFrame 2)
      calc Jc * (wc * Pj) = wc * (Jc * Pj) := by ring
        _ = wc * fi x := by rw [realTrans_jacobian_pullback i j η hx]
    let wfi : (Fin 4 → ℝ) → ℂ := fun x =>
      ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ) * fi x
    have hw_cont : Continuous (fun x : Fin 4 → ℝ =>
        ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((P.weight_smooth a).continuous.comp
        ((continuous_cp2ChartInv i).comp complexToRealCLE.symm.continuous))
    have hwfi_int : MeasureTheory.Integrable wfi MeasureTheory.volume := by
      exact MeasureTheory.Integrable.bdd_mul (c :=
        1) hf hw_cont.aestronglyMeasurable ( Filter.Eventually.of_forall fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (P.weight_nonneg a _)]
        exact pou_weight_le_one P a _)

    have himg : realTrans i j '' S = T := hbij.image_eq
    have hint_T : MeasureTheory.IntegrableOn (P.localDensity a η) T MeasureTheory.volume := by
      rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        MeasureTheory.volume hS_meas (f' := fderiv ℝ (realTrans i j)) hfd_on hbij.injOn]
      exact (MeasureTheory.integrableOn_congr_fun hpw hS_meas).mpr hwfi_int.integrableOn
    have hint_all : MeasureTheory.Integrable (P.localDensity a η) MeasureTheory.volume := by
      simpa [MeasureTheory.IntegrableOn, hT_ae] using hint_T
    have hint_eq : (∫ y : Fin 4 → ℝ, P.localDensity a η y) = ∫ x : Fin 4 → ℝ, wfi x := by
      calc (∫ y : Fin 4 → ℝ, P.localDensity a η y)
          = ∫ y in T, P.localDensity a η y := by rw [hT_ae]
        _ = ∫ y in realTrans i j '' S, P.localDensity a η y := by rw [himg]
        _ = ∫ x in S, |(fderiv ℝ (realTrans i j) x).det| •
              P.localDensity a η (realTrans i j x) :=
            MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
              MeasureTheory.volume hS_meas (f' :=
                fderiv ℝ (realTrans i j)) hfd_on hbij.injOn (P.localDensity a η)
        _ = ∫ x in S, wfi x := MeasureTheory.setIntegral_congr_fun hS_meas hpw
        _ = ∫ x : Fin 4 → ℝ, wfi x := by rw [hS_ae]
    exact ⟨hint_all, hint_eq⟩
  have hint : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      MeasureTheory.Integrable (P.localDensity a η)
        (MeasureTheory.volume.restrict (P.localDomain a Set.univ)) := by
    intro P a
    rw [hdom P a, MeasureTheory.Measure.restrict_univ]
    exact (hchart P a).1
  refine ⟨⟨⟨cp2POU, hint cp2POU⟩, hint⟩, fun P => ?_⟩
  have hsum : (∑ a : Fin P.count, ∫ y in P.localDomain a Set.univ, P.localDensity a η y) =
      ∑ a : Fin P.count, ∫ x : Fin 4 → ℝ,
        ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ) * fi x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdom P a, MeasureTheory.Measure.restrict_univ, (hchart P a).2]
  rw [hsum, ← MeasureTheory.integral_finsetSum Finset.univ fun a _ => by
    have hw_cont : Continuous (fun x : Fin 4 → ℝ =>
        ((P.weight a ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((P.weight_smooth a).continuous.comp
        ((continuous_cp2ChartInv i).comp complexToRealCLE.symm.continuous))
    exact MeasureTheory.Integrable.bdd_mul (c :=
      1) hf hw_cont.aestronglyMeasurable ( Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (P.weight_nonneg a _)]
      exact pou_weight_le_one P a _)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [← Finset.sum_mul, ← Complex.ofReal_sum, P.weight_sum, Complex.ofReal_one,
    one_mul]

/-! ### Evaluation of the Fubini-Study integral `∫_{ℂP²} c₂(S) = 1` -/

private lemma integral_r2_inv_cube (a : ℝ) (ha : 0 < a) :
    (∫ p : ℝ × ℝ, (a + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 3) = Real.pi / (2 * a ^ 2) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => (a + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 3)]
  have hsimp : ∀ q : ℝ × ℝ,
      q.1 • (a + (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)⁻¹ ^ 3 =
        q.1 * (a + q.1 ^ 2)⁻¹ ^ 3 := by
    intro q
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have hcs : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [add_assoc, hcs]
  have hcongr : (∫ q in polarCoord.target,
      q.1 • (a + (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)⁻¹ ^ 3) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (q.1 * (a + q.1 ^ 2)⁻¹ ^ 3) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ => by rw [hsimp q, mul_one]
  rw [hcongr, show (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
    (q.1 * (a + q.1 ^ 2)⁻¹ ^ 3) * (1 : ℝ)) =
      _ from MeasureTheory.setIntegral_prod_mul (fun r : ℝ => r * (a + r ^ 2)⁻¹ ^ 3) (fun _ : ℝ =>
        (1 : ℝ)) _ _]
  have hradial : (∫ r in Set.Ioi (0 : ℝ), r * (a + r ^ 2)⁻¹ ^ 3) = 1 / (4 * a ^ 2) := by
    let F : ℝ → ℝ := fun r => -(1 / 4 : ℝ) * (a + r ^ 2)⁻¹ ^ 2
    have hderiv : ∀ r : ℝ, HasDerivAt F (r * (a + r ^ 2)⁻¹ ^ 3) r := by
      intro r
      have hpos : a + r ^ 2 ≠ 0 := by positivity
      have hg : HasDerivAt (fun t : ℝ => a + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add a
      have hinv : HasDerivAt (fun t : ℝ => (a + t ^ 2)⁻¹) (-(2 * r) / (a + r ^ 2) ^ 2) r :=
        hg.inv hpos
      have hpow := (hinv.pow 2).const_mul (-(1 / 4 : ℝ))
      refine hpow.congr_deriv ?_
      simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, div_eq_mul_inv, sq, mul_inv]
      ring
    have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * (a + r ^ 2)⁻¹ ^ 3 :=
      fun r hr => by have : 0 < r := hr; positivity
    have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun r : ℝ => (a + r ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_left _ a (Filter.tendsto_pow_atTop (by norm_num)))
      simpa [F] using (h1.pow 2).const_mul (-(1 / 4 : ℝ))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun r _ => hderiv r) hnonneg hlim]
    simp only [F]
    field_simp [ne_of_gt ha]
    ring
  have hang : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  rw [hradial, hang]
  field_simp [ne_of_gt ha]
  ring

private lemma integral_r2_inv_sq :
    (∫ p : ℝ × ℝ, (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2) = Real.pi := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2)]
  have hcongr : (∫ q in polarCoord.target,
      q.1 • (1 + (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)⁻¹ ^ 2) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (q.1 * (1 + q.1 ^ 2)⁻¹ ^ 2) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have hcs : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [add_assoc, hcs]
  rw [hcongr, show (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
    (q.1 * (1 + q.1 ^ 2)⁻¹ ^ 2) * (1 : ℝ)) =
      _ from MeasureTheory.setIntegral_prod_mul (fun r : ℝ => r * (1 + r ^ 2)⁻¹ ^ 2) (fun _ : ℝ =>
        (1 : ℝ)) _ _]
  have hradial : (∫ r in Set.Ioi (0 : ℝ), r * (1 + r ^ 2)⁻¹ ^ 2) = 1 / 2 := by
    let F : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (1 + r ^ 2)⁻¹
    have hderiv : ∀ r : ℝ, HasDerivAt F (r * (1 + r ^ 2)⁻¹ ^ 2) r := by
      intro r
      have hpos : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
      have hg : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
      refine ((hg.inv hpos).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      have hpos2 : (1 + r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hpos
      field_simp [hpos, hpos2]
    have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun r : ℝ => ((1 : ℝ) + r ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num)))
      simpa [F] using h1.const_mul (-(1 / 2 : ℝ))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hderiv r) (fun r hr =>
      by have : 0 < r := hr; positivity) hlim]
    simp [F]
  have hang : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  rw [hradial, hang]
  ring

private lemma integrable_and_integral_fs4 :
    MeasureTheory.Integrable
      (fun x : Fin 4 → ℝ =>
        ((2 / (Real.pi ^ 2 * (1 + ‖realToComplex 2 x 0‖ ^ 2 +
          ‖realToComplex 2 x 1‖ ^ 2) ^ 3) : ℝ) : ℂ))
      MeasureTheory.volume ∧
    (∫ x : Fin 4 → ℝ,
      ((2 / (Real.pi ^ 2 * (1 + ‖realToComplex 2 x 0‖ ^ 2 +
        ‖realToComplex 2 x 1‖ ^ 2) ^ 3) : ℝ) : ℂ)) = 1 := by
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq =>
    (2 / Real.pi ^ 2) * (1 + pq.1.1 ^ 2 + pq.1.2 ^ 2 + pq.2.1 ^ 2 + pq.2.2 ^ 2)⁻¹ ^ 3
  let φ : (Fin 4 → ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun x => ((x 0, x 1), (x 2, x 3))
      invFun := fun pq => ![pq.1.1, pq.1.2, pq.2.1, pq.2.2]
      left_inv := fun x => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
        ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
      measurable_invFun := measurable_pi_lambda _ fun k => by
        fin_cases k
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have hmp : MeasureTheory.MeasurePreserving φ MeasureTheory.volume MeasureTheory.volume := by
    have h0 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    have hidR :=
      MeasureTheory.MeasurePreserving.id (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    have h12 := hidR.prod h2
    have h012 := hidR.prod (h12.comp h1)
    have hassoc : MeasureTheory.MeasurePreserving
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ × ℝ)).symm
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_preserving_prodAssoc.symm
    exact hassoc.comp (h012.comp h0)
  have hnorm_eq : ∀ x : Fin 4 → ℝ,
      2 / (Real.pi ^ 2 * (1 + ‖realToComplex 2 x 0‖ ^ 2 + ‖realToComplex 2 x 1‖ ^ 2) ^ 3) =
        g (φ x) := by
    intro x
    have h0 : ‖realToComplex 2 x 0‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [realToComplex, sq]
    have h1 : ‖realToComplex 2 x 1‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [realToComplex, sq]
    rw [h0, h1]
    simp only [g, φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, inv_pow]
    field_simp [Real.pi_ne_zero]
    ring
  have hg_cont : Continuous g := by
    have h11 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => pq.1.1) :=
      continuous_fst.comp continuous_fst
    have h12 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => pq.1.2) :=
      continuous_snd.comp continuous_fst
    have h21 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => pq.2.1) :=
      continuous_fst.comp continuous_snd
    have h22 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => pq.2.2) :=
      continuous_snd.comp continuous_snd
    refine continuous_const.mul ((Continuous.inv₀ ?_ (fun _ => by positivity)).pow 3)
    exact ((((continuous_const.add (h11.pow 2)).add (h12.pow 2)).add (h21.pow 2)).add (h22.pow 2))
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume := by
    change MeasureTheory.Integrable g (MeasureTheory.volume.prod MeasureTheory.volume)
    rw [MeasureTheory.integrable_prod_iff hg_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · have hc : (2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 / Real.pi) ≠ 0 := by positivity
      have h1 : MeasureTheory.Integrable (fun q : ℝ × ℝ =>
          (2 * (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 / Real.pi) *
            (1 + p.1 ^ 2 + p.2 ^ 2 + q.1 ^ 2 + q.2 ^ 2)⁻¹ ^ 3) MeasureTheory.volume :=
        MeasureTheory.integrable_of_integral_eq_one (by
          rw [MeasureTheory.integral_const_mul,
            integral_r2_inv_cube (1 + p.1 ^ 2 + p.2 ^ 2) (by positivity)]
          field_simp [Real.pi_ne_zero])
      have h2 := (h1.const_mul (2 * (1 + p.1 ^ 2 +
        p.2 ^ 2) ^ 2 / Real.pi)⁻¹).const_mul (2 / Real.pi ^ 2)
      refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [g]; field_simp [Real.pi_ne_zero, hc]
    · have hrow : (fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, ‖g (p, q)‖) =
          fun p : ℝ × ℝ => (1 / Real.pi) * (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2 := by
        funext p
        have hn : ∀ q : ℝ × ℝ, ‖g (p, q)‖ = g (p, q) :=
          fun q => Real.norm_of_nonneg (by dsimp [g]; positivity)
        simp_rw [hn]; dsimp only [g]
        rw [MeasureTheory.integral_const_mul,
          integral_r2_inv_cube (1 + p.1 ^ 2 + p.2 ^ 2) (by positivity)]
        field_simp [Real.pi_ne_zero]
      rw [hrow]
      exact MeasureTheory.integrable_of_integral_eq_one (by
        rw [MeasureTheory.integral_const_mul, integral_r2_inv_sq]
        field_simp [Real.pi_ne_zero])
  have hg_int_val : (∫ pq : (ℝ × ℝ) × (ℝ × ℝ), g pq) = 1 := by
    change (∫ pq, g pq ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 1
    rw [MeasureTheory.integral_prod g hg_int]
    simp only [g, MeasureTheory.integral_const_mul]
    have hinner : ∀ p : ℝ × ℝ,
        (∫ q : ℝ × ℝ, (1 + p.1 ^ 2 + p.2 ^ 2 + q.1 ^ 2 + q.2 ^ 2)⁻¹ ^ 3) =
          (Real.pi / 2) * (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2 := by
      intro p
      rw [integral_r2_inv_cube (1 + p.1 ^ 2 + p.2 ^ 2) (by positivity)]
      field_simp
    simp_rw [hinner, MeasureTheory.integral_const_mul, integral_r2_inv_sq]
    field_simp [Real.pi_ne_zero]
  have hr_int : MeasureTheory.Integrable (fun x : Fin 4 → ℝ => g (φ x)) MeasureTheory.volume :=
    hmp.integrable_comp_emb φ.measurableEmbedding |>.mpr hg_int
  have hr_val : (∫ x : Fin 4 → ℝ, g (φ x)) = 1 := by
    rw [hmp.integral_comp' g, hg_int_val]
  simp_rw [hnorm_eq]
  exact ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hr_int.aestronglyMeasurable |> fun _
    => Complex.ofRealCLM.integrable_comp hr_int,
    by
      have hofr : (∫ x : Fin 4 → ℝ, ((g (φ x) : ℝ) : ℂ)) = ((∫ x : Fin 4 → ℝ, g (φ x) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hofr, hr_val, Complex.ofReal_one]⟩

private lemma hasTopFormIntegral_chernS_two :
    HasTopFormIntegral 2 CP2 Set.univ (chernS 2) 1 := by
  obtain ⟨hint, hval⟩ := integrable_and_integral_fs4
  have hfn : (fun x : Fin 4 → ℝ =>
      pullFormToModel 2 CP2 (cp2Chart 0) (chernS 2).toFun
        (realToComplex 2 x) (stdComplexFrame 2)) =
    fun x : Fin 4 → ℝ =>
      ((2 / (Real.pi ^ 2 * (1 + ‖realToComplex 2 x 0‖ ^ 2 +
        ‖realToComplex 2 x 1‖ ^ 2) ^ 3) : ℝ) : ℂ) :=
    funext fun x => chernS_two_on_stdComplexFrame (realToComplex 2 x)
  have hint' : MeasureTheory.Integrable (fun x : Fin 4 → ℝ =>
    pullFormToModel 2 CP2 (cp2Chart 0) (chernS 2).toFun (realToComplex 2 x) (stdComplexFrame 2))
      MeasureTheory.volume := hfn.symm ▸ hint
  have htop := hasTopFormIntegral_of_chart 0 (chernS 2) hint'
  rwa [hfn, hval] at htop

/-! ### Stokes' theorem on `ℂP²` for exact `4`-forms -/

/-- Integral of a compactly supported coordinate derivative `∂_{x_k} g` over `ℝ⁴` vanishes. -/
private lemma integral_partial_deriv_compactSupport (k : Fin 4) {g : (Fin 4 → ℝ) → ℂ}
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    MeasureTheory.Integrable
      (fun x : Fin 4 → ℝ => fderiv ℝ g x (Pi.single k 1)) MeasureTheory.volume ∧
    (∫ x : Fin 4 → ℝ, fderiv ℝ g x (Pi.single k 1)) = 0 := by
  let dg : (Fin 4 → ℝ) → ℂ := fun x => fderiv ℝ g x (Pi.single k 1)
  have hdg_cont : Continuous dg :=
    (hg_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport dg :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx => by
      by_contra h0
      have hev : g =ᶠ[nhds x] 0 := Filter.mem_of_superset
        ((isClosed_tsupport g).isOpen_compl.mem_nhds h0)
        (fun y hy => Function.notMem_support.mp fun hs => hy (subset_tsupport g hs))
      exact hx (by simp [dg, hev.fderiv_eq])
  have hdg_int : MeasureTheory.Integrable dg MeasureTheory.volume :=
    hdg_cont.integrable_of_hasCompactSupport hdg_supp
  refine ⟨hdg_int, ?_⟩
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ) |>.mp
    hg_supp.isCompact.isBounded
  let B : ℝ := max R 0 + 1
  have hB_pos : 0 < B := by positivity
  have hg_zero : ∀ y : Fin 3 → ℝ, ∀ t : ℝ, B ≤ |t| → g ((k.insertNth t y : Fin 4 → ℝ)) = 0 := by
    intro y t ht
    by_contra hne
    have hmem : (k.insertNth t y : Fin 4 → ℝ) ∈ Metric.closedBall (0 : Fin 4 → ℝ) R :=
      hR_sub (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : |t| ≤ ‖(k.insertNth t y : Fin 4 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm ((k.insertNth t y : Fin 4 → ℝ)) k
    have : R < B := by dsimp [B]; linarith [le_max_left R 0]
    linarith
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm
  rw [← hmp.integral_comp' dg]
  have hint_prod : MeasureTheory.Integrable
      (fun p : ℝ × (Fin 3 → ℝ) => dg ((k.insertNth p.1 p.2 : Fin 4 → ℝ))) MeasureTheory.volume :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm.measurableEmbedding).mpr
      hdg_int
  change (∫ p : ℝ × (Fin 3 → ℝ),
    dg (k.insertNth p.1 p.2) ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 0
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  suffices hline : ∀ y : Fin 3 → ℝ, (∫ t : ℝ, dg ((k.insertNth t y : Fin 4 → ℝ))) = 0 by
    simp [hline]
  intro y
  have hhas : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g ((k.insertNth s y : Fin 4 →
    ℝ))) (dg ((k.insertNth t y : Fin 4 → ℝ))) t := by
    intro t
    have hins : HasDerivAt (fun s : ℝ => (k.insertNth s y : Fin 4 → ℝ)) (Pi.single k 1) t := by
      rw [hasDerivAt_pi]
      intro j
      refine @Fin.succAboveCases 3 (fun j => HasDerivAt (fun s : ℝ =>
        (k.insertNth s y : Fin 4 → ℝ) j) ((Pi.single k (1 : ℝ) : Fin 4 → ℝ) j) t) k ?_ ?_ j
      · simpa only [Fin.insertNth_apply_same, Pi.single_eq_same] using hasDerivAt_id' t
      · intro l
        simpa only [Fin.insertNth_apply_succAbove,
          Pi.single_eq_of_ne (Fin.succAbove_ne k l)] using hasDerivAt_const t (y l)
    exact ((hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t hins)
  have hvan : ∀ t : ℝ, t ∉ Set.Ioc (-B) B → dg ((k.insertNth t y : Fin 4 → ℝ)) = 0 := by
    intro t ht
    have hge : B ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    by_cases hgt : B < |t|
    · have hev : (fun s : ℝ => g ((k.insertNth s y : Fin 4 → ℝ))) =ᶠ[nhds t] fun _ => 0 := by
        have hopen : IsOpen {s : ℝ | B < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact hg_zero y s (le_of_lt hs)
      exact ((hhas t).unique (hasDerivAt_const t (0 : ℂ) |>.congr_of_eventuallyEq hev)).trans rfl
    · have hcont_line : Continuous (fun s : ℝ => dg ((k.insertNth s y : Fin 4 → ℝ))) :=
        hdg_cont.comp (continuous_pi fun j =>
          @Fin.succAboveCases 3 (fun j => Continuous fun s : ℝ =>
            (k.insertNth s y : Fin 4 → ℝ) j) k
            (by simpa only [Fin.insertNth_apply_same] using continuous_id')
            (fun l => by
              simpa only [Fin.insertNth_apply_succAbove] using (continuous_const : Continuous fun _
                : ℝ => y l)) j)
      have hseq : ∀ n : ℕ, dg (k.insertNth (if 0 ≤ t then t + 1 / ((n : ℝ) + 1)
          else t - 1 / ((n : ℝ) + 1)) y) = 0 := by
        intro n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        let s : ℝ := if 0 ≤ t then t + 1 / ((n : ℝ) + 1) else t - 1 / ((n : ℝ) + 1)
        have hs : B < |s| := by
          by_cases h0 : 0 ≤ t
          · simp only [s, if_pos h0]
            rw [abs_of_nonneg h0] at hge
            rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [s, if_neg h0]
            rw [abs_of_neg (by linarith)] at hge
            rw [abs_of_neg (by linarith)]; linarith
        have hev : (fun r : ℝ => g ((k.insertNth r y : Fin 4 → ℝ))) =ᶠ[nhds s] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with r hr
          exact hg_zero y r (le_of_lt hr)
        exact (hhas s).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev)
      have hlim : Filter.Tendsto (fun n : ℕ => if 0 ≤ t then t + 1 / ((n : ℝ) + 1)
          else t - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds t) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        by_cases h0 : 0 ≤ t
        · simp only [if_pos h0]; simpa using h1.const_add t
        · simp only [if_neg h0]; simpa using (tendsto_const_nhds (x := t)).sub h1
      exact tendsto_nhds_unique (hcont_line.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr fun n => (hseq n).symm)
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
    ← intervalIntegral.integral_of_le (by linarith : -B ≤ B),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hhas t)
      ((hdg_cont.comp (continuous_pi fun j =>
        @Fin.succAboveCases 3 (fun j => Continuous fun s : ℝ => (k.insertNth s y : Fin 4 → ℝ) j) k
          (by simpa only [Fin.insertNth_apply_same] using continuous_id')
          (fun l => by
            simpa only [Fin.insertNth_apply_succAbove] using (continuous_const : Continuous fun _ :
              ℝ => y l)) j)).intervalIntegrable _ _),
    hg_zero y B (by rw [abs_of_nonneg hB_pos.le]),
    hg_zero y (-B) (by rw [abs_neg, abs_of_nonneg hB_pos.le]),
    sub_self]

/-- Multiply a global smooth `m`-form on `ℂP²` by a real-valued smooth function `ρ`. -/
private def realSmulForm {m : ℕ} (ρ : CP2 → ℝ)
    (hρ : ContMDiff (modelReal 2) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) ρ)
    (γ : SmoothForm 2 CP2 m) : SmoothForm 2 CP2 m where
  toFun p := ((ρ p : ℝ) : ℂ) • γ.toFun p
  smooth_on := by
    rintro _ ⟨j, rfl⟩
    have heq : pullFormToModel 2 CP2 (cp2Chart j) (fun p => ((ρ p : ℝ) : ℂ) • γ.toFun p) =
        fun u => ((ρ ((cp2Chart j).symm u) : ℝ) : ℂ) •
          pullFormToModel 2 CP2 (cp2Chart j) γ.toFun u := by
      funext u; ext v; rfl
    rw [heq]
    have hρj : ContDiff ℝ (⊤ : ℕ∞) (fun u => ((ρ ((cp2Chart j).symm u) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (contMDiff_iff_contDiff.mp (hρ.comp (contMDiff_cp2ChartInv_real j)))
    exact hρj.contDiffOn.smul (γ.smooth_on (cp2Chart j) ⟨j, rfl⟩)

/-- Stokes' theorem on a single chart `cp2Open i` for `d(cp2Weight i • γ)`. -/
private lemma hasTopFormIntegral_extDeriv_chart (i : Fin 3) (γ : SmoothForm 2 CP2 3) :
    HasTopFormIntegral 2 CP2 Set.univ
      (globalExtDeriv (realSmulForm (cp2Weight i) (contMDiff_cp2Weight i) γ)) 0 := by
  let γi := realSmulForm (cp2Weight i) (contMDiff_cp2Weight i) γ
  let δi := globalExtDeriv γi
  let β : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 3]→L[ℝ] ℂ :=
    pullFormToModel 2 CP2 (cp2Chart i) γi.toFun
  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β :=
    contDiffOn_univ.mp (by
      have h := γi.smooth_on (cp2Chart i) ⟨i, rfl⟩
      rwa [cp2Chart_dom_eq, Set.preimage_univ] at h)
  let K : Set CP2 := tsupport (cp2Weight i)
  have hK_compact : IsCompact K := isClosed_tsupport _ |>.isCompact
  have hK_sub : K ⊆ cp2Open i := cp2Weight_tsupport_subset i
  let Kx : Set (Fin 4 → ℝ) := (complexToRealCLE ∘ cp2Chart i) '' K
  have hKx_compact : IsCompact Kx :=
    hK_compact.image_of_continuousOn (complexToRealCLE.continuous.comp_continuousOn
      ((cp2Chart i).continuousOn.mono hK_sub))
  let gj : Fin 4 → (Fin 4 → ℝ) → ℂ := fun k x =>
    β (realToComplex 2 x) (Fin.removeNth k (stdComplexFrame 2))
  have hgj_smooth : ∀ k : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (gj k) := fun k =>
    (altFormEvalCLM _).contDiff.comp (hβ_smooth.comp complexToRealCLE.symm.contDiff)
  have hgj_supp : ∀ k : Fin 4, HasCompactSupport (gj k) := by
    intro k
    refine HasCompactSupport.of_support_subset_isCompact hKx_compact ?_
    intro x hx
    have hw_ne : cp2Weight i ((cp2Chart i).symm (realToComplex 2 x)) ≠ 0 := by
      intro h0
      apply hx
      change (((cp2Weight i ((cp2Chart i).symm (realToComplex 2 x)) : ℝ) : ℂ) * _) = 0
      rw [h0]; simp
    refine ⟨(cp2Chart i).symm (realToComplex 2 x), subset_tsupport _ hw_ne, ?_⟩
    have hri : cp2Chart i ((cp2Chart i).symm (realToComplex 2 x)) = realToComplex 2 x :=
      cp2Chart_right_inv i _
    change complexToReal 2 (cp2Chart i ((cp2Chart i).symm (realToComplex 2 x))) = x
    rw [hri, complexToReal_realToComplex]
  have hfi : ∀ x : Fin 4 → ℝ,
      pullFormToModel 2 CP2 (cp2Chart i) δi.toFun (realToComplex 2 x) (stdComplexFrame 2) =
      ∑ k : Fin 4, ((-1 : ℤ) ^ k.1 : ℂ) * fderiv ℝ (gj k) x (Pi.single k 1) := by
    intro x
    have hd := isExteriorDerivOn_globalExtDeriv γi (cp2Chart i) ⟨i, rfl⟩ (realToComplex 2 x)
      (by rw [cp2Chart_dom_eq]; trivial) (stdComplexFrame 2)
    rw [hd]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [fderiv_altForm_apply ((hβ_smooth.contDiffAt (x :=
      realToComplex 2 x)).differentiableAt (by simp))]
    have hcomp := ((((altFormEvalCLM (Fin.removeNth k (stdComplexFrame 2))).contDiff.comp
      hβ_smooth).contDiffAt (x :=
        realToComplex 2 x)).differentiableAt (by simp)).hasFDerivAt.comp x
      complexToRealCLE.symm.hasFDerivAt
    have h1 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] ℂ => M (Pi.single k 1)) hcomp.fderiv
    have h2 : (fderiv ℝ (fun u => β u (Fin.removeNth k (stdComplexFrame 2))) (realToComplex 2 x))
        (complexToRealCLE.symm (Pi.single k 1)) =
      (fderiv ℝ (fun u => β u (Fin.removeNth k (stdComplexFrame 2))) (realToComplex 2 x))
        (stdComplexFrame 2 k) := congrArg _ (realToComplex_single k)
    exact (h1.trans h2).symm

  have hint_k := fun k : Fin 4 =>
    integral_partial_deriv_compactSupport k (hgj_smooth k) (hgj_supp k)
  have hfi_int : MeasureTheory.Integrable
      (fun x : Fin 4 → ℝ =>
        pullFormToModel 2 CP2 (cp2Chart i) δi.toFun (realToComplex 2 x) (stdComplexFrame 2))
      MeasureTheory.volume := by
    simp_rw [hfi]
    exact MeasureTheory.integrable_finsetSum _ fun k _ => (hint_k k).1.const_mul _
  have hfi_val : (∫ x : Fin 4 → ℝ,
      pullFormToModel 2 CP2 (cp2Chart i) δi.toFun (realToComplex 2 x) (stdComplexFrame 2)) = 0 :=
        by
    simp_rw [hfi]
    rw [MeasureTheory.integral_finsetSum _ fun k _ => (hint_k k).1.const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, (hint_k k).2, mul_zero]
  have hmain := hasTopFormIntegral_of_chart i δi hfi_int
  rwa [hfi_val] at hmain

private lemma hasTopFormIntegral_add {η₁ η₂ η : SmoothForm 2 CP2 4} {v₁ v₂ : ℂ}
    (h₁ : HasTopFormIntegral 2 CP2 Set.univ η₁ v₁)
    (h₂ : HasTopFormIntegral 2 CP2 Set.univ η₂ v₂)
    (hsum : ∀ x : CP2, η.toFun x = η₁.toFun x + η₂.toFun x) :
    HasTopFormIntegral 2 CP2 Set.univ η (v₁ + v₂) := by
  have hdens : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      P.localDensity a η = P.localDensity a η₁ + P.localDensity a η₂ := by
    intro P a; funext x
    change _ * ((η.toFun _) _) = _ * ((η₁.toFun _) _) + _ * ((η₂.toFun _) _)
    rw [hsum]; simp [mul_add]
  have hint : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      MeasureTheory.Integrable (P.localDensity a η)
        (MeasureTheory.volume.restrict (P.localDomain a Set.univ)) := by
    intro P a; rw [hdens]; exact (h₁.1.2 P a).add (h₂.1.2 P a)
  refine ⟨⟨⟨cp2POU, hint cp2POU⟩, hint⟩, fun P => ?_⟩
  have hsp : ∀ a : Fin P.count,
      (∫ x in P.localDomain a Set.univ, P.localDensity a η x) =
        (∫ x in P.localDomain a Set.univ, P.localDensity a η₁ x) +
        (∫ x in P.localDomain a Set.univ, P.localDensity a η₂ x) := by
    intro a; rw [hdens]; exact MeasureTheory.integral_add (h₁.1.2 P a) (h₂.1.2 P a)
  simp_rw [hsp, Finset.sum_add_distrib, h₁.2 P, h₂.2 P]

private lemma hasTopFormIntegral_congr {η₁ η₂ : SmoothForm 2 CP2 4} {val : ℂ}
    (h₁ : HasTopFormIntegral 2 CP2 Set.univ η₁ val)
    (heq : ∀ x : CP2, η₂.toFun x = η₁.toFun x) :
    HasTopFormIntegral 2 CP2 Set.univ η₂ val := by
  have hdens : ∀ (P : SmoothChartPartitionOfUnity 2 CP2) (a : Fin P.count),
      P.localDensity a η₂ = P.localDensity a η₁ := by
    intro P a; funext x
    simp [SmoothChartPartitionOfUnity.localDensity, pullFormToModel, heq]
  refine ⟨⟨⟨cp2POU, fun a => by rw [hdens]; exact h₁.1.2 cp2POU a⟩,
    fun P a => by rw [hdens]; exact h₁.1.2 P a⟩, fun P => ?_⟩
  simp_rw [hdens]; exact h₁.2 P

/-- Global Stokes' theorem on `ℂP²`: every exact smooth `4`-form has integral `0`. -/
private lemma hasTopFormIntegral_exact {γ : SmoothForm 2 CP2 3} {δ : SmoothForm 2 CP2 4}
    (hd : IsExteriorDerivOn Set.univ γ δ) :
    HasTopFormIntegral 2 CP2 Set.univ δ 0 := by
  let δj : Fin 3 → SmoothForm 2 CP2 4 := fun j =>
    globalExtDeriv (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ)
  let δ01 : SmoothForm 2 CP2 4 :=
    { toFun := fun x => (δj 0).toFun x + (δj 1).toFun x
      smooth_on := fun e he => by
        have h : pullFormToModel 2 CP2 e (fun x => (δj 0).toFun x + (δj 1).toFun x) =
            pullFormToModel 2 CP2 e (δj 0).toFun + pullFormToModel 2 CP2 e (δj 1).toFun := by
          funext u; ext v; rfl
        rw [h]; exact ((δj 0).smooth_on e he).add ((δj 1).smooth_on e he) }
  have h01 : HasTopFormIntegral 2 CP2 Set.univ δ01 0 := by
    simpa using hasTopFormIntegral_add (hasTopFormIntegral_extDeriv_chart 0 γ)
      (hasTopFormIntegral_extDeriv_chart 1 γ) (fun _ => rfl)
  have h012 : HasTopFormIntegral 2 CP2 Set.univ δ 0 := by
    suffices hpt : ∀ x : CP2, δ.toFun x = δ01.toFun x + (δj 2).toFun x by
      simpa using hasTopFormIntegral_add h01 (hasTopFormIntegral_extDeriv_chart 2 γ) hpt
    intro x
    let k := cp2ChartIdx x
    let u := cp2Chart k x
    ext v
    have hsum_γ : pullFormToModel 2 CP2 (cp2Chart k) γ.toFun =
        fun w => ∑ j : Fin 3, pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun w := by
      funext w; ext a
      simp only [ContinuousAlternatingMap.sum_apply]
      have hterm : ∀ j : Fin 3, pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun w a =
          ((cp2Weight j ((cp2Chart k).symm w) : ℝ) : ℂ) *
            pullFormToModel 2 CP2 (cp2Chart k) γ.toFun w a := fun _ => rfl
      have hws : ∑ j : Fin 3, cp2Weight j ((cp2Chart k).symm w) = 1 := cp2POU.weight_sum _
      simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hws, Complex.ofReal_one, one_mul]
    have hdiff_j : ∀ j : Fin 3, DifferentiableAt ℝ
        (pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u := fun j =>
      (((realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).smooth_on
        (cp2Chart k) ⟨k, rfl⟩).contDiffAt
        (by
          rw [cp2Chart_dom_eq, Set.preimage_univ]
          exact Filter.univ_mem)).differentiableAt (by simp)
    have hfd_sum : fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k) γ.toFun) u =
        ∑ j : Fin 3, fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u := by
      rw [hsum_γ]
      have hhs : HasFDerivAt (fun w => ∑ j : Fin 3, pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun w)
          (∑ j : Fin 3, fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k)
            (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u) u :=
        HasFDerivAt.fun_sum fun j _ => (hdiff_j j).hasFDerivAt
      exact hhs.fderiv
    have hmem : u ∈ (cp2Chart k).target ∩ (cp2Chart k).symm ⁻¹' (Set.univ ∩ (cp2Chart k).source) :=
      by rw [cp2Chart_dom_eq]; trivial
    have hδ := hd (cp2Chart k) ⟨k, rfl⟩ u hmem v
    have hδj := fun j : Fin 3 =>
      isExteriorDerivOn_globalExtDeriv (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ)
        (cp2Chart k) ⟨k, rfl⟩ u hmem v
    have hδ' : δ.toFun x v = ∑ r : Fin 4, ((-1 : ℤ) ^ r.1 : ℂ) *
        (fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k) γ.toFun) u (v r)) (Fin.removeNth r v) := by
      have hp := congrArg (fun A => A v) (pullFormToModel_chartIdx δ.toFun x)
      exact hp.symm.trans hδ
    have hδj' : ∀ j : Fin 3, (δj j).toFun x v = ∑ r : Fin 4, ((-1 : ℤ) ^ r.1 : ℂ) *
        (fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k)
          (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u (v r))
          (Fin.removeNth r v) := fun j =>
      (congrArg (fun A => A v) (pullFormToModel_chartIdx (δj j).toFun x)).symm.trans (hδj j)
    rw [hδ', hfd_sum]
    have hstep_sum : ∀ r : Fin 4, ((∑ j : Fin 3, fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k)
        (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u) (v r)) (Fin.removeNth r v)
          =
      ∑ j : Fin 3, (fderiv ℝ (pullFormToModel 2 CP2 (cp2Chart k)
        (realSmulForm (cp2Weight j) (contMDiff_cp2Weight j) γ).toFun) u (v r)) (Fin.removeNth r v)
          := by
      intro r; rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
    simp_rw [hstep_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Fin.sum_univ_three]
    change _ = ((δj 0).toFun x v + (δj 1).toFun x v) + (δj 2).toFun x v
    rw [hδj' 0, hδj' 1, hδj' 2, add_assoc]
  exact h012

/-! ### Cup-product pairing `[c₂(S)] · [1] = 1` and disproof of MathOverflow 291893 -/

private lemma cupPairing_chernS_two_one :
    IsCupPairingTop 2 CP2 (le_rfl : 2 ≤ 2) (chernS 2) oneForm 1 := by
  intro β' α' η hβ hα hwedge
  obtain ⟨δβ, hδβ_eq, γ, hγδ⟩ := hβ
  obtain ⟨δα, hδα_eq, hδα_zero⟩ := hα
  have hα_one : ∀ x : CP2, α'.toFun x Fin.elim0 = 1 := by
    intro x
    have := congrArg (fun A : ComplexSpace 2 [⋀^Fin 0]→L[ℝ] ℂ => A Fin.elim0)
      ((hδα_zero x).symm.trans (hδα_eq x))
    change (0 : ℂ) = α'.toFun x Fin.elim0 - 1 at this
    linear_combination -this
  have hη_eq : ∀ x : CP2, η.toFun x = (chernS 2).toFun x + δβ.toFun x := by
    intro x
    ext v
    rw [hwedge x (Set.mem_univ x) v]
    refine (wedgeEval_one_right (β'.toFun x) (α'.toFun x) (hα_one x) _).trans ?_
    have hβx : β'.toFun x = (chernS 2).toFun x + δβ.toFun x := by rw [hδβ_eq x]; abel
    rw [hβx]; rfl
  simpa using hasTopFormIntegral_add hasTopFormIntegral_chernS_two
    (hasTopFormIntegral_exact hγδ) hη_eq

private lemma isWedgeFormOn_zeroForm_one :
    IsWedgeFormOn (Set.univ \ {p0})
      ((Nat.mul_add 2 2 (2 - 2)).symm.trans (congrArg (2 *
        ·) (Nat.add_sub_of_le (le_rfl : 2 ≤ 2))))
      (zeroFormOn (Set.univ \ {p0}) 4)
      (oneForm.restrict (Set.univ \ {p0}) (Set.subset_univ _))
      (zeroFormOn (Set.univ \ {p0}) 4) := by
  intro x _ v
  change (0 : ℂ) = _; unfold wedgeEval; simp [zeroFormOn]

/-- Disproof of MathOverflow 291893: on `X = ℂP²`, the coherent (locally free and saturated)
subsheaf `S = im(𝒪(-1) ⊕ 𝒪(-1) → 𝒪^4)` given in homogeneous coordinates by dropping `Z₀`
is a holomorphic rank-`2` subbundle outside the codimension-`2` point `Y = {[1 : 0 : 0]}`,
has vanishing inherited second Chern-Weil form `c₂ = 0` on `X \ Y` (so for `k = 2` and
`α = 1`, `c₂ ∧ α` is integrable on `X \ Y` with integral `0`), whereas `[c₂(S)] · [1] = 1`
from the finite locally free resolution `0 → 𝒪(-1) ⊕ 𝒪(-1) → S → 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291893.main) := by
  intro hmain
  have hres := hmain 2 CP2 cp2_isProjective 4 bundleE metricE sheafS sheafS_isCoherent
    {p0} p0_isCodim2 2 subbundleSreg sheafS_restricts 2 le_rfl
    (zeroFormOn (Set.univ \ {p0}) 4) inheritedChernWeil_zero
    oneForm oneForm_isClosed oneForm_isBidegree
    (zeroFormOn (Set.univ \ {p0}) 4) isWedgeFormOn_zeroForm_one
  exact not_hasTopFormIntegral_zeroForm_one
    (hres.2 resS chernS 1 resS_hasChernClasses cupPairing_chernS_two_one)

end
