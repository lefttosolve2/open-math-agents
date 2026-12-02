import OMAStatements.S_mo_408559
import Mathlib

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Classical
open OMA.S_mo_408559

namespace Mo408559Proof

private def closedBad : Set (ℝ × ℝ) :=
  {p | p.1 ≤ 0 ∧ p.2 = 0} ∪ {p | 0 ≤ p.1 ∧ p.1 * p.2 = 1}

private lemma isClosed_closedBad : IsClosed closedBad := by
  unfold closedBad
  refine IsClosed.union ?_ ?_
  · exact (isClosed_le continuous_fst continuous_const).inter (isClosed_eq continuous_snd continuous_const)
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)

private def openU : Opens (ℝ × ℝ) :=
  ⟨closedBadᶜ, isClosed_closedBad.isOpen_compl⟩

private def projF (p : openU) : ℝ := p.1.1

private lemma mem_openU_iff (x y : ℝ) :
    (x, y) ∈ (openU : Set (ℝ × ℝ)) ↔ (0 < x → x * y ≠ 1) ∧ (x ≤ 0 → y ≠ 0) := by
  change ¬ ((x ≤ 0 ∧ y = 0) ∨ (0 ≤ x ∧ x * y = 1)) ↔ _
  constructor
  · intro h
    refine ⟨fun hx hxy => h (Or.inr ⟨hx.le, hxy⟩), fun hx hy => h (Or.inl ⟨hx, hy⟩)⟩
  · rintro ⟨h1, h2⟩ (⟨hx, hy⟩ | ⟨hx, hxy⟩)
    · exact h2 hx hy
    · by_cases hx0 : x = 0
      · subst hx0; norm_num at hxy
      · exact h1 (lt_of_le_of_ne hx (Ne.symm hx0)) hxy

private lemma shift_val_ne (a y : ℝ) (h : (a, y) ∈ (openU : Set (ℝ × ℝ))) :
    y ≠ (if 0 < a then a⁻¹ else 0) := by
  have hm := (mem_openU_iff a y).mp h
  split_ifs with ha
  · intro hy
    exact hm.1 ha (by rw [hy, mul_inv_cancel₀ ha.ne'])
  · push Not at ha
    exact hm.2 ha

private lemma mem_openU_of_ne_shift (b y : ℝ) (h : y ≠ (if 0 < b then b⁻¹ else 0)) :
    (b, y) ∈ (openU : Set (ℝ × ℝ)) := by
  rw [mem_openU_iff]
  constructor
  · intro hb hby
    rw [if_pos hb] at h
    have hy : y = b⁻¹ := by
      have : b * y = b * b⁻¹ := by rw [hby, mul_inv_cancel₀ hb.ne']
      exact mul_left_cancel₀ hb.ne' this
    exact h hy
  · intro hb hy
    rw [if_neg (not_lt.mpr hb)] at h
    exact h hy

private lemma chartAt_openU_apply (p q : openU) :
    (chartAt (ℝ × ℝ) p) q = (q : ℝ × ℝ) := rfl

private lemma chartAt_openU_symm (p : openU) {y : ℝ × ℝ} (hy : y ∈ (openU : Set (ℝ × ℝ))) :
    (chartAt (ℝ × ℝ) p).symm y = ⟨y, hy⟩ := by
  have hq : (⟨y, hy⟩ : openU) ∈ (chartAt (ℝ × ℝ) p).source :=
    mem_chart_source (ℝ × ℝ) (⟨y, hy⟩ : openU)
  have h := (chartAt (ℝ × ℝ) p).left_inv hq
  simpa only [chartAt_openU_apply] using h

private lemma extChartAt_openU_apply (p q : openU) :
    extChartAt 𝓘(ℝ, ℝ × ℝ) p q = (q : ℝ × ℝ) := rfl

private lemma extChartAt_openU_symm (p : openU) {y : ℝ × ℝ} (hy : y ∈ (openU : Set (ℝ × ℝ))) :
    (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm y = ⟨y, hy⟩ :=
  chartAt_openU_symm p hy

private lemma contMDiff_val : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val : openU → ℝ × ℝ) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_subtype_val, ?_⟩
  have hev : (↑(chartAt (ℝ × ℝ) (p : ℝ × ℝ)) ∘ Subtype.val ∘ ↑(chartAt (ℝ × ℝ) p).symm) =ᶠ[𝓝 ((chartAt (ℝ × ℝ) p) p)]
      (id : ℝ × ℝ → ℝ × ℝ) := by
    rw [chartAt_openU_apply]
    filter_upwards [openU.isOpen.mem_nhds p.2] with y hy
    change ((chartAt (ℝ × ℝ) p).symm y : ℝ × ℝ) = y
    rw [chartAt_openU_symm p hy]
  exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma contMDiff_projF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ projF := by
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff
  exact h2.comp contMDiff_val

private lemma mfderiv_projF_surjective (x : openU) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) projF x) := by
  have hval : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : openU → ℝ × ℝ) x
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    refine ⟨continuousAt_subtype_val, ?_⟩
    have hev : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x (Subtype.val : openU → ℝ × ℝ)
        =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ × ℝ) x x)] (id : ℝ × ℝ → ℝ × ℝ) := by
      rw [extChartAt_openU_apply]
      filter_upwards [openU.isOpen.mem_nhds x.2] with y hy
      change ((extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm y : ℝ × ℝ) = y
      rw [extChartAt_openU_symm x hy]
    exact ((hasFDerivAt_id (extChartAt 𝓘(ℝ, ℝ × ℝ) x x)).congr_of_eventuallyEq hev).hasFDerivWithinAt
  have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) projF x (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have heq : ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.id ℝ (ℝ × ℝ) =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by apply ContinuousLinearMap.ext; intro v; rfl
    rw [← heq]
    exact hfst.comp x hval
  rw [hcomp.mfderiv]
  intro t
  exact ⟨(t, 0), rfl⟩

private lemma areDiffeomorphic_fibers (a b : ℝ) :
    AreDiffeomorphic (E := ℝ × ℝ) (projF ⁻¹' {a}) (projF ⁻¹' {b}) := by
  let sa : ℝ := if 0 < a then a⁻¹ else 0
  let sb : ℝ := if 0 < b then b⁻¹ else 0
  let gAB : ℝ × ℝ → ℝ × ℝ := fun p => (b, p.2 - sa + sb)
  let gBA : ℝ × ℝ → ℝ × ℝ := fun p => (a, p.2 - sb + sa)
  let φ : openU → openU := fun p =>
    if h : gAB p.1 ∈ (openU : Set (ℝ × ℝ)) then ⟨gAB p.1, h⟩ else p
  let ψ : openU → openU := fun p =>
    if h : gBA p.1 ∈ (openU : Set (ℝ × ℝ)) then ⟨gBA p.1, h⟩ else p
  have hmemAB : ∀ p ∈ projF ⁻¹' {a}, gAB p.1 ∈ (openU : Set (ℝ × ℝ)) := by
    intro p hp
    have hpa : p.1.1 = a := hp
    have hne : p.1.2 ≠ sa := shift_val_ne a p.1.2 (by rw [← hpa]; exact p.2)
    refine mem_openU_of_ne_shift b (p.1.2 - sa + sb) ?_
    intro heq
    exact hne (by linarith)
  have hmemBA : ∀ p ∈ projF ⁻¹' {b}, gBA p.1 ∈ (openU : Set (ℝ × ℝ)) := by
    intro p hp
    have hpb : p.1.1 = b := hp
    have hne : p.1.2 ≠ sb := shift_val_ne b p.1.2 (by rw [← hpb]; exact p.2)
    refine mem_openU_of_ne_shift a (p.1.2 - sb + sa) ?_
    intro heq
    exact hne (by linarith)
  have hφ_eq : ∀ p ∈ projF ⁻¹' {a}, (φ p : ℝ × ℝ) = gAB p.1 := by
    intro p hp; dsimp only [φ]; rw [dif_pos (hmemAB p hp)]
  have hψ_eq : ∀ p ∈ projF ⁻¹' {b}, (ψ p : ℝ × ℝ) = gBA p.1 := by
    intro p hp; dsimp only [ψ]; rw [dif_pos (hmemBA p hp)]
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change (φ p).1.1 = b
    rw [hφ_eq p hp]
  · intro p hp
    change (ψ p).1.1 = a
    rw [hψ_eq p hp]
  · intro p hp
    have hφmem : φ p ∈ projF ⁻¹' {b} := by
      change (φ p).1.1 = b; rw [hφ_eq p hp]
    apply Subtype.ext
    rw [hψ_eq (φ p) hφmem, hφ_eq p hp]
    ext
    · exact hp.symm
    · dsimp [gAB, gBA]; ring
  · intro p hp
    have hψmem : ψ p ∈ projF ⁻¹' {a} := by
      change (ψ p).1.1 = a; rw [hψ_eq p hp]
    apply Subtype.ext
    rw [hφ_eq (ψ p) hψmem, hψ_eq p hp]
    ext
    · exact hp.symm
    · dsimp [gAB, gBA]; ring
  · intro p hp
    have hg_cont : Continuous gAB :=
      continuous_const.prodMk ((continuous_snd.sub continuous_const).add continuous_const)
    have hW_open : IsOpen {y : ℝ × ℝ | y ∈ (openU : Set (ℝ × ℝ)) ∧ gAB y ∈ (openU : Set (ℝ × ℝ))} :=
      openU.isOpen.inter (openU.isOpen.preimage hg_cont)
    have hpW : (p : ℝ × ℝ) ∈ {y : ℝ × ℝ | y ∈ (openU : Set (ℝ × ℝ)) ∧ gAB y ∈ (openU : Set (ℝ × ℝ))} :=
      ⟨p.2, hmemAB p hp⟩
    have hsub_mdiff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ p := by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · have hWm : IsOpen {q : openU | gAB q.1 ∈ (openU : Set (ℝ × ℝ))} :=
          openU.isOpen.preimage (hg_cont.comp continuous_subtype_val)
        have hcont_val : ContinuousAt (fun q : openU => (φ q : ℝ × ℝ)) p := by
          have hev : (fun q : openU => (φ q : ℝ × ℝ)) =ᶠ[𝓝 p] (fun q : openU => gAB q.1) := by
            filter_upwards [hWm.mem_nhds (hmemAB p hp)] with q hq
            dsimp only [φ]; rw [dif_pos hq]
          exact (hg_cont.comp continuous_subtype_val).continuousAt.congr hev.symm
        exact tendsto_subtype_rng.mpr hcont_val
      · have hev : (↑(chartAt (ℝ × ℝ) (φ p)) ∘ φ ∘ ↑(chartAt (ℝ × ℝ) p).symm)
            =ᶠ[𝓝 ((chartAt (ℝ × ℝ) p) p)] gAB := by
          rw [chartAt_openU_apply]
          filter_upwards [hW_open.mem_nhds hpW] with y ⟨hyU, hygU⟩
          change (φ ((chartAt (ℝ × ℝ) p).symm y) : ℝ × ℝ) = gAB y
          rw [chartAt_openU_symm p hyU]
          dsimp only [φ]
          rw [dif_pos hygU]
        have hcd : ContDiffAt ℝ ∞ gAB ((chartAt (ℝ × ℝ) p) p) :=
          (contDiff_const.prodMk ((contDiff_snd.sub contDiff_const).add contDiff_const)).contDiffAt
        exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    exact hsub_mdiff.contMDiffWithinAt
  · intro p hp
    have hg_cont : Continuous gBA :=
      continuous_const.prodMk ((continuous_snd.sub continuous_const).add continuous_const)
    have hW_open : IsOpen {y : ℝ × ℝ | y ∈ (openU : Set (ℝ × ℝ)) ∧ gBA y ∈ (openU : Set (ℝ × ℝ))} :=
      openU.isOpen.inter (openU.isOpen.preimage hg_cont)
    have hpW : (p : ℝ × ℝ) ∈ {y : ℝ × ℝ | y ∈ (openU : Set (ℝ × ℝ)) ∧ gBA y ∈ (openU : Set (ℝ × ℝ))} :=
      ⟨p.2, hmemBA p hp⟩
    have hsub_mdiff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ p := by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · have hWm : IsOpen {q : openU | gBA q.1 ∈ (openU : Set (ℝ × ℝ))} :=
          openU.isOpen.preimage (hg_cont.comp continuous_subtype_val)
        have hcont_val : ContinuousAt (fun q : openU => (ψ q : ℝ × ℝ)) p := by
          have hev : (fun q : openU => (ψ q : ℝ × ℝ)) =ᶠ[𝓝 p] (fun q : openU => gBA q.1) := by
            filter_upwards [hWm.mem_nhds (hmemBA p hp)] with q hq
            dsimp only [ψ]; rw [dif_pos hq]
          exact (hg_cont.comp continuous_subtype_val).continuousAt.congr hev.symm
        exact tendsto_subtype_rng.mpr hcont_val
      · have hev : (↑(chartAt (ℝ × ℝ) (ψ p)) ∘ ψ ∘ ↑(chartAt (ℝ × ℝ) p).symm)
            =ᶠ[𝓝 ((chartAt (ℝ × ℝ) p) p)] gBA := by
          rw [chartAt_openU_apply]
          filter_upwards [hW_open.mem_nhds hpW] with y ⟨hyU, hygU⟩
          change (ψ ((chartAt (ℝ × ℝ) p).symm y) : ℝ × ℝ) = gBA y
          rw [chartAt_openU_symm p hyU]
          dsimp only [ψ]
          rw [dif_pos hygU]
        have hcd : ContDiffAt ℝ ∞ gBA ((chartAt (ℝ × ℝ) p) p) :=
          (contDiff_const.prodMk ((contDiff_snd.sub contDiff_const).add contDiff_const)).contDiffAt
        exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    exact hsub_mdiff.contMDiffWithinAt

private lemma not_isSmoothFiberBundle_projF :
    ¬ IsSmoothFiberBundle (E := ℝ × ℝ) (E' := ℝ) projF := by
  intro hfb
  obtain ⟨EF, _, _, _, F, _, _, _, e, h0base, _, _⟩ := hfb 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_baseSet 0 h0base
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let γ0 : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 then (t * δ, -1)
    else if t ≤ 2 then (δ, 2 * t - 3)
    else ((3 - t) * δ, 1)
  have hγ0_cont : Continuous γ0 := by
    have h1 : Continuous (fun t : ℝ => (t * δ, (-1 : ℝ))) :=
      (continuous_id.mul continuous_const).prodMk continuous_const
    have h2 : Continuous (fun t : ℝ => (δ, 2 * t - 3)) :=
      continuous_const.prodMk ((continuous_const.mul continuous_id).sub continuous_const)
    have h3 : Continuous (fun t : ℝ => ((3 - t) * δ, (1 : ℝ))) :=
      ((continuous_const.sub continuous_id).mul continuous_const).prodMk continuous_const
    have h23 : Continuous (fun t : ℝ => if t ≤ 2 then (δ, 2 * t - 3) else ((3 - t) * δ, 1)) :=
      h2.if_le h3 continuous_id continuous_const fun t ht => by
        rw [ht]; norm_num
    exact h1.if_le h23 continuous_id continuous_const fun t ht => by
      rw [ht]; norm_num
  have hγ0_mem : ∀ t ∈ Set.Icc (0 : ℝ) 3, γ0 t ∈ (openU : Set (ℝ × ℝ)) := by
    rintro t ⟨ht0, ht3⟩
    dsimp only [γ0]
    split_ifs with h1 h2
    · rw [mem_openU_iff]
      exact ⟨fun _ hmul => by nlinarith, fun _ h0 => by norm_num at h0⟩
    · rw [mem_openU_iff]
      refine ⟨fun _ hmul => ?_, fun hle => by linarith⟩
      have hy_le : 2 * t - 3 ≤ 1 := by linarith
      nlinarith
    · rw [mem_openU_iff]
      refine ⟨fun _ hmul => ?_, fun _ h0 => by norm_num at h0⟩
      have hx_le : (3 - t) * δ ≤ 1 / 2 := by nlinarith
      linarith
  have hγ0_base : ∀ t ∈ Set.Icc (0 : ℝ) 3, (γ0 t).1 ∈ e.baseSet := by
    rintro t ⟨ht0, ht3⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp only [γ0]
    split_ifs with h1 h2
    · rw [abs_of_nonneg (mul_nonneg ht0 hδ_pos.le)]; nlinarith
    · rw [abs_of_pos hδ_pos]; exact hδ_lt_ε
    · rw [abs_of_nonneg (mul_nonneg (by linarith) hδ_pos.le)]; nlinarith
  let γ : Set.Icc (0 : ℝ) 3 → openU := fun t => ⟨γ0 t.1, hγ0_mem t.1 t.2⟩
  have hγ_cont : Continuous γ := (hγ0_cont.comp continuous_subtype_val).subtype_mk _
  have hγ_src : ∀ t : Set.Icc (0 : ℝ) 3, γ t ∈ e.source := by
    intro t
    rw [e.source_eq]
    exact hγ0_base t.1 t.2
  let g : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 3 then (e.toOpenPartialHomeomorph.symm (0, (e (γ ⟨t, ht⟩)).2)).1.2 else 0
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 3) := by
    have hcomp : Continuous (fun t : Set.Icc (0 : ℝ) 3 => (e.toOpenPartialHomeomorph.symm (0, (e (γ t)).2)).1.2) := by
      have he_cont : Continuous (fun t : Set.Icc (0 : ℝ) 3 => e (γ t)) :=
        e.toOpenPartialHomeomorph.continuousOn.comp_continuous hγ_cont hγ_src
      have hfst_cont : Continuous (fun t : Set.Icc (0 : ℝ) 3 => ((0 : ℝ), (e (γ t)).2)) :=
        continuous_const.prodMk (continuous_snd.comp he_cont)
      have hsymm_cont : Continuous (fun t : Set.Icc (0 : ℝ) 3 => e.toOpenPartialHomeomorph.symm (0, (e (γ t)).2)) :=
        e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hfst_cont fun t => by
          rw [e.target_eq]; exact ⟨h0base, Set.mem_univ _⟩
      exact continuous_snd.comp (continuous_subtype_val.comp hsymm_cont)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcomp.congr fun t => ?_
    change (e.toOpenPartialHomeomorph.symm (0, (e (γ t)).2)).1.2 =
      if ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 3 then (e.toOpenPartialHomeomorph.symm (0, (e (γ ⟨t, ht⟩)).2)).1.2 else 0
    rw [dif_pos t.2]
  have hg0 : g 0 = -1 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    simp only [g, dif_pos h0mem]
    have hfst : (e (γ ⟨0, h0mem⟩)).1 = 0 := by
      rw [e.coe_fst (hγ_src ⟨0, h0mem⟩)]
      simp [projF, γ, γ0]
    have hpair : ((0 : ℝ), (e (γ ⟨0, h0mem⟩)).2) = e (γ ⟨0, h0mem⟩) :=
      Prod.ext hfst.symm rfl
    have hinv : e.toOpenPartialHomeomorph.symm (e (γ ⟨0, h0mem⟩)) = γ ⟨0, h0mem⟩ :=
      e.left_inv (hγ_src ⟨0, h0mem⟩)
    rw [hpair, hinv]
    simp [γ, γ0]
  have hg3 : g 3 = 1 := by
    have h3mem : (3 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
    simp only [g, dif_pos h3mem]
    have hfst : (e (γ ⟨3, h3mem⟩)).1 = 0 := by
      rw [e.coe_fst (hγ_src ⟨3, h3mem⟩)]
      simp [projF, γ, γ0]; norm_num
    have hpair : ((0 : ℝ), (e (γ ⟨3, h3mem⟩)).2) = e (γ ⟨3, h3mem⟩) :=
      Prod.ext hfst.symm rfl
    have hinv : e.toOpenPartialHomeomorph.symm (e (γ ⟨3, h3mem⟩)) = γ ⟨3, h3mem⟩ :=
      e.left_inv (hγ_src ⟨3, h3mem⟩)
    rw [hpair, hinv]
    simp [γ, γ0]; norm_num
  have h0in : (0 : ℝ) ∈ Set.Icc (g 0) (g 3) := by rw [hg0, hg3]; norm_num
  obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) hg_cont h0in
  simp only [g, dif_pos ht₀] at hgt₀
  let q : openU := e.toOpenPartialHomeomorph.symm (0, (e (γ ⟨t₀, ht₀⟩)).2)
  have htgt : ((0 : ℝ), (e (γ ⟨t₀, ht₀⟩)).2) ∈ e.target := by
    rw [e.target_eq]; exact ⟨h0base, Set.mem_univ _⟩
  have hq_src : q ∈ e.source := e.map_target htgt
  have hq_fst : q.1.1 = 0 := by
    have h1 : (e q).1 = projF q := e.coe_fst hq_src
    have h2 : e q = (0, (e (γ ⟨t₀, ht₀⟩)).2) := e.right_inv htgt
    have h3 : projF q = 0 := by rw [← h1, h2]
    exact h3
  have hq_mem : (q.1.1, q.1.2) ∈ (openU : Set (ℝ × ℝ)) := q.2
  rw [hq_fst, hgt₀, mem_openU_iff] at hq_mem
  exact hq_mem.2 le_rfl rfl

end Mo408559Proof

theorem OMA.solution : type_of% @OMA.S_mo_408559.main :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance,
   Mo408559Proof.openU, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   ℝ, inferInstance, inferInstance, inferInstance,
   ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   Mo408559Proof.projF,
   Mo408559Proof.contMDiff_projF,
   Mo408559Proof.mfderiv_projF_surjective,
   Mo408559Proof.areDiffeomorphic_fibers,
   Mo408559Proof.not_isSmoothFiberBundle_projF⟩
