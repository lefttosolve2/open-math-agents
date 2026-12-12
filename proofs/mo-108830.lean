import OMAStatements.S_mo_108830
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185w3A

open Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

variable {E₀ E₁ F EN HN : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {G₀ G₁ N : Type} [TopologicalSpace G₀] [ChartedSpace E₀ G₀]
  [TopologicalSpace G₁] [ChartedSpace E₁ G₁]
  [TopologicalSpace N] [ChartedSpace HN N]

/-- the fibre-product set -/
def FS (f : G₁ → N) (j : G₀ → N) (π : N → G₀) (k : ℕ) : Set (Fin (k + 1) → G₁) :=
  {g | ∀ i, f (g i) = j (π (f (g 0)))}

variable {f : G₁ → N} {j : G₀ → N} {π : N → G₀} {k : ℕ}

theorem written (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : G₁) {z : E₁}
    (hz : z ∈ (hf x).domChart.target) :
    J ((hf x).codChart (f ((hf x).domChart.symm z))) = ((hf x).equiv z).1 := by
  have hz' : z ∈ ((hf x).domChart.extend 𝓘(ℝ, E₁)).target := by
    rw [OpenPartialHomeomorph.extend_target]; simpa using hz
  have h := (hf x).writtenInCharts hz'
  simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm] using h

variable (E₀) in
/-- target set -/
def Tgt (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k) :
    Set (E₀ × (Fin (k + 1) → F)) :=
  {p | p.1 ∈ (chartAt E₀ (π (f (x.1 0)))).target ∧ ∀ i,
    j ((chartAt E₀ (π (f (x.1 0)))).symm p.1) ∈ (hf (x.1 i)).codChart.source ∧
    (hf (x.1 i)).equiv.symm (J ((hf (x.1 i)).codChart (j ((chartAt E₀ (π (f (x.1 0)))).symm p.1))),
      p.2 i) ∈ (hf (x.1 i)).domChart.target}

variable (E₀) in
/-- raw inverse -/
def Ginv (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    (p : E₀ × (Fin (k + 1) → F)) : Fin (k + 1) → G₁ :=
  fun i => (hf (x.1 i)).domChart.symm ((hf (x.1 i)).equiv.symm
    (J ((hf (x.1 i)).codChart (j ((chartAt E₀ (π (f (x.1 0)))).symm p.1))), p.2 i))

variable (E₀) in
/-- forward map -/
def Fwd (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    (g : FS f j π k) : E₀ × (Fin (k + 1) → F) :=
  (chartAt E₀ (π (f (x.1 0))) (π (f (g.1 0))),
    fun i => ((hf (x.1 i)).equiv ((hf (x.1 i)).domChart (g.1 i))).2)

variable (E₀) in
/-- source set -/
def Src (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k) : Set (FS f j π k) :=
  {g | π (f (g.1 0)) ∈ (chartAt E₀ (π (f (x.1 0)))).source ∧
    ∀ i, g.1 i ∈ (hf (x.1 i)).domChart.source}

theorem Ginv_f (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    {p : E₀ × (Fin (k + 1) → F)} (hp : p ∈ Tgt E₀ hf x) (i : Fin (k + 1)) :
    f (Ginv E₀ hf x p i) = j ((chartAt E₀ (π (f (x.1 0)))).symm p.1) := by
  have h1 := written hf (x.1 i) ((hp.2 i).2)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  have hs : f (Ginv E₀ hf x p i) ∈ (hf (x.1 i)).codChart.source :=
    (hf (x.1 i)).source_subset_preimage_source
      ((hf (x.1 i)).domChart.map_target (hp.2 i).2)
  exact (hf (x.1 i)).codChart.injOn hs (hp.2 i).1 (J.injective h1)

theorem Ginv_mem (hπj : ∀ y, π (j y) = y)
    (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    {p : E₀ × (Fin (k + 1) → F)} (hp : p ∈ Tgt E₀ hf x) : Ginv E₀ hf x p ∈ FS f j π k := by
  intro i
  rw [Ginv_f hf x hp i, Ginv_f hf x hp 0, hπj]

theorem Fwd_pair (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    {g : FS f j π k} (hg : g ∈ Src E₀ hf x) (i : Fin (k + 1)) :
    (J ((hf (x.1 i)).codChart (j (π (f (g.1 0))))),
      ((hf (x.1 i)).equiv ((hf (x.1 i)).domChart (g.1 i))).2) =
      (hf (x.1 i)).equiv ((hf (x.1 i)).domChart (g.1 i)) := by
  refine Prod.ext ?_ rfl
  have h1 := written hf (x.1 i) ((hf (x.1 i)).domChart.map_source (hg.2 i))
  rw [(hf (x.1 i)).domChart.left_inv (hg.2 i)] at h1
  simp only
  rw [← h1, ← g.2 i]

theorem Fwd_mem (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k)
    {g : FS f j π k} (hg : g ∈ Src E₀ hf x) : Fwd E₀ hf x g ∈ Tgt E₀ hf x := by
  have hl : (chartAt E₀ (π (f (x.1 0)))).symm (Fwd E₀ hf x g).1 = π (f (g.1 0)) :=
    (chartAt E₀ (π (f (x.1 0)))).left_inv hg.1
  refine ⟨(chartAt E₀ (π (f (x.1 0)))).map_source hg.1, fun i => ⟨?_, ?_⟩⟩
  · rw [hl, ← g.2 i]
    exact (hf (x.1 i)).source_subset_preimage_source (hg.2 i)
  · rw [hl]
    show (hf (x.1 i)).equiv.symm (J ((hf (x.1 i)).codChart (j (π (f (g.1 0))))),
      ((hf (x.1 i)).equiv ((hf (x.1 i)).domChart (g.1 i))).2) ∈ _
    rw [Fwd_pair hf x hg i, ContinuousLinearEquiv.symm_apply_apply]
    exact (hf (x.1 i)).domChart.map_source (hg.2 i)

open Classical in
variable (E₀) in
/-- inverse into the subtype -/
def Inv (hπj : ∀ y, π (j y) = y) (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f)
    (x : FS f j π k) (p : E₀ × (Fin (k + 1) → F)) : FS f j π k :=
  if h : p ∈ Tgt E₀ hf x then ⟨Ginv E₀ hf x p, Ginv_mem hπj hf x h⟩ else x

theorem Inv_val (hπj : ∀ y, π (j y) = y) (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f)
    (x : FS f j π k) {p : E₀ × (Fin (k + 1) → F)} (hp : p ∈ Tgt E₀ hf x) :
    (Inv E₀ hπj hf x p).1 = Ginv E₀ hf x p := by
  simp [Inv, hp]

theorem src_open (hfc : Continuous f) (hπ : Continuous π)
    (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k) :
    IsOpen (Src E₀ hf x) := by
  have e : Src E₀ hf x = (fun g : FS f j π k => π (f (g.1 0))) ⁻¹'
      (chartAt E₀ (π (f (x.1 0)))).source ∩
      ⋂ i, (fun g : FS f j π k => g.1 i) ⁻¹' (hf (x.1 i)).domChart.source := by
    ext g; simp [Src]
  rw [e]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_)
  · exact (chartAt E₀ (π (f (x.1 0)))).open_source.preimage
      (hπ.comp (hfc.comp ((continuous_apply 0).comp continuous_subtype_val)))
  · exact (hf (x.1 i)).domChart.open_source.preimage
      ((continuous_apply i).comp continuous_subtype_val)

theorem tgt_open (hjc : Continuous j)
    (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (x : FS f j π k) :
    IsOpen (Tgt E₀ hf x) := by
  set c := chartAt E₀ (π (f (x.1 0)))
  set U0 : Set (E₀ × (Fin (k + 1) → F)) := c.target ×ˢ univ
  have hU0 : IsOpen U0 := c.open_target.prod isOpen_univ
  have hc0 : ContinuousOn (fun p : E₀ × (Fin (k + 1) → F) => j (c.symm p.1)) U0 :=
    hjc.comp_continuousOn (c.continuousOn_symm.comp continuous_fst.continuousOn
      (fun p hp => hp.1))
  have hU1 : ∀ i, IsOpen (U0 ∩ (fun p : E₀ × (Fin (k + 1) → F) => j (c.symm p.1)) ⁻¹'
      (hf (x.1 i)).codChart.source) := fun i =>
    hc0.isOpen_inter_preimage hU0 (hf (x.1 i)).codChart.open_source
  have hU2 : ∀ i, IsOpen ((U0 ∩ (fun p : E₀ × (Fin (k + 1) → F) => j (c.symm p.1)) ⁻¹'
      (hf (x.1 i)).codChart.source) ∩ (fun p : E₀ × (Fin (k + 1) → F) =>
        (hf (x.1 i)).equiv.symm (J ((hf (x.1 i)).codChart (j (c.symm p.1))), p.2 i)) ⁻¹'
      (hf (x.1 i)).domChart.target) := by
    intro i
    refine ContinuousOn.isOpen_inter_preimage ?_ (hU1 i) (hf (x.1 i)).domChart.open_target
    refine (hf (x.1 i)).equiv.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact J.continuous.comp_continuousOn ((hf (x.1 i)).codChart.continuousOn.comp
        (hc0.mono inter_subset_left) (fun p hp => hp.2))
    · exact ((continuous_apply i).comp continuous_snd).continuousOn
  have e : Tgt E₀ hf x = U0 ∩ ⋂ i, ((U0 ∩ (fun p : E₀ × (Fin (k + 1) → F) => j (c.symm p.1)) ⁻¹'
      (hf (x.1 i)).codChart.source) ∩ (fun p : E₀ × (Fin (k + 1) → F) =>
        (hf (x.1 i)).equiv.symm (J ((hf (x.1 i)).codChart (j (c.symm p.1))), p.2 i)) ⁻¹'
      (hf (x.1 i)).domChart.target) := by
    ext p
    simp only [Tgt, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, U0, mem_prod,
      mem_univ, and_true, c]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => ⟨⟨h1, (h2 i).1⟩, (h2 i).2⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => ⟨(h2 i).1.2, (h2 i).2⟩⟩
  rw [e]
  exact hU0.inter (isOpen_iInter_of_finite hU2)

variable (E₀) in
/-- the chart -/
def chartS (hfc : Continuous f) (hπ : Continuous π) (hjc : Continuous j)
    (hπj : ∀ y, π (j y) = y) (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f)
    (x : FS f j π k) : OpenPartialHomeomorph (FS f j π k) (E₀ × (Fin (k + 1) → F)) where
  toFun := Fwd E₀ hf x
  invFun := Inv E₀ hπj hf x
  source := Src E₀ hf x
  target := Tgt E₀ hf x
  map_source' := fun g hg => Fwd_mem hf x hg
  map_target' := by
    intro p hp
    refine ⟨?_, fun i => ?_⟩
    · rw [Inv_val hπj hf x hp, Ginv_f hf x hp 0, hπj]
      exact (chartAt E₀ (π (f (x.1 0)))).map_target hp.1
    · rw [Inv_val hπj hf x hp]
      exact (hf (x.1 i)).domChart.map_target (hp.2 i).2
  left_inv' := by
    intro g hg
    apply Subtype.ext
    rw [Inv_val hπj hf x (Fwd_mem hf x hg)]
    funext i
    have hl : (chartAt E₀ (π (f (x.1 0)))).symm (Fwd E₀ hf x g).1 = π (f (g.1 0)) :=
      (chartAt E₀ (π (f (x.1 0)))).left_inv hg.1
    simp only [Ginv]
    rw [hl]
    show (hf (x.1 i)).domChart.symm ((hf (x.1 i)).equiv.symm
      (J ((hf (x.1 i)).codChart (j (π (f (g.1 0))))),
        ((hf (x.1 i)).equiv ((hf (x.1 i)).domChart (g.1 i))).2)) = g.1 i
    rw [Fwd_pair hf x hg i, ContinuousLinearEquiv.symm_apply_apply,
      (hf (x.1 i)).domChart.left_inv (hg.2 i)]
  right_inv' := by
    intro p hp
    have hv := Inv_val hπj hf x hp
    simp only [Fwd, hv]
    refine Prod.ext ?_ ?_
    · simp only
      rw [Ginv_f hf x hp 0, hπj, (chartAt E₀ (π (f (x.1 0)))).right_inv hp.1]
    · funext i
      simp only [Ginv]
      rw [(hf (x.1 i)).domChart.right_inv (hp.2 i).2, ContinuousLinearEquiv.apply_symm_apply]
  open_source := src_open hfc hπ hf x
  open_target := tgt_open hjc hf x
  continuousOn_toFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (chartAt E₀ (π (f (x.1 0)))).continuousOn.comp
        (hπ.comp (hfc.comp ((continuous_apply 0).comp continuous_subtype_val))).continuousOn
        (fun g hg => hg.1)
    · refine continuousOn_pi.2 fun i => ?_
      refine (continuous_snd.comp (hf (x.1 i)).equiv.continuous).comp_continuousOn ?_
      exact (hf (x.1 i)).domChart.continuousOn.comp
        ((continuous_apply i).comp continuous_subtype_val).continuousOn
        (fun g hg => hg.2 i)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := Ginv E₀ hf x) ?_ (fun p hp => Inv_val hπj hf x hp)
    refine continuousOn_pi.2 fun i => ?_
    set c := chartAt E₀ (π (f (x.1 0)))
    have hc0 : ContinuousOn (fun p : E₀ × (Fin (k + 1) → F) => j (c.symm p.1)) (Tgt E₀ hf x) :=
      hjc.comp_continuousOn (c.continuousOn_symm.comp continuous_fst.continuousOn
        (fun p hp => hp.1))
    refine (hf (x.1 i)).domChart.continuousOn_symm.comp ?_ (fun p hp => (hp.2 i).2)
    refine (hf (x.1 i)).equiv.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact J.continuous.comp_continuousOn ((hf (x.1 i)).codChart.continuousOn.comp
        hc0 (fun p hp => (hp.2 i).1))
    · exact ((continuous_apply i).comp continuous_snd).continuousOn

end

end OMA.X185w3A

namespace OMA.X185w3A

open Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

theorem cd_of_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph E E} (h : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)) :
    ContDiffOn ℝ ∞ e e.source := by
  have := (mem_groupoid_of_pregroupoid.mp h).1
  simpa [contDiffPregroupoid] using this

variable {E₀ E₁ F EN HN : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {G₀ G₁ N : Type} [TopologicalSpace G₀] [ChartedSpace E₀ G₀]
  [TopologicalSpace G₁] [ChartedSpace E₁ G₁]
  [TopologicalSpace N] [ChartedSpace HN N]
  {f : G₁ → N} {j : G₀ → N} {π : N → G₀} {k : ℕ}

variable (E₀) in
/-- the charted space structure -/
def csS (hfc : Continuous f) (hπ : Continuous π) (hjc : Continuous j)
    (hπj : ∀ y, π (j y) = y) (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) :
    ChartedSpace (E₀ × (Fin (k + 1) → F)) (FS f j π k) where
  atlas := range (chartS E₀ hfc hπ hjc hπj hf)
  chartAt := chartS E₀ hfc hπ hjc hπj hf
  mem_chart_source := fun x =>
    ⟨mem_chart_source E₀ _, fun i => (hf (x.1 i)).mem_domChart_source⟩
  chart_mem_atlas := fun x => mem_range_self x

theorem trans_smooth [IsManifold 𝓘(ℝ, E₀) ∞ G₀] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
    [IsManifold J ∞ N] (hj : ContMDiff 𝓘(ℝ, E₀) J ∞ j)
    (hfc : Continuous f) (hπ : Continuous π) (hjc : Continuous j)
    (hπj : ∀ y, π (j y) = y) (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f)
    (x x' : FS f j π k) :
    ContDiffOn ℝ ∞ ((chartS E₀ hfc hπ hjc hπj hf x).symm ≫ₕ (chartS E₀ hfc hπ hjc hπj hf x'))
      ((chartS E₀ hfc hπ hjc hπj hf x).symm ≫ₕ (chartS E₀ hfc hπ hjc hπj hf x')).source := by
  set e := chartS E₀ hfc hπ hjc hπj hf x
  set e' := chartS E₀ hfc hπ hjc hπj hf x'
  set c := chartAt E₀ (π (f (x.1 0)))
  set c' := chartAt E₀ (π (f (x'.1 0)))
  set D := (e.symm ≫ₕ e').source
  have hD : ∀ p ∈ D, p ∈ Tgt E₀ hf x ∧ Inv E₀ hπj hf x p ∈ Src E₀ hf x' := by
    intro p hp
    change p ∈ (e.symm ≫ₕ e').source at hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
    exact ⟨hp.1, hp.2⟩
  have hbase : ∀ p ∈ D, π (f (Ginv E₀ hf x p 0)) = c.symm p.1 := by
    intro p hp
    rw [Ginv_f hf x (hD p hp).1 0, hπj]
  have hform : ∀ p ∈ D, (e.symm ≫ₕ e') p = (c' (c.symm p.1), fun i =>
      ((hf (x'.1 i)).equiv ((hf (x'.1 i)).domChart ((hf (x.1 i)).domChart.symm
        ((hf (x.1 i)).equiv.symm (J ((hf (x.1 i)).codChart (j (c.symm p.1))), p.2 i))))).2) := by
    intro p hp
    have hv := Inv_val hπj hf x (hD p hp).1
    show Fwd E₀ hf x' (Inv E₀ hπj hf x p) = _
    simp only [Fwd, hv]
    rw [hbase p hp]
    rfl
  refine ContDiffOn.congr ?_ hform
  refine ContDiffOn.prodMk ?_ ?_
  · -- base coordinate change
    have hcc : ContDiffOn ℝ ∞ (c.symm ≫ₕ c') (c.symm ≫ₕ c').source :=
      cd_of_mem (HasGroupoid.compatible (chart_mem_atlas E₀ _) (chart_mem_atlas E₀ _))
    refine hcc.comp contDiffOn_fst ?_
    intro p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(hD p hp).1.1, ?_⟩
    have := (hD p hp).2.1
    rw [Inv_val hπj hf x (hD p hp).1, hbase p hp] at this
    exact this
  · refine contDiffOn_pi.2 fun i => ?_
    set φ := (hf (x.1 i)).domChart
    set φ' := (hf (x'.1 i)).domChart
    set ψ := (hf (x.1 i)).codChart
    set L := (hf (x.1 i)).equiv
    set L' := (hf (x'.1 i)).equiv
    have hφφ : ContDiffOn ℝ ∞ (φ.symm ≫ₕ φ') (φ.symm ≫ₕ φ').source :=
      cd_of_mem (IsManifold.compatible_of_mem_maximalAtlas
        (hf (x.1 i)).domChart_mem_maximalAtlas (hf (x'.1 i)).domChart_mem_maximalAtlas)
    -- smoothness of the base point written in the chart ψ
    have hW : ContDiffOn ℝ ∞ (fun a => J (ψ (j (c.symm a))))
        (c.target ∩ c.symm ⁻¹' (j ⁻¹' ψ.source)) := by
      have h1 := (contMDiffOn_iff_of_mem_maximalAtlas' (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E₀)) (n := ∞) (π (f (x.1 0))))
        (hf (x.1 i)).codChart_mem_maximalAtlas (s := c.source ∩ j ⁻¹' ψ.source)
        inter_subset_left (fun y hy => hy.2)).1 hj.contMDiffOn
      rw [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.extend_coe] at h1
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp] at h1
      rw [c.image_source_inter_eq'] at h1
      exact h1
    have hin : ContDiffOn ℝ ∞ (fun p : E₀ × (Fin (k + 1) → F) =>
        L.symm (J (ψ (j (c.symm p.1))), p.2 i)) D := by
      refine L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
      · refine hW.comp contDiffOn_fst ?_
        intro p hp
        exact ⟨(hD p hp).1.1, ((hD p hp).1.2 i).1⟩
      · exact ((contDiff_apply ℝ F i).comp contDiff_snd).contDiffOn
    have hmid : ContDiffOn ℝ ∞ (fun p : E₀ × (Fin (k + 1) → F) =>
        (φ.symm ≫ₕ φ') (L.symm (J (ψ (j (c.symm p.1))), p.2 i))) D := by
      refine hφφ.comp hin ?_
      intro p hp
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨((hD p hp).1.2 i).2, ?_⟩
      have := (hD p hp).2.2 i
      rw [Inv_val hπj hf x (hD p hp).1] at this
      exact this
    exact (contDiff_snd.comp L'.contDiff).comp_contDiffOn hmid

theorem general [IsManifold 𝓘(ℝ, E₀) ∞ G₀] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
    [IsManifold J ∞ N] (hj : ContMDiff 𝓘(ℝ, E₀) J ∞ j)
    (hπ : Continuous π) (hπj : ∀ y, π (j y) = y)
    (hf : IsSubmersionOfComplement F 𝓘(ℝ, E₁) J ∞ f) (k : ℕ) :
    ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F)) (FS f j π k)),
      IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞ (FS f j π k) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).contMDiffAt.continuousAt
  have hjc : Continuous j := hj.continuous
  letI := csS E₀ (k := k) hfc hπ hjc hπj hf
  refine ⟨this, isManifold_of_contDiffOn _ _ _ ?_⟩
  rintro e e' ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ]
  exact trans_smooth hj hfc hπ hjc hπj hf x x'

end

end OMA.X185w3A

namespace OMA.X185w3A

open Set Manifold
open scoped ContDiff Manifold Topology

theorem part2 : ∀ {E₀ E₁ F G₀ G₁ : Type}
      [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [IsManifold 𝓘(ℝ, E₀) ∞ G₀]
      [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
      (s t : G₁ → G₀),
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E₁) (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀)) ∞
        (fun a => (s a, t a)) →
      ∀ k : ℕ,
        ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F))
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}),
          IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)} := by
  intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t hf k
  have e : {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)} =
      FS (fun a => (s a, t a)) (fun y : G₀ => (y, y)) Prod.fst k := by
    ext g
    simp only [FS, mem_setOf_eq, Prod.mk.injEq]
    constructor
    · intro h i; exact ⟨(h i).2, (h i).1.symm.trans (h i).2⟩
    · intro h i; exact ⟨(h i).1.trans (h i).2.symm, (h i).1⟩
  rw [e]
  exact general (contMDiff_id.prodMk contMDiff_id) continuous_fst (fun y => rfl) hf k

theorem part3 : ∀ {E₀ E₁ F G₀ G₁ : Type}
      [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [IsManifold 𝓘(ℝ, E₀) ∞ G₀]
      [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
      (s t : G₁ → G₀),
      s = t →
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E₁) 𝓘(ℝ, E₀) ∞ s →
      ∀ k : ℕ,
        ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F))
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}),
          IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)} := by
  intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t hst hf k
  subst hst
  have e : {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = s (g i) ∧ s (g i) = s (g 0)} =
      FS s (fun y : G₀ => y) (fun y : G₀ => y) k := by
    ext g
    simp [FS]
  rw [e]
  exact general (J := 𝓘(ℝ, E₀)) contMDiff_id continuous_id (fun y => rfl) hf k

end OMA.X185w3A

namespace OMA.X185w3A

open Set Filter
open scoped Topology

theorem no_tripod {δ c : ℝ} (hδ : 0 < δ) (f : Fin 3 → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 δ)) (h0 : ∀ i, f i 0 = c)
    (hdisj : ∀ i i', i ≠ i' → ∀ s ∈ Icc 0 δ, ∀ s' ∈ Icc 0 δ, f i s = f i' s' → s = 0 ∧ s' = 0) :
    False := by
  have hδm : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  -- two paths ending on the same side give a contradiction
  have two : ∀ i i', i ≠ i' → c < f i δ → f i δ ≤ f i' δ → False := by
    intro i i' hne h1 h2
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hδ.le (hc i')
      (⟨by rw [h0]; exact h1.le, h2⟩ : f i δ ∈ Icc (f i' 0) (f i' δ))
    have := (hdisj i' i (Ne.symm hne) s hs δ hδm hfs).2
    exact hδ.ne' this
  have two' : ∀ i i', i ≠ i' → f i δ < c → f i' δ ≤ f i δ → False := by
    intro i i' hne h1 h2
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hδ.le (hc i')
      (⟨h2, by rw [h0]; exact h1.le⟩ : f i δ ∈ Icc (f i' δ) (f i' 0))
    have := (hdisj i' i (Ne.symm hne) s hs δ hδm hfs).2
    exact hδ.ne' this
  have pair : ∀ i i', i ≠ i' → ((c < f i δ ∧ c < f i' δ) ∨ (f i δ < c ∧ f i' δ < c)) → False := by
    intro i i' hne h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total (f i δ) (f i' δ) with h | h
      · exact two i i' hne h1 h
      · exact two i' i (Ne.symm hne) h2 h
    · rcases le_total (f i δ) (f i' δ) with h | h
      · exact two' i' i (Ne.symm hne) h2 h
      · exact two' i i' hne h1 h
  have hne : ∀ i, f i δ ≠ c := by
    intro i h
    obtain ⟨i', hi'⟩ : ∃ i', i ≠ i' := ⟨i + 1, by fin_cases i <;> decide⟩
    have := (hdisj i i' hi' δ hδm 0 h0m (by rw [h, h0])).1
    exact hδ.ne' this
  rcases lt_or_gt_of_ne (hne 0) with a | a <;>
  rcases lt_or_gt_of_ne (hne 1) with b | b <;>
  rcases lt_or_gt_of_ne (hne 2) with d | d
  all_goals first
    | exact pair 0 1 (by decide) (Or.inl ⟨by assumption, by assumption⟩)
    | exact pair 0 1 (by decide) (Or.inr ⟨by assumption, by assumption⟩)
    | exact pair 0 2 (by decide) (Or.inl ⟨by assumption, by assumption⟩)
    | exact pair 0 2 (by decide) (Or.inr ⟨by assumption, by assumption⟩)
    | exact pair 1 2 (by decide) (Or.inl ⟨by assumption, by assumption⟩)
    | exact pair 1 2 (by decide) (Or.inr ⟨by assumption, by assumption⟩)

end OMA.X185w3A

namespace OMA.X185w3A

open Set Filter
open scoped Topology

/-- the 1-sector space -/
abbrev YS : Set (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
    (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}

noncomputable section

/-- vector builder -/
def vec (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

theorem vec0 (a b c : ℝ) : (vec a b c : EuclideanSpace ℝ (Fin 3)) 0 = a := by simp [vec]
theorem vec1 (a b c : ℝ) : (vec a b c : EuclideanSpace ℝ (Fin 3)) 1 = b := by simp [vec]
theorem vec2 (a b c : ℝ) : (vec a b c : EuclideanSpace ℝ (Fin 3)) 2 = c := by simp [vec]

theorem norm3 (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp

theorem vec_mem (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    vec a b c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm3, vec0, vec1, vec2, h, Real.sqrt_one]

/-- coefficients -/
def cb : Fin 3 → ℝ := ![1, -1, 0]
/-- coefficients -/
def cc : Fin 3 → ℝ := ![0, 0, 1]

theorem cbc (i : Fin 3) : cb i ^ 2 + cc i ^ 2 = 1 := by
  fin_cases i <;> simp [cb, cc]

/-- the paths on the sphere -/
def Ppath (i : Fin 3) (s : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec (Real.cos s) (cb i * Real.sin s) (cc i * Real.sin s), vec_mem _ _ _ (by
    have := cbc i
    have h2 := Real.cos_sq_add_sin_sq s
    linear_combination (Real.sin s) ^ 2 * this + h2)⟩

/-- the paths in `YS` -/
def gam (i : Fin 3) (s : ℝ) : YS :=
  ⟨((1 : Circle), Ppath i s), by simp⟩

theorem gam_cont (i : Fin 3) : Continuous (gam i) := by
  apply Continuous.subtype_mk
  refine continuous_const.prodMk (Continuous.subtype_mk ?_ _)
  unfold vec; fun_prop

theorem gam_zero (i : Fin 3) : gam i 0 = gam 0 0 := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [gam, Ppath]

theorem sin_eq_zero_small {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : Real.sin s = 0) : s = 0 := by
  rcases eq_or_lt_of_le hs.1 with h1 | h1
  · exact h1.symm
  · have := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [hs.2, Real.pi_gt_three])
    linarith

theorem sin_nonneg_small {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin s :=
  Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three])

theorem gam_disj (i i' : Fin 3) (hne : i ≠ i') {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : gam i s = gam i' s') : s = 0 ∧ s' = 0 := by
  have h1 := congrArg (fun y : YS => (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 1) h
  have h2 := congrArg (fun y : YS => (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2) h
  simp only [gam, Ppath, vec1, vec2] at h1 h2
  have a := sin_nonneg_small hs
  have b := sin_nonneg_small hs'
  have key : Real.sin s = 0 ∧ Real.sin s' = 0 := by
    fin_cases i <;> fin_cases i' <;> simp [cb, cc] at hne h1 h2 ⊢ <;>
      first
      | exact ⟨h1, h2.symm⟩
      | exact ⟨by linarith, by linarith⟩
  exact ⟨sin_eq_zero_small hs key.1, sin_eq_zero_small hs' key.2⟩

theorem gam_self (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (h : gam 0 s = gam 0 0) : s = 0 := by
  have h1 := congrArg (fun y : YS => (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 1) h
  simp only [gam, Ppath, vec1] at h1
  simp [cb] at h1
  exact sin_eq_zero_small hs h1

theorem small_delta (P : ℝ → Prop) (hP : ∀ᶠ s in 𝓝 (0 : ℝ), P s) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Icc 0 δ, P s := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun s hs => h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  have := min_le_left (ε / 2) 1
  linarith [hs.2]

theorem case_le1 {d : ℕ} (hd : d ≤ 1) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) YS) :
    False := by
  set x1 : YS := gam 0 0
  set e := cs.chartAt x1
  have hx1 : x1 ∈ e.source := cs.mem_chart_source x1
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, gam i s ∈ e.source := by
    refine Filter.eventually_all.2 fun i => ?_
    exact (gam_cont i).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by rw [gam_zero]; exact hx1))
  obtain ⟨δ, hδ, hδ1, hδs⟩ := small_delta _ hev
  have hI : ∀ s ∈ Icc 0 δ, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hδ1⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
  · -- dimension zero
    have heq : e (gam 0 δ) = e (gam 0 0) := Subsingleton.elim _ _
    have := e.injOn (hδs δ ⟨hδ.le, le_rfl⟩ 0) hx1 heq
    exact hδ.ne' (gam_self δ (hI δ ⟨hδ.le, le_rfl⟩) this)
  · -- dimension one
    refine no_tripod hδ (fun i s => (e (gam i s) : EuclideanSpace ℝ (Fin 1)) 0) ?_ ?_ ?_
      (c := (e x1 : EuclideanSpace ℝ (Fin 1)) 0)
    · intro i
      have hc : ContinuousOn (fun y => (e y : EuclideanSpace ℝ (Fin 1)) 0) e.source :=
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0).comp_continuousOn
          e.continuousOn
      exact hc.comp (gam_cont i).continuousOn (fun s hs => hδs s hs i)
    · intro i; simp only; rw [gam_zero]
    · intro i i' hne s hs s' hs' h
      have h' : e (gam i s) = e (gam i' s') := by
        ext k; fin_cases k; exact h
      exact gam_disj i i' hne (hI s hs) (hI s' hs') (e.injOn (hδs s hs i) (hδs s' hs' i') h')

end

end OMA.X185w3A

namespace OMA.X185w3A

open Set Filter
open scoped Topology

noncomputable section

/-- the north pole point -/
def x0 : YS := ⟨((-1 : Circle), ⟨vec 0 0 1, vec_mem 0 0 1 (by norm_num)⟩), by
  simp [vec0, vec1]⟩

/-- the arc region -/
def Oset : Set YS := {y | (y.1.1 : ℂ).re < 0 ∧ 0 < (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2}

theorem cont_re : Continuous (fun y : YS => (y.1.1 : ℂ).re) := by
  exact Complex.continuous_re.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem cont_im : Continuous (fun y : YS => (y.1.1 : ℂ).im) := by
  exact Complex.continuous_im.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem cont_p2 : Continuous (fun y : YS => (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2) := by
  have : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 := by fun_prop
  exact this.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

theorem Oset_open : IsOpen Oset :=
  (isOpen_lt cont_re continuous_const).inter (isOpen_lt continuous_const cont_p2)

theorem x0_mem : x0 ∈ Oset := by
  refine ⟨?_, ?_⟩
  · simp [x0]
  · show (0 : ℝ) < vec 0 0 1 2
    rw [vec2]; norm_num

theorem axis {y : YS} (hy : (y.1.1 : ℂ).re < 0) :
    (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
  obtain ⟨h1, h2⟩ := y.2
  set re := (y.1.1 : ℂ).re
  set im := (y.1.1 : ℂ).im
  set p0 := (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 0
  set p1 := (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 1
  have hsum : (re - 1) * (p0 ^ 2 + p1 ^ 2) = 0 := by linear_combination p0 * h1 + p1 * h2
  have hs : p0 ^ 2 + p1 ^ 2 = 0 := by
    rcases mul_eq_zero.1 hsum with h | h
    · linarith
    · exact h
  constructor <;> nlinarith [sq_nonneg p0, sq_nonneg p1]

theorem sph_sum (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 p.2
  rw [norm3] at h
  have h0 : 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by positivity
  rw [← Real.sqrt_eq_one]; exact h

theorem circ_sum (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this; nlinarith

theorem O_inj {y y' : YS} (hy : y ∈ Oset) (hy' : y' ∈ Oset)
    (h : (y.1.1 : ℂ).im = (y'.1.1 : ℂ).im) : y = y' := by
  obtain ⟨a0, a1⟩ := axis hy.1
  obtain ⟨b0, b1⟩ := axis hy'.1
  have sa := sph_sum y.1.2
  have sb := sph_sum y'.1.2
  have ca := circ_sum y.1.1
  have cb' := circ_sum y'.1.1
  have hp2a : (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    rw [a0, a1] at sa; nlinarith [hy.2]
  have hp2b : (y'.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    rw [b0, b1] at sb; nlinarith [hy'.2]
  have hre : (y.1.1 : ℂ).re = (y'.1.1 : ℂ).re := by
    rw [h] at ca
    have : ((y.1.1 : ℂ).re - (y'.1.1 : ℂ).re) * ((y.1.1 : ℂ).re + (y'.1.1 : ℂ).re) = 0 := by
      linear_combination ca - cb'
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith [hy.1, hy'.1]
  apply Subtype.ext
  refine Prod.ext (Circle.ext (Complex.ext hre h)) (Subtype.ext ?_)
  ext k
  fin_cases k
  · simp only [Fin.zero_eta]; rw [a0, b0]
  · simp only [Fin.mk_one]; rw [a1, b1]
  · show (y.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2 = (y'.1.2.1 : EuclideanSpace ℝ (Fin 3)) 2
    rw [hp2a, hp2b]

theorem case_ge2 {d : ℕ} (hd : 2 ≤ d) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) YS) :
    False := by
  set e := cs.chartAt x0
  have hx0 : x0 ∈ e.source := cs.mem_chart_source x0
  set U := e.target ∩ e.symm ⁻¹' Oset
  have hU : IsOpen U := e.isOpen_inter_preimage_symm Oset_open
  have hxU : e x0 ∈ U := ⟨e.map_source hx0, by
    show e.symm (e x0) ∈ Oset
    rw [e.left_inv hx0]; exact x0_mem⟩
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set v : Fin 3 → EuclideanSpace ℝ (Fin d) :=
    ![EuclideanSpace.single i0 1, -EuclideanSpace.single i0 1, EuclideanSpace.single i1 1]
  set r : Fin 3 → ℝ → EuclideanSpace ℝ (Fin d) := fun i s => e x0 + s • v i
  have hr : ∀ i, Continuous (r i) := fun i => by fun_prop
  have hr0 : ∀ i, r i 0 = e x0 := fun i => by simp [r]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, r i s ∈ U := by
    refine Filter.eventually_all.2 fun i => ?_
    exact (hr i).continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hr0]; exact hxU))
  obtain ⟨δ, hδ, hδ1, hδs⟩ := small_delta _ hev
  refine no_tripod hδ (fun i s => ((e.symm (r i s)).1.1 : ℂ).im) ?_ ?_ ?_
    (c := ((e.symm (e x0)).1.1 : ℂ).im)
  · intro i
    exact (cont_im.comp_continuousOn e.continuousOn_symm).comp (hr i).continuousOn
      (fun s hs => (hδs s hs i).1)
  · intro i; beta_reduce; rw [hr0]
  · intro i i' hne s hs s' hs' h
    have h1 := O_inj (hδs s hs i).2 (hδs s' hs' i').2 h
    have h2 : r i s = r i' s' := e.symm.injOn (hδs s hs i).1 (hδs s' hs' i').1 h1
    have h3 : s • v i = s' • v i' := by simpa [r] using h2
    have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i0) h3
    have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i1) h3
    have hs0 := hs.1
    have hs0' := hs'.1
    fin_cases i <;> fin_cases i' <;>
      simp [v, hi01, hi01.symm] at hne c0 c1 ⊢ <;>
      first
      | exact ⟨c0, c1.symm⟩
      | exact ⟨by linarith, by linarith⟩

end

theorem part1 : ∀ d : ℕ,
      IsEmpty
        (ChartedSpace (EuclideanSpace ℝ (Fin d))
          {p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
            (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}) := by
  intro d
  refine ⟨fun cs => ?_⟩
  rcases le_or_gt d 1 with h | h
  · exact case_le1 h cs
  · exact case_ge2 h cs

end OMA.X185w3A

theorem OMA.solution : type_of% @OMA.S_mo_108830.main :=
  ⟨OMA.X185w3A.part1, OMA.X185w3A.part2, OMA.X185w3A.part3⟩
