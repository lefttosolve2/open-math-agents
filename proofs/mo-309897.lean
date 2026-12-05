import OMAStatements.S_mo_309897

-- Problem: Direct proof a property of hyperstonean spaces
-- Upstream: formal-conjectures statements/mo-309897.lean:0 (declaration OMA.S_mo_309897.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_309897 Filter Topology

namespace MO309897

private lemma interior_union_eq_empty {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAc : IsClosed A) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hOA : interior (A ∪ B) ∩ Aᶜ ⊆ B := by
    intro y hy
    rcases interior_subset hy.1 with hA | hB
    · exact (hy.2 hA).elim
    · exact hB
  have hOAc_empty : interior (A ∪ B) ∩ Aᶜ ⊆ ∅ := by
    rw [← hBi]
    exact interior_maximal hOA (isOpen_interior.inter hAc.isOpen_compl)
  have hO_sub_A : interior (A ∪ B) ⊆ A := by
    intro y hy
    by_contra hyA
    exact hOAc_empty ⟨hy, hyA⟩
  have hO_empty : interior (A ∪ B) ⊆ ∅ := by
    rw [← hAi]
    exact interior_maximal hO_sub_A isOpen_interior
  exact hO_empty hx

private lemma dense_compl_of_interior_eq_empty {X : Type*} [TopologicalSpace X] {W : Set X}
    (hWi : interior W = ∅) : Dense Wᶜ := by
  rw [dense_iff_inter_open]
  intro s hs hne
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsW : s ⊆ W := by
    intro y hy
    by_contra hyW
    have : y ∈ s ∩ Wᶜ := ⟨hy, hyW⟩
    rw [hemp] at this
    exact this
  have hs_empty : s ⊆ ∅ := by
    rw [← hWi]
    exact interior_maximal hsW hs
  obtain ⟨y, hy⟩ := hne
  exact hs_empty hy

private noncomputable def psi (y : ℝ) : ℝ := y / (1 + |y|)

private noncomputable def invPsi (t : ℝ) : ℝ := t / (1 - |t|)

private lemma psi_abs_lt_one (y : ℝ) : |psi y| < 1 := by
  have hpos : 0 < 1 + |y| := by positivity
  rw [psi, abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

private lemma psi_bounds (y : ℝ) : -1 < psi y ∧ psi y < 1 :=
  abs_lt.mp (psi_abs_lt_one y)

private lemma invPsi_psi (y : ℝ) : invPsi (psi y) = y := by
  have hpos : 0 < 1 + |y| := by positivity
  have habs : |psi y| = |y| / (1 + |y|) := by
    rw [psi, abs_div, abs_of_pos hpos]
  rw [invPsi, habs, psi]
  have h1 : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by
    field_simp
    ring
  rw [h1]
  field_simp

private lemma continuous_psi : Continuous psi :=
  continuous_id.div (continuous_const.add continuous_abs) (fun y => by positivity)

private lemma exists_continuous_ext {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {U : Set X} (hUo : IsOpen U) (hUd : Dense U) (φ : X → ℝ) (hφ : ContinuousOn φ U) :
    ∃ F : X → ℝ, Continuous F ∧ (∀ x, -1 ≤ F x ∧ F x ≤ 1) ∧ ∀ u ∈ U, F u = psi (φ u) := by
  let F₀ : X → ℝ := fun x => psi (φ x)
  have hF₀_cont : ContinuousOn F₀ U := continuous_psi.comp_continuousOn hφ
  let S : X → Set ℝ := fun x => {b : ℝ | ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ u ∈ V ∩ U, F₀ u ≤ b}
  have hS_ne : ∀ x, (S x).Nonempty := fun x =>
    ⟨1, Set.univ, isOpen_univ, trivial, fun u _ => le_of_lt (psi_bounds (φ u)).2⟩
  have hS_bdd : ∀ x, BddBelow (S x) := by
    intro x
    refine ⟨-1, ?_⟩
    rintro b ⟨V, hVo, hxV, hle⟩
    obtain ⟨u, huV, huU⟩ := hUd.inter_open_nonempty V hVo ⟨x, hxV⟩
    have h1 := (psi_bounds (φ u)).1
    have h2 := hle u ⟨huV, huU⟩
    linarith
  let F : X → ℝ := fun x => sInf (S x)
  have hF_bounds : ∀ x, -1 ≤ F x ∧ F x ≤ 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · refine le_csInf (hS_ne x) ?_
      rintro b ⟨V, hVo, hxV, hle⟩
      obtain ⟨u, huV, huU⟩ := hUd.inter_open_nonempty V hVo ⟨x, hxV⟩
      have h1 := (psi_bounds (φ u)).1
      have h2 := hle u ⟨huV, huU⟩
      linarith
    · exact csInf_le (hS_bdd x) ⟨Set.univ, isOpen_univ, trivial,
        fun u _ => le_of_lt (psi_bounds (φ u)).2⟩
  have hF_eq : ∀ u ∈ U, F u = F₀ u := by
    intro u hu
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hca : ContinuousAt F₀ u := hF₀_cont.continuousAt (hUo.mem_nhds hu)
      have hmem : {w | dist (F₀ w) (F₀ u) < ε} ∈ 𝓝 u :=
        Metric.tendsto_nhds.mp hca ε hε
      obtain ⟨V, hVsub, hVo, huV⟩ := mem_nhds_iff.mp hmem
      refine csInf_le (hS_bdd u) ⟨V, hVo, huV, ?_⟩
      intro w ⟨hwV, _⟩
      have hd : |F₀ w - F₀ u| < ε := by simpa [Real.dist_eq] using hVsub hwV
      linarith [(abs_lt.mp hd).2]
    · refine le_csInf (hS_ne u) ?_
      rintro b ⟨V, _, huV, hle⟩
      exact hle u ⟨huV, hu⟩
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hlt_top : F x < F x + ε := by linarith
    obtain ⟨b, ⟨V₁, hV₁o, hxV₁, hV₁le⟩, hb_lt⟩ := exists_lt_of_csInf_lt (hS_ne x) hlt_top
    set a₁ : ℝ := F x - ε / 2 with ha₁_def
    set a₂ : ℝ := F x - ε / 4 with ha₂_def
    let P : Set X := U ∩ F₀ ⁻¹' Set.Ioi a₂
    let O : Set X := U ∩ F₀ ⁻¹' Set.Iio a₁
    have hPo : IsOpen P := hF₀_cont.isOpen_inter_preimage hUo isOpen_Ioi
    have hOo : IsOpen O := hF₀_cont.isOpen_inter_preimage hUo isOpen_Iio
    have hxP : x ∈ closure P := by
      rw [mem_closure_iff]
      intro V hVo hxV
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have ha₂_mem : a₂ ∈ S x := by
        refine ⟨V, hVo, hxV, fun u ⟨huV, huU⟩ => ?_⟩
        by_contra hgt
        push Not at hgt
        have : u ∈ V ∩ P := ⟨huV, huU, hgt⟩
        rw [hemp] at this
        exact this
      have hle : F x ≤ a₂ := csInf_le (hS_bdd x) ha₂_mem
      linarith
    have hV₂o : IsOpen (closure P) := ExtremallyDisconnected.open_closure P hPo
    have hdisjPO : Disjoint P O := by
      refine Set.disjoint_left.mpr fun u huP huO => ?_
      have h1 : a₂ < F₀ u := huP.2
      have h2 : F₀ u < a₁ := huO.2
      linarith
    have hdisj : Disjoint (closure P) O := hdisjPO.closure_left hOo
    refine mem_nhds_iff.mpr ⟨V₁ ∩ closure P, ?_, hV₁o.inter hV₂o, ⟨hxV₁, hxP⟩⟩
    intro y ⟨hyV₁, hyV₂⟩
    change dist (F y) (F x) < ε
    rw [Real.dist_eq, abs_lt]
    have hupper : F y < F x + ε :=
      lt_of_le_of_lt (csInf_le (hS_bdd y) ⟨V₁, hV₁o, hyV₁, hV₁le⟩) hb_lt
    have hlower : a₁ ≤ F y := by
      refine le_csInf (hS_ne y) ?_
      rintro c ⟨Wy, hWyo, hyW, hWle⟩
      obtain ⟨u, ⟨huV₂, huW⟩, huU⟩ :=
        hUd.inter_open_nonempty (closure P ∩ Wy) (hV₂o.inter hWyo) ⟨y, hyV₂, hyW⟩
      have hu_not_O : u ∉ O := Set.disjoint_left.mp hdisj huV₂
      have ha₁_le : a₁ ≤ F₀ u := by
        by_contra hlt
        push Not at hlt
        exact hu_not_O ⟨huU, hlt⟩
      exact ha₁_le.trans (hWle u ⟨huW, huU⟩)
    constructor <;> linarith
  exact ⟨F, hF_cont, hF_bounds, hF_eq⟩

private lemma sub_of_extendsOn {X : Type*} [TopologicalSpace X] {W Z₁ Z₂ : Set X}
    {φ h₁ h₂ : X → ℝ} (hUd : Dense Wᶜ)
    (he₁ : ExtendsOn W φ Z₁ h₁) (he₂ : ExtendsOn W φ Z₂ h₂) : Z₁ ⊆ Z₂ := by
  intro p hp₁
  by_contra hp₂
  have hca₂ : ContinuousAt h₂ p := he₂.1.2.2.1.continuousAt (he₂.1.1.isOpen_compl.mem_nhds hp₂)
  have hmem₂ : {q | dist (h₂ q) (h₂ p) < 1} ∈ 𝓝 p :=
    Metric.tendsto_nhds.mp hca₂ 1 zero_lt_one
  obtain ⟨V₂, hV₂sub, hV₂o, hpV₂⟩ := mem_nhds_iff.mp hmem₂
  have ht₁ := Filter.tendsto_atTop.mp (he₁.1.2.2.2 p hp₁) (|h₂ p| + 2)
  obtain ⟨V₁, hV₁o, hpV₁, hV₁sub⟩ := mem_nhdsWithin.mp ht₁
  obtain ⟨q, ⟨hqV₁, hqV₂⟩, hqU⟩ :=
    hUd.inter_open_nonempty (V₁ ∩ V₂) (hV₁o.inter hV₂o) ⟨p, hpV₁, hpV₂⟩
  have hqZ₁ : q ∈ Z₁ᶜ := fun h => hqU (he₁.2.1 h)
  have hbig : |h₂ p| + 2 ≤ |h₁ q| := hV₁sub ⟨hqV₁, hqZ₁⟩
  have heq : h₁ q = h₂ q := (he₁.2.2 q hqU).trans (he₂.2.2 q hqU).symm
  have hsmall : |h₂ q - h₂ p| < 1 := by simpa [Real.dist_eq] using hV₂sub hqV₂
  have htri : |h₂ q| - |h₂ p| ≤ |h₂ q - h₂ p| := abs_sub_abs_le_abs_sub (h₂ q) (h₂ p)
  rw [heq] at hbig
  linarith

private lemma hasUniqueExtension_of_continuousOn {X : Type*} [TopologicalSpace X]
    [ExtremallyDisconnected X] {W : Set X} (hWc : IsClosed W) (hWi : interior W = ∅)
    (φ : X → ℝ) (hφ : ContinuousOn φ Wᶜ) : HasUniqueExtension W φ := by
  have hUo : IsOpen Wᶜ := hWc.isOpen_compl
  have hUd : Dense Wᶜ := dense_compl_of_interior_eq_empty hWi
  obtain ⟨F, hF_cont, hF_bounds, hF_eq⟩ := exists_continuous_ext hUo hUd φ hφ
  let Z : Set X := {x | |F x| = 1}
  let h : X → ℝ := fun x => invPsi (F x)
  have hF_abs_le : ∀ x, |F x| ≤ 1 := fun x => abs_le.mpr (hF_bounds x)
  have hZ_closed : IsClosed Z := isClosed_eq hF_cont.abs continuous_const
  have hZ_sub : Z ⊆ W := by
    intro x hx
    by_contra hxW
    have h1 : |F x| = 1 := hx
    rw [hF_eq x hxW] at h1
    linarith [psi_abs_lt_one (φ x)]
  have hZ_int : interior Z = ∅ :=
    Set.subset_eq_empty (interior_mono hZ_sub) hWi
  have hh_cont : ContinuousOn h Zᶜ := by
    refine hF_cont.continuousOn.div (continuousOn_const.sub hF_cont.abs.continuousOn) ?_
    intro x hx h0
    have hne : |F x| ≠ 1 := hx
    exact hne (by linarith)
  have hh_tendsto : ∀ p ∈ Z, Filter.Tendsto (fun q => |h q|) (nhdsWithin p Zᶜ) Filter.atTop := by
    intro p hp
    rw [Filter.tendsto_atTop]
    intro M
    let M' : ℝ := max M 1
    have hM'1 : 1 ≤ M' := le_max_right M 1
    have hMM' : M ≤ M' := le_max_left M 1
    have hden_pos : 0 < M' + 2 := by linarith
    let δ : ℝ := 1 / (M' + 2)
    have hδ_pos : 0 < δ := by positivity
    have hca : ContinuousAt (fun q => |F q|) p := hF_cont.abs.continuousAt
    have hmem : {q | dist |F q| |F p| < δ} ∈ 𝓝 p :=
      Metric.tendsto_nhds.mp hca δ hδ_pos
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.mp hmem
    refine mem_nhdsWithin.mpr ⟨V, hVo, hpV, ?_⟩
    intro q ⟨hqV, hqZc⟩
    have hlt1 : |F q| < 1 := lt_of_le_of_ne (hF_abs_le q) hqZc
    have hpos : 0 < 1 - |F q| := by linarith
    have habs_h : |h q| = |F q| / (1 - |F q|) := by
      simp only [h, invPsi, abs_div, abs_of_pos hpos]
    have hd : abs (|F q| - 1) < δ := by
      have hq : dist |F q| |F p| < δ := hVsub hqV
      rw [show |F p| = 1 from hp, Real.dist_eq] at hq
      exact hq
    have hsmall : 1 - |F q| < 1 / (M' + 2) := by
      have : 1 - |F q| < δ := by linarith [(abs_lt.mp hd).1]
      exact this
    have hmul : (1 - |F q|) * (M' + 2) < 1 := by
      have := (lt_div_iff₀ hden_pos).mp hsmall
      linarith
    have hkey : M' * (1 - |F q|) ≤ |F q| := by nlinarith
    have hdiv : M' ≤ |F q| / (1 - |F q|) := (le_div_iff₀ hpos).mpr hkey
    change M ≤ |h q|
    rw [habs_h]
    linarith
  have he : ExtendsOn W φ Z h := by
    refine ⟨⟨hZ_closed, hZ_int, hh_cont, hh_tendsto⟩, hZ_sub, ?_⟩
    intro x hxW
    simp only [h, hF_eq x hxW, invPsi_psi]
  refine ⟨Z, h, he, ?_⟩
  intro Z' h' he'
  have hZeq : Z' = Z :=
    Set.Subset.antisymm (sub_of_extendsOn hUd he' he) (sub_of_extendsOn hUd he he')
  refine ⟨hZeq, ?_⟩
  intro x hxZ
  have hxZ' : x ∉ Z' := hZeq ▸ hxZ
  by_contra hne
  let ε : ℝ := |h' x - h x| / 2
  have hε : 0 < ε := by
    have : 0 < |h' x - h x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    dsimp [ε]
    linarith
  have hca₁ : ContinuousAt h' x := he'.1.2.2.1.continuousAt (he'.1.1.isOpen_compl.mem_nhds hxZ')
  have hca₂ : ContinuousAt h x := he.1.2.2.1.continuousAt (he.1.1.isOpen_compl.mem_nhds hxZ)
  obtain ⟨V₁, hV₁sub, hV₁o, hxV₁⟩ := mem_nhds_iff.mp (Metric.tendsto_nhds.mp hca₁ ε hε)
  obtain ⟨V₂, hV₂sub, hV₂o, hxV₂⟩ := mem_nhds_iff.mp (Metric.tendsto_nhds.mp hca₂ ε hε)
  obtain ⟨q, ⟨hqV₁, hqV₂⟩, hqU⟩ :=
    hUd.inter_open_nonempty (V₁ ∩ V₂) (hV₁o.inter hV₂o) ⟨x, hxV₁, hxV₂⟩
  have hqeq : h' q = h q := (he'.2.2 q hqU).trans (he.2.2 q hqU).symm
  have hd₁ : |h' q - h' x| < ε := by simpa [Real.dist_eq] using hV₁sub hqV₁
  have hd₂ : |h q - h x| < ε := by simpa [Real.dist_eq] using hV₂sub hqV₂
  have htri : |h' x - h x| ≤ |h' x - h' q| + |h' q - h x| := abs_sub_le (h' x) (h' q) (h x)
  rw [abs_sub_comm (h' x) (h' q), hqeq] at htri
  rw [hqeq] at hd₁
  dsimp [ε] at hd₁ hd₂
  linarith

end MO309897

theorem OMA.solution : type_of% @OMA.S_mo_309897.main := by
  intro X _ _ _ _ _ Zf Zg f g hf hg
  have hWc : IsClosed (Zf ∪ Zg) := hf.1.union hg.1
  have hWi : interior (Zf ∪ Zg) = ∅ :=
    MO309897.interior_union_eq_empty hf.1 hf.2.1 hg.2.1
  have hsubf : (Zf ∪ Zg)ᶜ ⊆ Zfᶜ := fun x hx h => hx (Or.inl h)
  have hsubg : (Zf ∪ Zg)ᶜ ⊆ Zgᶜ := fun x hx h => hx (Or.inr h)
  have hf_on : ContinuousOn f (Zf ∪ Zg)ᶜ := hf.2.2.1.mono hsubf
  have hg_on : ContinuousOn g (Zf ∪ Zg)ᶜ := hg.2.2.1.mono hsubg
  exact ⟨MO309897.hasUniqueExtension_of_continuousOn hWc hWi _ (hf_on.add hg_on),
    MO309897.hasUniqueExtension_of_continuousOn hWc hWi _ (hf_on.mul hg_on)⟩
