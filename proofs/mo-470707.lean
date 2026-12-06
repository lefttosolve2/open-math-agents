import OMAStatements.S_mo_470707
import Mathlib

open OMA.S_mo_470707
open Bundle Set
open scoped Manifold ContDiff BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_470707.main := by
  classical
  intro E H M F _ _ _ _ I _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ γ s hs
  let b : unitInterval → Square := fun t => (t, 0)
  let e (t : unitInterval) := trivializationAt F (⇑γ *ᵖ V) (b t)
  have he (t : unitInterval) : MemTrivializationAtlas (e t) :=
    inferInstanceAs (MemTrivializationAtlas (trivializationAt F (⇑γ *ᵖ V) (b t)))
  have hb : Continuous b := continuous_id.prodMk continuous_const
  have hf : ContMDiff squareModel (𝓡∂ 1) ∞ (Prod.fst : Square → unitInterval) :=
    contMDiff_fst
  let O (t : unitInterval) : Set Square := (e t).baseSet ∩
    (fun y : Square => b y.1) ⁻¹' (e t).baseSet
  let U : Option unitInterval → Set Square :=
    fun i => i.elim {y : Square | y.2 ≠ 0} O
  have hU (i : Option unitInterval) : IsOpen (U i) := by
    cases i with
    | none => exact isOpen_ne_fun continuous_snd continuous_const
    | some i =>
      exact (e i).open_baseSet.inter ((e i).open_baseSet.preimage
        (hb.comp continuous_fst))
  have hcover : (univ : Set Square) ⊆ ⋃ i, U i := by
    rintro ⟨t, r⟩ _
    by_cases h : r = 0
    · subst r
      have ht : b t ∈ (e t).baseSet := mem_baseSet_trivializationAt F (⇑γ *ᵖ V) (b t)
      exact mem_iUnion.mpr ⟨some t, ⟨ht, ht⟩⟩
    · exact mem_iUnion.mpr ⟨none, h⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hKF : (univ : Set Square) ⊆ ⋃ i : K, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hK hx)
    obtain ⟨hKi, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hKi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate squareModel
    isClosed_univ (fun i : K => U i) (fun i => hU i) hKF
  let c (i t : unitInterval) : F := (e i (TotalSpace.mk' F (b t) (s t))).2
  let v (i : Option unitInterval) (y : Square) : (⇑γ *ᵖ V) y :=
    i.elim 0 (fun j => (e j).symm y (c j y.1))
  have hz : ContMDiff squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (0 : (⇑γ *ᵖ V) y)) :=
    contMDiff_zeroSection ℝ (⇑γ *ᵖ V)
  have hv (i : Option unitInterval) (y : Square) (hy : y ∈ U i) :
      ContMDiffAt squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
        (fun z => TotalSpace.mk' F z (v i z)) y := by
    cases i with
    | none => exact hz.contMDiffAt
    | some i =>
      have : MemTrivializationAtlas (e i) := he i
      have hy₀ : y ∈ (e i).baseSet := hy.1
      have hy₁ : b y.1 ∈ (e i).baseSet := hy.2
      have hb₁ : TotalSpace.mk' F (b y.1) (s y.1) ∈ (e i).source := by
        rw [(e i).source_eq]
        exact hy₁
      have hc : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, F) ∞ (c i) y.1 := by
        have hchart := ((e i).contMDiffOn (IB := squareModel) (n := ∞)).contMDiffAt
          ((e i).open_source.mem_nhds hb₁)
        exact (hchart.comp y.1 hs.contMDiffAt).snd
      let p (z : Square) : Square × F := (z, c i z.1)
      have hp : ContMDiffAt squareModel (squareModel.prod 𝓘(ℝ, F)) ∞ p y :=
        contMDiff_id.contMDiffAt.prodMk (hc.comp y hf.contMDiffAt)
      have hpy : p y ∈ (e i).target := by
        rw [(e i).target_eq]
        exact ⟨hy₀, mem_univ _⟩
      have hinv := ((e i).contMDiffOn_symm (IB := squareModel) (n := ∞)).contMDiffAt
        ((e i).open_target.mem_nhds hpy)
      refine (hinv.comp y hp).congr_of_eventuallyEq ?_
      filter_upwards [(e i).open_baseSet.mem_nhds hy₀] with z hz
      exact (e i).mk_symm hz _
  have hvb (i : Option unitInterval) (t : unitInterval) (ht : b t ∈ U i) :
      v i (b t) = s t := by
    cases i with
    | none => exact False.elim (ht rfl)
    | some i =>
      have ht₀ : b t ∈ (e i).baseSet := ht.1
      exact (e i).symm_apply_apply_mk ht₀ _
  let L (y z : Square) := (trivializationAt F (⇑γ *ᵖ V) y).linearMapAt ℝ z
  have hcoord (u : (z : Square) → (⇑γ *ᵖ V) z) (y : Square) :
      ContMDiffAt squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
          (fun z => TotalSpace.mk' F z (u z)) y ↔
        ContMDiffAt squareModel 𝓘(ℝ, F) ∞ (fun z => L y z (u z)) y := by
    let d := trivializationAt F (⇑γ *ᵖ V) y
    have hy : y ∈ d.baseSet := mem_baseSet_trivializationAt F (⇑γ *ᵖ V) y
    have heq : (fun z => L y z (u z)) =ᶠ[nhds y]
        (fun z => (d (TotalSpace.mk' F z (u z))).2) := by
      filter_upwards [d.open_baseSet.mem_nhds hy] with z hz
      change d.linearMapAt ℝ z (u z) = (d (TotalSpace.mk' F z (u z))).2
      rw [Trivialization.linearMapAt_apply, if_pos hz]
    rw [contMDiffAt_section]
    exact ⟨fun h => h.congr_of_eventuallyEq heq, fun h => h.congr_of_eventuallyEq heq.symm⟩
  let w (i : K) (y : Square) : (⇑γ *ᵖ V) y := ρ i y • v i y
  have hw (i : K) (y : Square) :
      ContMDiffAt squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
        (fun z => TotalSpace.mk' F z (w i z)) y := by
    by_cases hy : y ∈ U i
    · apply (hcoord _ y).2
      simp only [w, map_smul]
      exact (ρ.toFun i).contMDiff.contMDiffAt.smul ((hcoord _ y).1 (hv i y hy))
    · have hnot : y ∉ tsupport (ρ i) := fun h => hy (hρ i h)
      have hn : (tsupport (ρ i))ᶜ ∈ nhds y :=
        isClosed_closure.isOpen_compl.mem_nhds hnot
      refine hz.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hn] with z hz
      have hzero : ρ i z = 0 := by
        by_contra hn
        exact hz (subset_closure hn)
      simp [w, hzero]
  have hsum (A : Finset K) (y : Square) :
      ContMDiffAt squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
        (fun z => TotalSpace.mk' F z (∑ i ∈ A, w i z)) y := by
    induction A using Finset.induction_on with
    | empty => simpa using hz.contMDiffAt (x := y)
    | @insert i A hi ih =>
      apply (hcoord _ y).2
      simp only [Finset.sum_insert hi, map_add]
      exact ((hcoord _ y).1 (hw i y)).add ((hcoord _ y).1 ih)
  refine ⟨fun y => ∑ i : K, w i y, fun y => hsum Finset.univ y, ?_⟩
  intro t
  change (∑ i : K, w i (b t)) = s t
  calc
    (∑ i : K, w i (b t)) = ∑ i : K, ρ i (b t) • s t := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ht : b t ∈ U i
      · change ρ i (b t) • v i (b t) = ρ i (b t) • s t
        rw [hvb i t ht]
      · have hzero : ρ i (b t) = 0 := by
          by_contra hn
          exact ht (hρ i (subset_closure hn))
        simp [w, hzero]
    _ = s t := by
      rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
        ρ.sum_eq_one (mem_univ _), one_smul]
