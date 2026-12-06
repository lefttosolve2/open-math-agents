import OMAStatements.S_mo_46870
import Mathlib

open scoped InnerProductSpace

namespace OMA.P46870

lemma norm_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E)
    (hT : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) (u : T.domain) :
    ‖OMA.S_mo_46870.shift T u‖ ^ 2 = ‖T u‖ ^ 2 + ‖(u : E)‖ ^ 2 := by
  unfold OMA.S_mo_46870.shift
  have h1 := hT u u
  have h2 : ⟪(u : E), T u⟫_ℂ = (starRingEnd ℂ) ⟪T u, (u : E)⟫_ℂ := (inner_conj_symm (u : E) (T u)).symm
  have him : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
    have := congrArg Complex.im (h1.trans h2)
    simp only [Complex.conj_im] at this
    linarith
  have hre : RCLike.re ⟪T u, Complex.I • (u : E)⟫_ℂ = 0 := by
    rw [inner_smul_right]
    simp [him]
  rw [@norm_add_sq ℂ, hre, norm_smul, Complex.norm_I, one_mul]
  ring

lemma part_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E)
    (hc : T.IsClosable) (A C : E →L[ℂ] E) (h : OMA.S_mo_46870.CommutesUpTo T A C) :
    OMA.S_mo_46870.CommutesUpTo T.closure A C := by
  intro u
  let Φ : E × E →L[ℂ] E × E := (A.comp (ContinuousLinearMap.fst ℂ E E)).prod
    ((A.comp (ContinuousLinearMap.snd ℂ E E)) + C.comp (ContinuousLinearMap.fst ℂ E E))
  have hΦ : ∀ x ∈ T.graph, Φ x ∈ T.graph := by
    intro x hx
    rw [LinearPMap.mem_graph_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    obtain ⟨v, hv1, hv2⟩ := h y
    rw [LinearPMap.mem_graph_iff]
    refine ⟨v, ?_, ?_⟩
    · simp [Φ, hv1, ← hy1]
    · simp [Φ, hv2, ← hy1, ← hy2]
  have hmem : ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) := by
    rw [← Submodule.topologicalClosure_coe, hc.graph_closure_eq_closure_graph]
    exact LinearPMap.mem_graph _ u
  have hsub : closure (T.graph : Set (E × E)) ⊆ Φ ⁻¹' (T.graph.topologicalClosure : Set (E × E)) := by
    apply closure_minimal
    · intro x hx
      exact Submodule.le_topologicalClosure _ (hΦ x hx)
    · exact (Submodule.isClosed_topologicalClosure _).preimage Φ.continuous
  have hm := hsub hmem
  simp only [Set.mem_preimage, SetLike.mem_coe] at hm
  rw [hc.graph_closure_eq_closure_graph, LinearPMap.mem_graph_iff] at hm
  obtain ⟨v, hv1, hv2⟩ := hm
  exact ⟨v, by simpa [Φ] using hv1, by simpa [Φ, add_comm] using hv2⟩

lemma part_R {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗ.[ℂ] E) (hT : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hd : DenseRange (OMA.S_mo_46870.shift T)) :
    ∃ R : E →L[ℂ] E, (∀ u : T.domain, R (OMA.S_mo_46870.shift T u) = (u : E)) ∧
      (IsCompactOperator R ↔ TotallyBounded
        {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}) := by
  set sh : T.domain →ₗ[ℂ] E := T.toFun + Complex.I • T.domain.subtype with hsh
  have hshe : ∀ u, sh u = OMA.S_mo_46870.shift T u := fun u => rfl
  have hn := norm_shift T hT
  have hle : ∀ u : T.domain, ‖(u : E)‖ ≤ ‖sh u‖ := by
    intro u
    rw [hshe]
    have := hn u
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg ‖T u‖]
  have hinj : Function.Injective sh := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := hle u
    rw [hu, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  set D := LinearMap.range sh with hD
  let eqv := LinearEquiv.ofInjective sh hinj
  have heqv : ∀ u, ((eqv u : D) : E) = sh u := fun u => LinearEquiv.ofInjective_apply _ _
  let S0 : D →ₗ[ℂ] E := T.domain.subtype ∘ₗ eqv.symm.toLinearMap
  have hS0 : ∀ u : T.domain, S0 (eqv u) = u := by
    intro u
    simp [S0]
  have hS0b : ∀ y : D, ‖S0 y‖ ≤ 1 * ‖y‖ := by
    intro y
    obtain ⟨u, rfl⟩ := eqv.surjective y
    rw [hS0, one_mul]
    show ‖(u : E)‖ ≤ ‖((eqv u : D) : E)‖
    rw [heqv]
    exact hle u
  let S0c : D →L[ℂ] E := S0.mkContinuous 1 hS0b
  have hrange : Set.range D.subtypeL = Set.range (OMA.S_mo_46870.shift T) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨u, rfl⟩ := eqv.surjective y
      exact ⟨u, by rw [← hshe]; exact (heqv u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨eqv u, by rw [← hshe]; exact heqv u⟩
  have hdense : DenseRange D.subtypeL := by
    unfold DenseRange
    rw [hrange]
    exact hd
  have hui : IsUniformInducing D.subtypeL := isUniformInducing_val _
  let R : E →L[ℂ] E := S0c.extend D.subtypeL
  have hR : ∀ u : T.domain, R (OMA.S_mo_46870.shift T u) = (u : E) := by
    intro u
    have h1 : D.subtypeL (eqv u) = OMA.S_mo_46870.shift T u := by
      rw [← hshe]; exact heqv u
    have := ContinuousLinearMap.extend_eq S0c hdense hui (eqv u)
    rw [h1] at this
    show S0c.extend D.subtypeL _ = _
    rw [this]
    show S0 (eqv u) = u
    exact hS0 u
  refine ⟨R, hR, ?_⟩
  set B := Metric.ball (0 : E) 1 with hB
  set Ds := Set.range (OMA.S_mo_46870.shift T) with hDs
  have hS : {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} =
      R '' (B ∩ Ds) := by
    ext x
    constructor
    · rintro ⟨u, rfl, hu⟩
      refine ⟨OMA.S_mo_46870.shift T u, ⟨?_, u, rfl⟩, hR u⟩
      rw [hB, Metric.mem_ball, dist_zero_right]
      have := hn u
      by_contra hc
      push Not at hc
      nlinarith [norm_nonneg (OMA.S_mo_46870.shift T u)]
    · rintro ⟨y, ⟨hyB, u, rfl⟩, rfl⟩
      refine ⟨u, (hR u).symm, ?_⟩
      rw [hB, Metric.mem_ball, dist_zero_right] at hyB
      have := hn u
      have h0 := norm_nonneg (OMA.S_mo_46870.shift T u)
      nlinarith
  have hcl : closure (R '' B) = closure (R '' (B ∩ Ds)) := by
    apply subset_antisymm
    · apply closure_minimal _ isClosed_closure
      calc R '' B ⊆ R '' closure (B ∩ Ds) :=
            Set.image_mono (Dense.open_subset_closure_inter hd Metric.isOpen_ball)
        _ ⊆ closure (R '' (B ∩ Ds)) := image_closure_subset_closure_image R.continuous
    · exact closure_mono (Set.image_mono Set.inter_subset_left)
  have hc := isCompactOperator_iff_isCompact_closure_image_ball (R : E →ₗ[ℂ] E) one_pos
  rw [ContinuousLinearMap.coe_coe] at hc
  rw [hS, hc, ← hB, hcl]
  constructor
  · intro h
    exact h.totallyBounded.subset subset_closure
  · intro h
    exact h.closure.isCompact_of_isClosed isClosed_closure

end OMA.P46870

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hc hT hd
  exact ⟨OMA.P46870.part_R T hT hd, fun A C h => OMA.P46870.part_comm T hc A C h⟩
