import OMAStatements.S_mo_329934

namespace OMA.P_mo_329934

open OMA.S_mo_329934

private lemma continuous_add_of_le {V : Type*} [Add V] (τ₁ τ₂ : TopologicalSpace V)
    (hle : τ₁ ≤ τ₂) (hadd : @ContinuousAdd V τ₂ _) :
    @Continuous (V × V) V (@instTopologicalSpaceProd V V τ₁ τ₁) τ₂ (fun p => p.1 + p.2) := by
  have hle2 : @instTopologicalSpaceProd V V τ₁ τ₁ ≤ @instTopologicalSpaceProd V V τ₂ τ₂ :=
    inf_le_inf (induced_mono hle) (induced_mono hle)
  exact (@continuous_def _ _ (@instTopologicalSpaceProd V V τ₁ τ₁) τ₂ _).2 fun s hs =>
    hle2 _ ((@continuous_add V τ₂ _ hadd).isOpen_preimage s hs)

private lemma continuous_neg_of_le {V : Type*} [Neg V] (τ₁ τ₂ : TopologicalSpace V)
    (hle : τ₁ ≤ τ₂) (hneg : @ContinuousNeg V τ₂ _) :
    @Continuous V V τ₁ τ₂ Neg.neg :=
  (@continuous_def _ _ τ₁ τ₂ _).2 fun s hs =>
    hle _ ((@continuous_neg V τ₂ _ hneg).isOpen_preimage s hs)

private lemma vectorTopology_sInf {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (TopologicalSpace V)) (hS : ∀ τ ∈ S, VectorTopology τ) :
    VectorTopology (sInf S) := by
  let _ : TopologicalSpace V := sInf S
  have hadd : ContinuousAdd V :=
    ⟨continuous_sInf_rng.mpr fun τ hτ =>
      continuous_add_of_le (sInf S) τ (sInf_le hτ) (hS τ hτ).1.toContinuousAdd⟩
  have hneg : ContinuousNeg V :=
    ⟨continuous_sInf_rng.mpr fun τ hτ =>
      continuous_neg_of_le (sInf S) τ (sInf_le hτ) (hS τ hτ).1.toContinuousNeg⟩
  have hgrp : IsTopologicalAddGroup V := { toContinuousAdd := hadd, toContinuousNeg := hneg }
  have hsmul : ContinuousSMul ℝ V :=
    continuousSMul_sInf fun τ hτ => (hS τ hτ).2.1
  have hlc : LocallyConvexSpace ℝ V :=
    LocallyConvexSpace.sInf fun τ hτ => (hS τ hτ).2.2
  exact ⟨hgrp, hsmul, hlc⟩

private lemma vectorTopology_induced {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (τ : TopologicalSpace W) (hτ : VectorTopology τ)
    (g : V →ₗ[ℝ] W) :
    VectorTopology (τ.induced g) := by
  let _ : TopologicalSpace W := τ
  have hgrpW : IsTopologicalAddGroup W := hτ.1
  have hsmulW : ContinuousSMul ℝ W := hτ.2.1
  have hlcW : LocallyConvexSpace ℝ W := hτ.2.2
  let _ : TopologicalSpace V := τ.induced g
  have hadd : ContinuousAdd V :=
    ⟨continuous_induced_rng.mpr (by
      show Continuous (fun p : V × V => g (p.1 + p.2))
      simp_rw [map_add]
      exact (continuous_induced_dom.comp continuous_fst).add
        (continuous_induced_dom.comp continuous_snd))⟩
  have hneg : ContinuousNeg V :=
    ⟨continuous_induced_rng.mpr (by
      show Continuous (fun x : V => g (-x))
      simp_rw [map_neg]
      exact continuous_induced_dom.neg)⟩
  have hgrp : IsTopologicalAddGroup V := { toContinuousAdd := hadd, toContinuousNeg := hneg }
  have hsmul : ContinuousSMul ℝ V :=
    ⟨continuous_induced_rng.mpr (by
      show Continuous (fun p : ℝ × V => g (p.1 • p.2))
      simp_rw [map_smul]
      exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd))⟩
  have hlc : LocallyConvexSpace ℝ V := LocallyConvexSpace.induced g
  exact ⟨hgrp, hsmul, hlc⟩

theorem solution :
    ∀ {I : Type*} {E F : I → Type*} {V W : Type*}
      [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
      [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] [∀ i, TopologicalSpace (F i)]
      [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      (j : ∀ i, E i →ₗ[ℝ] V) (k : ∀ i, F i →ₗ[ℝ] W)
      (f : ∀ i, E i →L[ℝ] F i) (g : V →ₗ[ℝ] W),
      (∀ i, g.comp (j i) = (k i).comp (f i).toLinearMap) →
      VectorTopology (limitTopology j) ∧ VectorTopology (limitTopology k) ∧
        @Continuous V W (limitTopology j) (limitTopology k) g := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  have hj_vt : VectorTopology (limitTopology j) :=
    vectorTopology_sInf _ fun _ hτ => hτ.1
  have hk_vt : VectorTopology (limitTopology k) :=
    vectorTopology_sInf _ fun _ hτ => hτ.1
  refine ⟨hj_vt, hk_vt, ?_⟩
  let _ : TopologicalSpace W := limitTopology k
  let τ₀ : TopologicalSpace V := (limitTopology k).induced g
  have hτ₀_vt : VectorTopology τ₀ := vectorTopology_induced (limitTopology k) hk_vt g
  have hτ₀_cont : ∀ i, @Continuous (E i) V _ τ₀ (j i) := by
    intro i
    let _ : TopologicalSpace V := τ₀
    rw [continuous_induced_rng]
    change Continuous (fun x : E i => g (j i x))
    have hcomp : (fun x : E i => g (j i x)) = fun x : E i => k i (f i x) := by
      funext x
      exact LinearMap.congr_fun (hcomm i) x
    rw [hcomp]
    have hk_cont : Continuous (k i) :=
      continuous_sInf_rng.mpr fun τ hτ => hτ.2 i
    exact hk_cont.comp (f i).continuous
  have hle : limitTopology j ≤ τ₀ := sInf_le ⟨hτ₀_vt, hτ₀_cont⟩
  let _ : TopologicalSpace V := limitTopology j
  exact continuous_iff_le_induced.mpr hle

end OMA.P_mo_329934

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := OMA.P_mo_329934.solution
