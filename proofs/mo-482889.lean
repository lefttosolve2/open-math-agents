import OMAStatements.S_mo_482889
import Mathlib

open WithLp in
theorem orth_lemma {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (A : E →ₗ.[𝕜] E) (hA : A.IsClosed) (r : E)
    (hr : ∀ φ η : E, (∀ x : A.domain, inner 𝕜 φ (A x) = inner 𝕜 η (x : E)) → inner 𝕜 r φ = 0) :
    r = 0 := by
  let K : Submodule 𝕜 (WithLp 2 (E × E)) :=
    A.graph.map (WithLp.linearEquiv 2 𝕜 (E × E)).symm.toLinearMap
  have hKset : (K : Set (WithLp 2 (E × E))) = WithLp.ofLp ⁻¹' (A.graph : Set (E × E)) := by
    ext v
    simp only [K, Submodule.map_coe, LinearEquiv.coe_coe, Set.mem_image, SetLike.mem_coe,
      Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨WithLp.ofLp v, hv, by simp⟩
  have hKc : IsClosed (K : Set (WithLp 2 (E × E))) := by
    rw [hKset]
    exact hA.preimage (WithLp.prod_continuous_ofLp _ _ _)
  have : CompleteSpace K := hKc.completeSpace_coe
  have hmem : toLp 2 ((0 : E), r) ∈ Kᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hq : ∀ x : A.domain, inner 𝕜 (ofLp v).2 (A x) = inner 𝕜 (-(ofLp v).1) (x : E) := by
      intro x
      have := hv (toLp 2 ((x : E), A x)) (by
        refine ⟨((x : E), A x), A.mem_graph x, by simp⟩)
      rw [WithLp.prod_inner_apply] at this
      have h' := congrArg (starRingEnd 𝕜) this
      rw [map_add, inner_conj_symm, inner_conj_symm, map_zero] at h'
      rw [inner_neg_left]
      linear_combination h'
    have h0 := hr _ _ hq
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_toLp, inner_zero_right, zero_add]
    rw [← inner_conj_symm, h0, map_zero]
  rw [Submodule.orthogonal_orthogonal] at hmem
  have h2 : ((0 : E), r) ∈ A.graph := by
    have := hKset ▸ (show toLp 2 ((0 : E), r) ∈ (K : Set _) from hmem)
    simpa using this
  rw [LinearPMap.mem_graph_iff] at h2
  obtain ⟨y, hy1, hy2⟩ := h2
  simp only at hy1 hy2
  have : y = 0 := Subtype.ext hy1
  rw [← hy2, this]; exact A.toFun.map_zero

open OMA.S_mo_482889 in
theorem left_rel {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (A : E →ₗ.[𝕜] E) (φ η : E) (ψ : F)
    (h : ∀ x : A.domain, inner 𝕜 φ (A x) = inner 𝕜 η (x : E))
    (w w' : HilbertTensor 𝕜 E F) (hw : (w, w') ∈ leftGraph A F) :
    inner 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ) w' = inner 𝕜 (pureTensor (𝕜 := 𝕜) η ψ) w := by
  let L : (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) →L[𝕜] 𝕜 :=
    (innerSL 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ)).comp (ContinuousLinearMap.snd 𝕜 _ _) -
      (innerSL 𝕜 (pureTensor (𝕜 := 𝕜) η ψ)).comp (ContinuousLinearMap.fst 𝕜 _ _)
  have hle : leftGraph A F ≤ LinearMap.ker (L : (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) →ₗ[𝕜] 𝕜) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro p ⟨x, y, rfl⟩
      simp [L, pureTensor, UniformSpace.Completion.inner_coe, h x]
    · exact L.isClosed_ker
  have := hle hw
  simpa [L, sub_eq_zero] using this

open OMA.S_mo_482889 in
theorem right_rel {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (B : F →ₗ.[𝕜] F) (φ : E) (ψ ζ : F)
    (h : ∀ y : B.domain, inner 𝕜 ψ (B y) = inner 𝕜 ζ (y : F))
    (w w' : HilbertTensor 𝕜 E F) (hw : (w, w') ∈ rightGraph E B) :
    inner 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ) w' = inner 𝕜 (pureTensor (𝕜 := 𝕜) φ ζ) w := by
  let L : (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) →L[𝕜] 𝕜 :=
    (innerSL 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ)).comp (ContinuousLinearMap.snd 𝕜 _ _) -
      (innerSL 𝕜 (pureTensor (𝕜 := 𝕜) φ ζ)).comp (ContinuousLinearMap.fst 𝕜 _ _)
  have hle : rightGraph E B ≤ LinearMap.ker (L : (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) →ₗ[𝕜] 𝕜) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro p ⟨x, y, rfl⟩
      simp [L, pureTensor, UniformSpace.Completion.inner_coe, h y]
    · exact L.isClosed_ker
  have := hle hw
  simpa [L, sub_eq_zero] using this

open scoped TensorProduct in
open OMA.S_mo_482889 UniformSpace in
theorem OMA.solution : type_of% @OMA.S_mo_482889.main := by
  intro 𝕜 E F _ _ _ _ _ _ _ A B hA hB x a b ab ba hxb hbab hxa haba
  set z := ab - ba with hz
  have key : ∀ φ η ψ ζ, (∀ x : A.domain, inner 𝕜 φ (A x) = inner 𝕜 η (x : E)) →
      (∀ y : B.domain, inner 𝕜 ψ (B y) = inner 𝕜 ζ (y : F)) →
      inner 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ) z = 0 := by
    intro φ η ψ ζ hφ hψ
    rw [hz, inner_sub_right, left_rel A φ η ψ hφ b ab hbab, right_rel B η ψ ζ hψ x b hxb,
      right_rel B φ ψ ζ hψ a ba haba, left_rel A φ η ζ hφ x a hxa, sub_self]
  have step2 : ∀ φ ψ ζ, (∀ y : B.domain, inner 𝕜 ψ (B y) = inner 𝕜 ζ (y : F)) →
      inner 𝕜 (pureTensor (𝕜 := 𝕜) φ ψ) z = 0 := by
    intro φ ψ ζ hψ
    let M : E →L[𝕜] E ⊗[𝕜] F :=
      LinearMap.mkContinuous ((TensorProduct.mk 𝕜 E F).flip ψ) ‖ψ‖
        (fun φ' => by simp [TensorProduct.norm_tmul, mul_comm])
    let T : E →L[𝕜] 𝕜 := (innerSL 𝕜 z).comp (Completion.toComplL.comp M)
    have hT : ∀ φ', T φ' = inner 𝕜 z (pureTensor (𝕜 := 𝕜) φ' ψ) := fun φ' => rfl
    set r := (InnerProductSpace.toDual 𝕜 E).symm T with hr
    have hr0 : r = 0 := by
      apply orth_lemma A hA r
      intro φ' η' hφ'
      rw [hr, InnerProductSpace.toDual_symm_apply, hT, ← inner_conj_symm, key φ' η' ψ ζ hφ' hψ,
        map_zero]
    have := InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (x := φ) (y := T)
    rw [← hr, hr0, inner_zero_left, hT] at this
    rw [← inner_conj_symm, ← this, map_zero]
  have step3 : ∀ φ ψ, inner 𝕜 z (pureTensor (𝕜 := 𝕜) φ ψ) = 0 := by
    intro φ ψ
    let M : F →L[𝕜] E ⊗[𝕜] F :=
      LinearMap.mkContinuous (TensorProduct.mk 𝕜 E F φ) ‖φ‖
        (fun ψ' => by simp [TensorProduct.norm_tmul])
    let T : F →L[𝕜] 𝕜 := (innerSL 𝕜 z).comp (Completion.toComplL.comp M)
    have hT : ∀ ψ', T ψ' = inner 𝕜 z (pureTensor (𝕜 := 𝕜) φ ψ') := fun ψ' => rfl
    set r := (InnerProductSpace.toDual 𝕜 F).symm T with hr
    have hr0 : r = 0 := by
      apply orth_lemma B hB r
      intro ψ' ζ' hψ'
      rw [hr, InnerProductSpace.toDual_symm_apply, hT, ← inner_conj_symm, step2 φ ψ' ζ' hψ',
        map_zero]
    have := InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (x := ψ) (y := T)
    rw [← hr, hr0, inner_zero_left, hT] at this
    exact this.symm
  have step4 : ∀ w : E ⊗[𝕜] F, inner 𝕜 z (w : HilbertTensor 𝕜 E F) = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [Completion.coe_zero, inner_zero_right]
    | tmul φ ψ => exact step3 φ ψ
    | add w1 w2 h1 h2 => rw [Completion.coe_add, inner_add_right, h1, h2, add_zero]
  have step5 : inner 𝕜 z z = 0 := by
    refine Completion.induction_on z (p := fun w => inner 𝕜 z w = 0) ?_ step4
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  rw [inner_self_eq_zero, hz, sub_eq_zero] at step5
  exact step5
