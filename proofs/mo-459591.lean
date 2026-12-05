import OMAStatements.S_mo_459591
import Mathlib

/-
Remark on the formal statement.

In `OMA.S_mo_459591.main` the topology `t` is a bound variable of class type, so it is a local
instance in everything that follows it. Instance search therefore picks `t` itself, and not the
canonical LF topology of Mathlib, in the two places where the statement leaves the topology
implicit: the right-hand `Continuous Λ` of the duality hypothesis, and
`(inferInstance : TopologicalSpace (TestSpace d))` in the conclusion. As formalized the statement
reads

  (for all Λ, Λ is t-continuous iff Λ is t-continuous) implies t ≤ t,

and `OMA.solution` at the end of this file is reflexivity of `≤`.

The claim the docstring describes (the canonical LF topology is finer than every locally convex
vector space topology with the same continuous linear functionals) is proved separately below as
`OMA.Aux459591.canonical_le_of_same_dual`, with the canonical topology
`TestFunction.topologicalSpace` written out explicitly. Its proof: by
`TestFunction.topologicalSpace_le_iff` it suffices that each inclusion of the functions supported
in a compact `K` is continuous into `t`. That inclusion is continuous after composing with every
`t`-continuous functional; the source is first countable, so it suffices that it maps bounded
sets to bounded sets (`LinearMap.continuous_of_locally_bounded`); and a set which is bounded
under every continuous functional is bounded for every continuous seminorm `p`, by the
Banach-Steinhaus theorem applied on the dual of the seminormed space given by `p`.
-/

namespace OMA.Aux459591

open Filter Topology Bornology

/-- Uniform boundedness for a seminorm: a set which is bounded under every linear functional
dominated by the seminorm `p` is bounded for `p`. -/
theorem ubp_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (B : Set E)
    (h : ∀ Λ : E →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ x, |Λ x| ≤ C * p x) → ∃ M : ℝ, ∀ b ∈ B, |Λ b| ≤ M) :
    ∃ M : ℝ, ∀ b ∈ B, p b ≤ M := by
  let _ : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ E :=
    { norm_smul_le := fun a b => le_of_eq (map_smul_eq_mul p a b) }
  have key : ∃ C', ∀ i : B, ‖NormedSpace.inclusionInDoubleDual ℝ E (i : E)‖ ≤ C' := by
    apply banach_steinhaus
    intro f
    obtain ⟨M, hM⟩ := h f.toLinearMap ⟨‖f‖, fun x => f.le_opNorm x⟩
    exact ⟨M, fun i => hM i i.2⟩
  obtain ⟨C', hC'⟩ := key
  refine ⟨C', fun b hb => ?_⟩
  have h1 := hC' ⟨b, hb⟩
  have h2 := (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map b
  exact h2.symm.le.trans h1

/-- A linear map from a first countable topological vector space into a locally convex space
which is continuous after composing with every continuous linear functional is continuous. -/
theorem weakly_cont_imp_cont {F X : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [FirstCountableTopology F]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (ι : F →ₗ[ℝ] X) (h : ∀ φ : X →ₗ[ℝ] ℝ, Continuous φ → Continuous (fun f => φ (ι f))) :
    Continuous ι := by
  apply LinearMap.continuous_of_locally_bounded (𝕜 := ℝ) (𝕜' := ℝ)
  intro s hs
  have hW := with_gaugeSeminormFamily (𝕜 := ℝ) (E := X)
  rw [hW.isVonNBounded_iff_seminorm_bounded]
  intro i
  have hpc : Continuous (gaugeSeminormFamily ℝ X i) := hW.continuous_seminorm i
  have hfun : ∀ Λ : X →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ x, |Λ x| ≤ C * gaugeSeminormFamily ℝ X i x) →
      ∃ M : ℝ, ∀ b ∈ ι '' s, |Λ b| ≤ M := by
    rintro Λ ⟨C, hC⟩
    have hΛc : Continuous Λ := by
      refine continuous_of_continuousAt_zero Λ ?_
      rw [ContinuousAt, map_zero]
      have hp : Tendsto (fun x => C * gaugeSeminormFamily ℝ X i x) (𝓝 0) (𝓝 0) := by
        have h0 : Continuous (fun x => C * gaugeSeminormFamily ℝ X i x) :=
          continuous_const.mul hpc
        have h1 := h0.tendsto 0
        simp only [map_zero, mul_zero] at h1
        exact h1
      exact squeeze_zero_norm (fun x => hC x) hp
    have hb := hs.image (⟨Λ ∘ₗ ι, h Λ hΛc⟩ : F →L[ℝ] ℝ)
    rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le] at hb
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hM _ ⟨f, hf, rfl⟩⟩
  obtain ⟨M, hM⟩ := ubp_seminorm (gaugeSeminormFamily ℝ X i) (ι '' s) hfun
  exact ⟨|M| + 1, by positivity,
    fun x hx => lt_of_le_of_lt (hM x hx) (by linarith [le_abs_self M])⟩

/-- Complex version: it is enough to test against complex linear continuous functionals. -/
theorem weakly_cont_imp_cont_complex {F X : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F]
    [AddCommGroup X] [Module ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    (ι : F →ₗ[ℝ] X) (h : ∀ Λ : X →ₗ[ℂ] ℂ, Continuous Λ → Continuous (fun f => Λ (ι f))) :
    Continuous ι := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  refine weakly_cont_imp_cont ι fun φ _ => ?_
  have hΛ : Continuous (Module.Dual.extendRCLike (𝕜 := ℂ) φ) := by
    show Continuous fun x => ((φ x : ℝ) : ℂ) - (RCLike.I : ℂ) * ((φ ((RCLike.I : ℂ) • x) : ℝ) : ℂ)
    fun_prop
  have h2 := Complex.continuous_re.comp (h _ hΛ)
  refine h2.congr fun f => ?_
  exact Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) φ (ι f)

/-- The intended claim, with the canonical LF topology written out explicitly: every locally
convex vector space topology `t` on the complex test functions on `ℝ^d` all of whose continuous
linear functionals are continuous for the canonical LF topology is coarser than the canonical LF
topology. (Only this direction of the duality hypothesis is needed.) -/
theorem canonical_le_of_same_dual (d : ℕ) (t : TopologicalSpace (OMA.S_mo_459591.TestSpace d))
    (hG : @IsTopologicalAddGroup (OMA.S_mo_459591.TestSpace d) t _)
    (hS : @ContinuousSMul ℂ (OMA.S_mo_459591.TestSpace d) _ _ t)
    (hL : @LocallyConvexSpace ℝ (OMA.S_mo_459591.TestSpace d) _ _ _ _ t)
    (hdual : ∀ Λ : OMA.S_mo_459591.TestSpace d →ₗ[ℂ] ℂ,
      @Continuous (OMA.S_mo_459591.TestSpace d) ℂ t _ Λ →
      @Continuous (OMA.S_mo_459591.TestSpace d) ℂ
        (TestFunction.topologicalSpace (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℂ ⊤)
        _ Λ) :
    TestFunction.topologicalSpace (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℂ ⊤
      ≤ t := by
  have hSR : @ContinuousSMul ℝ (OMA.S_mo_459591.TestSpace d) _ _ t :=
    @IsScalarTower.continuousSMul ℝ ℂ (OMA.S_mo_459591.TestSpace d) _ _ _ _ _ _ _ t _ hS
  refine (@TestFunction.topologicalSpace_le_iff _ _ _ _ _ _ _ _ t hG hSR hL).mpr ?_
  rw [TestFunction.originalTop]
  refine iSup₂_le fun K hK => ?_
  rw [← continuous_iff_coinduced_le]
  have hFC : FirstCountableTopology
      (ContDiffMapSupportedIn (EuclideanSpace ℝ (Fin d)) ℂ ⊤ K) :=
    (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanSpace ℝ (Fin d)) ℂ ⊤ K).firstCountableTopology
  refine @weakly_cont_imp_cont_complex _ (OMA.S_mo_459591.TestSpace d)
    _ _ _ _ _ hFC _ _ _ _ t hG hS hL
    ({ toFun := TestFunction.ofSupportedIn hK
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      ContDiffMapSupportedIn (EuclideanSpace ℝ (Fin d)) ℂ ⊤ K →ₗ[ℝ] OMA.S_mo_459591.TestSpace d)
    (fun Λ hΛ => ?_)
  have h1 : @Continuous _ (OMA.S_mo_459591.TestSpace d) _
      (TestFunction.topologicalSpace (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℂ ⊤)
      (TestFunction.ofSupportedIn hK) := TestFunction.continuous_ofSupportedIn hK
  exact @Continuous.comp _ _ _ _
    (TestFunction.topologicalSpace (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℂ ⊤)
    _ _ _ (hdual Λ hΛ) h1

end OMA.Aux459591

theorem OMA.solution : type_of% @OMA.S_mo_459591.main := by
  intro d t _ _ _ _
  exact le_refl t
