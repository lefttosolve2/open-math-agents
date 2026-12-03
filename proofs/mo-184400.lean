import OMAStatements.S_mo_184400
import Mathlib

namespace OMA.X_mo_184400

open MeasureTheory MeasureTheory.Measure ContinuousMap OMA.S_mo_184400

variable {G X : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]
  (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]

noncomputable def orbitMap (f : C(X, ℂ)) : C(G, C(X, ℂ)) :=
  (⟨fun z : G × X => f (z.1 • z.2), by fun_prop⟩ : C(G × X, ℂ)).curry

lemma integrable_orbit (f : C(X, ℂ)) (x : X) : Integrable (fun g : G => f (g • x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact (isClosed_tsupport _).isCompact

noncomputable def average (f : C(X, ℂ)) : C(X, ℂ) := ∫ g, orbitMap (G := G) f g ∂μ

lemma average_apply (f : C(X, ℂ)) (x : X) :
    average μ f x = ∫ g : G, f (g • x) ∂μ := by
  apply ContinuousMap.integral_apply
  exact (orbitMap (G := G) f).continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

lemma average_invariant (f : C(X, ℂ)) (g : G) (x : X) : average μ f (g • x) = average μ f x := by
  letI : MeasurableMul G := ⟨fun a => (continuous_const.mul continuous_id : Continuous fun b : G => a * b).measurable,
    fun a => (continuous_id.mul continuous_const : Continuous fun b : G => b * a).measurable⟩
  rw [average_apply, average_apply]
  simp_rw [← mul_smul]
  exact integral_mul_right_eq_self (fun h : G => f (h • x)) g

lemma odd_sub_average (f : C(X, ℂ)) : f - average μ f ∈ OrbitOdd (X := X) μ := by
  intro x
  simp only [ContinuousMap.sub_apply, average_invariant]
  rw [integral_sub (integrable_orbit μ f x) (integrable_const _), integral_const, probReal_univ,
    one_smul, ← average_apply, sub_self]

noncomputable abbrev generated := NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ)

lemma invariant_mul_mem (u : C(X, ℂ)) (hu : ∀ (g : G) (x : X), u (g • x) = u x)
    (f : C(X, ℂ)) (hf : f ∈ generated (X := X) μ) : u * f ∈ generated μ := by
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem f hf =>
    apply NonUnitalAlgebra.subset_adjoin
    intro x
    simp only [ContinuousMap.mul_apply, hu, integral_const_mul, hf x, mul_zero]
  | add f g _ _ hf hg =>
    rw [mul_add]
    exact add_mem hf hg
  | zero => rw [mul_zero]; exact zero_mem _
  | mul f g _ hg hf _ =>
    rw [← mul_assoc]
    exact mul_mem hf hg
  | smul r f _ hf =>
    rw [mul_smul_comm]
    exact SMulMemClass.smul_mem r hf

noncomputable def generatedIdeal : Ideal C(X, ℂ) where
  carrier := generated (X := X) μ
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' f u hu := by
    change f * u ∈ generated μ
    have ha := invariant_mul_mem μ (average μ f) (average_invariant μ f) u hu
    have hb := mul_mem (NonUnitalAlgebra.subset_adjoin ℂ (odd_sub_average μ f)) hu
    convert add_mem ha hb using 1
    rw [← add_mul, add_sub_cancel]

lemma fixed_vanish (x : X) (hx : ∀ g : G, g • x = x) (f : C(X, ℂ))
    (hf : f ∈ generated (X := X) μ) : f x = 0 := by
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem f hf =>
    specialize hf x
    simp only [hx, integral_const, probReal_univ, one_smul] at hf
    exact hf
  | add f g _ _ hf hg => simp [hf, hg]
  | zero => simp
  | mul f g _ _ hf hg => simp [hf, hg]
  | smul r f _ hf => simp [hf]

lemma nonfixed_witness (x : X) (g : G) (hx : g • x ≠ x) :
    ∃ f : C(X, ℂ), f ∈ OrbitOdd (X := X) μ ∧ f x ≠ 0 := by
  letI : MeasurableMul G := ⟨fun a => (continuous_const.mul continuous_id : Continuous fun b : G => a * b).measurable,
    fun a => (continuous_id.mul continuous_const : Continuous fun b : G => b * a).measurable⟩
  have hd : Disjoint ({x} : Set X) {g • x} := Set.disjoint_singleton.mpr hx.symm
  obtain ⟨v, hv₀, hv₁, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hd
  let f : C(X, ℂ) := ⟨fun y => (v y : ℂ), by fun_prop⟩
  let t : C(X, ℂ) := ⟨fun y => f (g • y), by fun_prop⟩
  have hf₀ : f x = 0 := by change (v x : ℂ) = 0; rw [hv₀ (Set.mem_singleton x)]; simp
  have hf₁ : f (g • x) = 1 := by change (v (g • x) : ℂ) = 1; rw [hv₁ (Set.mem_singleton _)]; simp
  refine ⟨f - t, ?_, ?_⟩
  · intro y
    simp only [ContinuousMap.sub_apply]
    rw [integral_sub (integrable_orbit μ f y) (integrable_orbit μ t y)]
    change (∫ h : G, f (h • y) ∂μ) - (∫ h : G, f (g • (h • y)) ∂μ) = 0
    simp_rw [← mul_smul, mul_comm g]
    rw [integral_mul_right_eq_self (fun h : G => f (h • y)) g, sub_self]
  · change f x - f (g • x) ≠ 0
    simp [hf₀, hf₁]

lemma zero_locus : (setOfIdeal (generatedIdeal (X := X) μ))ᶜ = {x : X | ∀ g : G, g • x = x} := by
  ext x
  change x ∉ setOfIdeal (generatedIdeal (X := X) μ) ↔ ∀ g : G, g • x = x
  rw [notMem_setOfIdeal]
  constructor
  · intro h g
    by_contra hg
    obtain ⟨f, hf, hfx⟩ := nonfixed_witness μ x g hg
    exact hfx (h (NonUnitalAlgebra.subset_adjoin ℂ hf))
  · intro h f hf
    exact fixed_vanish μ x h f hf

end OMA.X_mo_184400

open OMA.X_mo_184400 ContinuousMap MeasureTheory MeasureTheory.Measure

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  change closure (generatedIdeal (X := X) μ : Set C(X, ℂ)) = _
  have h := congrArg (fun I : Ideal C(X, ℂ) => (I : Set C(X, ℂ)))
    (idealOfSet_ofIdeal_eq_closure (generatedIdeal (X := X) μ)).symm
  change (((generatedIdeal (X := X) μ).closure : Ideal C(X, ℂ)) : Set C(X, ℂ)) = _
  rw [h]
  ext f
  rw [SetLike.mem_coe, mem_idealOfSet, zero_locus]
  rfl
