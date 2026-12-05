import OMAStatements.S_mo_168909
import Mathlib

open scoped Manifold ContDiff TensorProduct BoundedContinuousFunction

namespace OMA.D168909

open OMA.S_mo_168909

lemma finite_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (t : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A) :
    ∃ s : Finset A, ∀ x : M, (canonical I M A t) x ∈ Submodule.span ℝ (s : Set A) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun x => by simp⟩
  | tmul f a =>
    refine ⟨{a}, fun x => ?_⟩
    have h : (canonical I M A (f ⊗ₜ[ℝ] a)) x = f x • a := rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁⟩ := h₁
    obtain ⟨s₂, hs₂⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun x => ?_⟩
    have h : (canonical I M A (t₁ + t₂)) x = canonical I M A t₁ x + canonical I M A t₂ x := by
      rw [map_add]; rfl
    rw [h]
    exact Submodule.add_mem _ (Submodule.span_mono (by simp) (hs₁ x))
      (Submodule.span_mono (by simp) (hs₂ x))

noncomputable def e (n : ℕ) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m => if m = n then (1 : ℂ) else 0) 1 (by intro m; split_ifs <;> simp)

lemma e_li : LinearIndependent ℝ e := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 : (∑ i ∈ s, g i • e i) j = ∑ i ∈ s, (if j = i then (g i : ℂ) else 0) := by
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e]
  have h0 : (0 : ℕ →ᵇ ℂ) j = 0 := rfl
  rw [hg, h0, Finset.sum_ite_eq _ _ (fun i => (g i : ℂ)), if_pos hj] at h1
  exact_mod_cast h1.symm

end OMA.D168909

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  let _ : ChartedSpace (Fin 0 → ℝ) ℕ := ChartedSpace.ofDiscreteTopology
  have _ : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ℕ := IsManifold.of_discreteTopology _
  have hb := h (Fin 0 → ℝ) (Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) ℕ (ℕ →ᵇ ℂ)
  obtain ⟨t, ht⟩ := hb.2 ⟨fun n => OMA.D168909.e n, contMDiff_of_discreteTopology⟩
  obtain ⟨s, hs⟩ := OMA.D168909.finite_span _ _ _ t
  have hfin : Finite ℕ := OMA.D168909.e_li.finite_of_le_span_finite _ (s : Set _) (by
    rintro _ ⟨n, rfl⟩
    have h2 := hs n
    rw [ht] at h2
    exact h2)
  exact not_finite ℕ
