import OMAStatements.S_mo_409392
import Mathlib

/-!
On probes the output law is a Dirac mass at `f r`, so comparing Dirac masses turns each hypothesis
`ν (F x) v (Iic t) = μ x v A` into `f ⁻¹' Iic t = A`. This gives measurability of `f`, the identity
`ν (F x) v = (μ x v).map f` on half-lines (hence everywhere), and, for any `g`, the equivalence
`f r ≤ t ↔ g r ≤ t` for all real `t`, which forces `g r = f r`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_409392.main := by
  intro X Y V F μ ν hprob probe u hμ hνd hA f
  have hd : ∀ (a b : ℝ) (S T : Set ℝ), Measure.dirac a S = Measure.dirac b T →
      (a ∈ S ↔ b ∈ T) := by
    intro a b S T h
    constructor
    · intro ha
      by_contra hb
      rw [Measure.dirac_apply_of_mem ha, Measure.dirac_apply, Set.indicator_of_notMem hb] at h
      exact one_ne_zero h
    · intro hb
      by_contra ha
      rw [Measure.dirac_apply_of_mem hb, Measure.dirac_apply, Set.indicator_of_notMem ha] at h
      exact one_ne_zero h.symm
  have hf : ∀ r, ν (F (probe r)) (u r) = Measure.dirac (f r) := by
    intro r
    obtain ⟨s, hs⟩ := hνd r
    have : f r = s := by
      show ∫ s', s' ∂(ν (F (probe r)) (u r)) = s
      rw [hs, integral_dirac]
    rw [this]
    exact hs
  have hpre : ∀ t : ℝ, ∃ A : Set ℝ, MeasurableSet A ∧ f ⁻¹' Iic t = A ∧
      ∀ x v, ν (F x) v (Iic t) = μ x v A := by
    intro t
    obtain ⟨A, hAm, hAeq⟩ := hA t
    refine ⟨A, hAm, Set.ext fun r => ?_, hAeq⟩
    have h := hAeq (probe r) (u r)
    rw [hf r, hμ r] at h
    exact hd (f r) r (Iic t) A h
  have hmeas : Measurable f := measurable_of_Iic fun t => by
    obtain ⟨A, hAm, hA', _⟩ := hpre t
    rw [hA']
    exact hAm
  refine ⟨hmeas, ?_, ?_⟩
  · intro x v
    have := hprob (F x) v
    refine Measure.ext_of_Iic _ _ fun t => ?_
    obtain ⟨A, _, hA', hAeq⟩ := hpre t
    rw [Measure.map_apply hmeas measurableSet_Iic, hA', hAeq]
  · intro g _ hg r
    have h : ∀ t : ℝ, f r ≤ t ↔ g r ≤ (t : WithTop ℝ) := by
      intro t
      have h := hg (probe r) (u r) t
      rw [hf r, hμ r] at h
      exact hd _ _ _ _ h
    by_cases htop : g r = ⊤
    · rw [htop] at h
      exact absurd ((h (f r)).mp le_rfl) (WithTop.not_top_le_coe _)
    · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hc] at h ⊢
      have h1 := (h (f r)).mp le_rfl
      have h2 := (h c).mpr le_rfl
      rw [WithTop.coe_le_coe] at h1
      rw [le_antisymm h1 h2]
