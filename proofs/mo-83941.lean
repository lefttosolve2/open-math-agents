import OMAStatements.S_mo_83941
import Mathlib

/-!
With mu = pi ⊗ₘ P, the left side is the integral of (f z.2 - f z.1) * g z.1 over A ×ˢ univ
(set integral formula for compProd), which splits into the pieces over A ×ˢ A and A ×ˢ Aᶜ.
The swapped integral over A ×ˢ A is minus the integral of (f z.2 - f z.1) * g z.1, so the
right side reduces to the same sum. All integrands are bounded and measurable.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  rintro α _ P _ π _ f g A hf hg ⟨Cf, hCf0, hCf⟩ ⟨Cg, hCg0, hCg⟩ hA
  set μ := MeasureTheory.Measure.compProd π P
  have hint : ∀ (ν : Measure (α × α)) [IsFiniteMeasure ν] (F : α × α → ℝ), Measurable F →
      (∀ z, |F z| ≤ (Cf + Cf) * Cg) → Integrable F ν := by
    intro ν _ F hF hC
    exact Integrable.of_bound hF.aestronglyMeasurable ((Cf + Cf) * Cg)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)
  have hb : ∀ a b c : α, |(f a - f b) * g c| ≤ (Cf + Cf) * Cg := by
    intro a b c
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hCf a) (hCf b))) (hCg c)
      (abs_nonneg _) (by linarith)
  have m1 : Measurable fun z : α × α => (f z.2 - f z.1) * g z.1 :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul (hg.comp measurable_fst)
  have m2 : Measurable fun z : α × α => (f z.2 - f z.1) * g z.2 :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul (hg.comp measurable_snd)
  have i1 : Integrable (fun z : α × α => (f z.2 - f z.1) * g z.1) μ :=
    hint μ _ m1 (fun z => hb _ _ _)
  have i2 : Integrable (fun z : α × α => (f z.2 - f z.1) * g z.2) μ :=
    hint μ _ m2 (fun z => hb _ _ _)
  have h1 : ∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π =
      ∫ z in A ×ˢ Set.univ, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [Measure.setIntegral_compProd hA MeasurableSet.univ i1.integrableOn]
    refine setIntegral_congr_fun hA (fun x _ => ?_)
    rw [Measure.restrict_univ]
    exact (integral_mul_const (g x) (fun y => f y - f x)).symm
  have hU : A ×ˢ (Set.univ : Set α) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have h2 : ∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π =
      ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ + ∫ z in A ×ˢ Aᶜ, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [h1, hU]
    exact setIntegral_union (Set.disjoint_prod.2 (Or.inr disjoint_compl_right))
      (hA.prod hA.compl) i1.integrableOn i1.integrableOn
  have h3 : ∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂μ =
      ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂μ - ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [← integral_sub i2.integrableOn i1.integrableOn]
    congr 1
    funext z
    ring
  have h4 : ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(μ.map Prod.swap) =
      -∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [setIntegral_map (hA.prod hA) m2.aestronglyMeasurable measurable_swap.aemeasurable,
      Set.preimage_swap_prod, ← integral_neg]
    congr 1
    funext z
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  rw [h2, h3, h4]
  ring
