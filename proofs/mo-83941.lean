import OMAStatements.S_mo_83941
import Mathlib

/-!
# Proof of mo-83941: Green's formula decomposition for a Markov kernel

Rewrites the `Prod.swap`-mapped integral on `A ×ˢ A` via `setIntegral_map`, combines the three
`A ×ˢ A` terms using `integral_mul_const` and `integral_add`/`integral_sub` into
`∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂(compProd π P)`, merges with `A ×ˢ Aᶜ` via
`setIntegral_union` onto `A ×ˢ univ`, and evaluates by `Measure.integral_compProd`.
-/

namespace OMA.P_mo_83941

open OMA.S_mo_83941 MeasureTheory ProbabilityTheory Set

private lemma integrable_of_bounded_compProd {α : Type*} [MeasurableSpace α]
    (π : Measure α) [IsProbabilityMeasure π]
    (P : Kernel α α) [IsMarkovKernel P]
    {h : α × α → ℝ} (hm : Measurable h) (C : ℝ) (hb : ∀ z, |h z| ≤ C) :
    Integrable h (π.compProd P) := by
  have : IsFiniteMeasure (π.compProd P) := inferInstance
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards with z
  simpa [Real.norm_eq_abs] using hb z

theorem main_proof :
    ∀ {α : Type*} [MeasurableSpace α]
      (P : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel P]
      (π : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure π]
      (f g : α → ℝ) (A : Set α),
      Measurable f → Measurable g →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) →
      MeasurableSet A →
      ∫ x in A, Delta P f x * g x ∂π =
        (-(1 / 2 : ℝ)) * ∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂(MeasureTheory.Measure.compProd π P)
        + (1 / 2 : ℝ) * (∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(MeasureTheory.Measure.compProd π P)
            - ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂((MeasureTheory.Measure.compProd π P).map Prod.swap))
        + ∫ z in A ×ˢ Aᶜ, (f z.2 - f z.1) * g z.1 ∂(MeasureTheory.Measure.compProd π P) := by
  intro α _ P _ π _ f g A hf hg ⟨Cf, hCf, hfb⟩ ⟨Cg, hCg, hgb⟩ hA
  let μ := π.compProd P
  have : IsFiniteMeasure μ := inferInstance
  have hAA : MeasurableSet (A ×ˢ A) := hA.prod hA
  have hAAc : MeasurableSet (A ×ˢ Aᶜ) := hA.prod hA.compl
  let h1 : α × α → ℝ := fun z => (f z.2 - f z.1) * (g z.2 - g z.1)
  let h2 : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.2
  let h3 : α × α → ℝ := fun z => (f z.1 - f z.2) * g z.1
  let h0 : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.1
  have hm1 : Measurable h1 := ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
    ((hg.comp measurable_snd).sub (hg.comp measurable_fst))
  have hm2 : Measurable h2 := ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
    (hg.comp measurable_snd)
  have hm3 : Measurable h3 := ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).mul
    (hg.comp measurable_fst)
  have hm0 : Measurable h0 := ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
    (hg.comp measurable_fst)
  have hint1 : IntegrableOn h1 (A ×ˢ A) μ :=
    (integrable_of_bounded_compProd π P hm1 ((2 * Cf) * (2 * Cg)) fun z => by
      dsimp only [h1]
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · calc |f z.2 - f z.1| ≤ |f z.2| + |f z.1| := abs_sub _ _
          _ ≤ Cf + Cf := add_le_add (hfb _) (hfb _)
          _ = 2 * Cf := by ring
      · calc |g z.2 - g z.1| ≤ |g z.2| + |g z.1| := abs_sub _ _
          _ ≤ Cg + Cg := add_le_add (hgb _) (hgb _)
          _ = 2 * Cg := by ring).integrableOn
  have hint2 : IntegrableOn h2 (A ×ˢ A) μ :=
    (integrable_of_bounded_compProd π P hm2 ((2 * Cf) * Cg) fun z => by
      dsimp only [h2]
      rw [abs_mul]
      refine mul_le_mul ?_ (hgb _) (abs_nonneg _) (by positivity)
      calc |f z.2 - f z.1| ≤ |f z.2| + |f z.1| := abs_sub _ _
        _ ≤ Cf + Cf := add_le_add (hfb _) (hfb _)
        _ = 2 * Cf := by ring).integrableOn
  have hint3 : IntegrableOn h3 (A ×ˢ A) μ :=
    (integrable_of_bounded_compProd π P hm3 ((2 * Cf) * Cg) fun z => by
      dsimp only [h3]
      rw [abs_mul]
      refine mul_le_mul ?_ (hgb _) (abs_nonneg _) (by positivity)
      calc |f z.1 - f z.2| ≤ |f z.1| + |f z.2| := abs_sub _ _
        _ ≤ Cf + Cf := add_le_add (hfb _) (hfb _)
        _ = 2 * Cf := by ring).integrableOn
  have hint0 : Integrable h0 μ :=
    integrable_of_bounded_compProd π P hm0 ((2 * Cf) * Cg) fun z => by
      dsimp only [h0]
      rw [abs_mul]
      refine mul_le_mul ?_ (hgb _) (abs_nonneg _) (by positivity)
      calc |f z.2 - f z.1| ≤ |f z.2| + |f z.1| := abs_sub _ _
        _ ≤ Cf + Cf := add_le_add (hfb _) (hfb _)
        _ = 2 * Cf := by ring
  have hswap : ∫ z in A ×ˢ A, h2 z ∂(μ.map Prod.swap) = ∫ z in A ×ˢ A, h3 z ∂μ := by
    rw [setIntegral_map hAA hm2.aestronglyMeasurable measurable_swap.aemeasurable]
    have hpre : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by
      ext ⟨x, y⟩
      simp
    rw [hpre]
    rfl
  rw [show (∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(μ.map Prod.swap)) =
      ∫ z in A ×ˢ A, h3 z ∂μ from hswap]
  have hcomb_AA :
      (-(1 / 2 : ℝ)) * ∫ z in A ×ˢ A, h1 z ∂μ +
        (1 / 2 : ℝ) * (∫ z in A ×ˢ A, h2 z ∂μ - ∫ z in A ×ˢ A, h3 z ∂μ) =
      ∫ z in A ×ˢ A, h0 z ∂μ := by
    have hadd := integral_add (hint1.const_mul (-(1 / 2 : ℝ)))
      ((hint2.sub hint3).const_mul (1 / 2 : ℝ))
    rw [← integral_sub hint2 hint3, ← integral_const_mul, ← integral_const_mul]
    erw [← hadd]
    refine setIntegral_congr_fun hAA fun z _ => ?_
    simp only [h1, h2, h3, h0, Pi.sub_apply]
    ring
  have hunion : (A ×ˢ A) ∪ (A ×ˢ Aᶜ) = A ×ˢ univ := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true]
    tauto
  have hdisj : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
  have hadd_sets : ∫ z in A ×ˢ A, h0 z ∂μ + ∫ z in A ×ˢ Aᶜ, h0 z ∂μ =
      ∫ z in A ×ˢ univ, h0 z ∂μ := by
    rw [← setIntegral_union hdisj hAAc hint0.integrableOn hint0.integrableOn, hunion]
  have hRHS_eq :
      (-(1 / 2 : ℝ)) * ∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂μ +
        (1 / 2 : ℝ) * (∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂μ -
          ∫ z in A ×ˢ A, h3 z ∂μ) +
        ∫ z in A ×ˢ Aᶜ, (f z.2 - f z.1) * g z.1 ∂μ =
      ∫ z in A ×ˢ univ, h0 z ∂μ := by
    calc (-(1 / 2 : ℝ)) * ∫ z in A ×ˢ A, h1 z ∂μ +
          (1 / 2 : ℝ) * (∫ z in A ×ˢ A, h2 z ∂μ - ∫ z in A ×ˢ A, h3 z ∂μ) +
          ∫ z in A ×ˢ Aᶜ, h0 z ∂μ
        = ∫ z in A ×ˢ A, h0 z ∂μ + ∫ z in A ×ˢ Aᶜ, h0 z ∂μ := by rw [hcomb_AA]
      _ = ∫ z in A ×ˢ univ, h0 z ∂μ := hadd_sets
  rw [hRHS_eq]
  rw [← integral_indicator (hA.prod MeasurableSet.univ)]
  have hint_ind : Integrable ((A ×ˢ univ).indicator h0) μ :=
    hint0.indicator (hA.prod MeasurableSet.univ)
  rw [Measure.integral_compProd hint_ind]
  rw [← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    have hfun : (fun y => ((A ×ˢ univ).indicator h0) (x, y)) = fun y => (f y - f x) * g x := by
      ext y
      exact indicator_of_mem (mk_mem_prod hx (mem_univ y)) h0
    dsimp only
    rw [hfun, integral_mul_const, Delta]
  · rw [indicator_of_notMem hx]
    have hfun : (fun y => ((A ×ˢ univ).indicator h0) (x, y)) = fun _ => 0 := by
      ext y
      exact indicator_of_notMem (fun h => hx h.1) h0
    dsimp only
    rw [hfun, integral_zero]

end OMA.P_mo_83941

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := OMA.P_mo_83941.main_proof
