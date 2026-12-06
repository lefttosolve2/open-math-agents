import OMAStatements.S_mo_90812
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_90812.main := by
  intro A _ _ _ μ _ g hg
  classical
  have hpair : Measurable (fun x : A => (g x, x)) := hg.prodMk measurable_id
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure (ℝ × A), ρ = μ.map (fun x : A => (g x, x)) := ⟨_, rfl⟩
  have : IsFiniteMeasure ρ := by
    rw [hρ]
    infer_instance
  obtain ⟨κ, hκdef⟩ : ∃ κ : Kernel ℝ A, κ = ρ.condKernel := ⟨_, rfl⟩
  have hκ : IsMarkovKernel κ := by
    rw [hκdef]
    infer_instance
  have : IsMarkovKernel κ := hκ
  have hcomp : (μ.map g).compProd κ = μ.map (fun x : A => (g x, x)) := by
    have h1 : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
    have h2 : ρ.fst = μ.map g := by
      rw [hρ]
      exact MeasureTheory.Measure.fst_map_prodMk measurable_id
    rw [hκdef, ← h2, h1, hρ]
  refine ⟨κ, hκ, ?_, ?_⟩
  · have hset : MeasurableSet {p : ℝ × A | g p.2 = p.1} :=
      measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    have hgraph : ∀ᵐ p ∂((μ.map g).compProd κ), g p.2 = p.1 := by
      rw [hcomp]
      rw [MeasureTheory.ae_map_iff hpair.aemeasurable hset]
      exact Filter.Eventually.of_forall (fun _ => rfl)
    have hgraph' : ∀ᵐ r ∂(μ.map g), ∀ᵐ x ∂(κ r), g x = r :=
      (MeasureTheory.Measure.ae_compProd_iff hset).mp hgraph
    filter_upwards [hgraph'] with r hr
    have hr0 : κ r {x : A | g x ≠ r} = 0 := by
      have h := (MeasureTheory.ae_iff (μ := κ r)).mp hr
      simpa only [ne_eq] using h
    have hfiber : MeasurableSet {x : A | g x = r} :=
      measurableSet_eq_fun hg measurable_const
    have hr0' : κ r ({x : A | g x = r}ᶜ) = 0 := hr0
    have hsum := MeasureTheory.measure_add_measure_compl (μ := κ r) hfiber
    have huniv : κ r Set.univ = 1 := by simp
    rw [hr0', add_zero, huniv] at hsum
    exact hsum
  · intro f hf hbound
    obtain ⟨C, hC⟩ := hbound
    have hF_int : MeasureTheory.Integrable (fun p : ℝ × A => f p.2)
        ((μ.map g).compProd κ) := by
      refine MeasureTheory.Integrable.of_bound
        (hf.comp measurable_snd).aestronglyMeasurable (max C 0) ?_
      exact Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs]
        exact le_trans (hC p.2) (le_max_left C 0))
    calc
      ∫ x, f x ∂μ = ∫ p, f p.2 ∂(μ.map (fun x : A => (g x, x))) := by
        exact (MeasureTheory.integral_map hpair.aemeasurable
          (hf.comp measurable_snd).aestronglyMeasurable).symm
      _ = ∫ p, f p.2 ∂((μ.map g).compProd κ) := by
        rw [hcomp]
      _ = ∫ r, (∫ x, f x ∂(κ r)) ∂(μ.map g) := by
        simpa using (MeasureTheory.Measure.integral_compProd hF_int)
