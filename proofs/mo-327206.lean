import OMAStatements.S_mo_327206
open MeasureTheory Filter Set
open scoped ENNReal

namespace D7Expose327206

theorem expose {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) (hfS : f ∈ S)
    (hS : ∀ g ∈ S, ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1) :
    ∃ h : X → ℝ, Integrable h μ ∧
      ∀ g ∈ S, g ≠ f → (∫ x, g x * h x ∂μ) < ∫ x, f x * h x ∂μ := by
  let h : X → ℝ := fun x => 2 * f x - 1
  have hm : AEStronglyMeasurable h μ :=
    ((Lp.aestronglyMeasurable f).const_mul 2).sub aestronglyMeasurable_const
  have hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1 := by
    filter_upwards [hf] with x hx
    rcases hx with hx | hx <;> norm_num [h, hx]
  have hi : Integrable h μ := (integrable_const (1 : ℝ)).mono' hm hb
  have integ (g : Lp ℝ 2 μ) : Integrable (fun x => g x * h x) μ :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp g)).mul_bdd hm hb
  refine ⟨h, hi, ?_⟩
  intro g hg hne
  have hle : (fun x => g x * h x) ≤ᵐ[μ] fun x => f x * h x := by
    filter_upwards [hf, hS g hg] with x hx hgx
    rcases hx with hx | hx <;> simp only [h, hx] <;> nlinarith [hgx.1, hgx.2]
  have hleint := integral_mono_ae (integ g) (integ f) hle
  by_contra hnot
  have heqint : (∫ x, g x * h x ∂μ) = ∫ x, f x * h x ∂μ :=
    le_antisymm hleint (le_of_not_gt hnot)
  have heqae := (integral_eq_iff_of_ae_le (integ g) (integ f) hle).1 heqint
  apply hne
  apply Lp.ext
  filter_upwards [heqae, hf] with x hx hfx
  rcases hfx with hfx | hfx <;> dsimp [h] at hx <;> rw [hfx] at hx <;> linarith

end D7Expose327206

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := @D7Expose327206.expose
