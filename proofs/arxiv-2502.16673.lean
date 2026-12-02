import OMAStatements.S_arxiv_2502_16673
import Mathlib

namespace OMA.S_arxiv_2502_16673

open Filter Topology

private theorem main_proof :
    ∀ (ψ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ {0}ᶜ) →
      (∀ ζ : ℝ, Tendsto (fun η => ψ (γ ζ) η) (𝓝[≠] 0) (𝓝 ζ)) →
      Monotone γ →
      ∀ ζ : ℝ, ∃ γs ηs : ℕ → ℝ,
        (∃ C : ℝ, ∀ t, |γs t| ≤ C) ∧ (∀ t, ηs t ≠ 0) ∧ Tendsto ηs atTop (𝓝 0) ∧
          ∀ t, ψ (γs t) (ηs t) = ζ := by
  intro ψ γ hcont hlim hmono ζ
  set a := γ (ζ - 1)
  set b := γ (ζ + 1)
  have hab : a ≤ b := hmono (by linarith)
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ a η < ζ :=
    (hlim (ζ - 1)).eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ζ < ψ b η :=
    (hlim (ζ + 1)).eventually (Ioi_mem_nhds (by linarith))
  have h12 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ a η < ζ ∧ ζ < ψ b η := h1.and h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h12
  rcases h12 with ⟨δ, hδpos, hδ⟩
  let ηs : ℕ → ℝ := fun t => δ / ((t : ℝ) + 2)
  have hη_pos : ∀ t : ℕ, 0 < ηs t := fun t => div_pos hδpos (by positivity)
  have hη_ne : ∀ t : ℕ, ηs t ≠ 0 := fun t => (hη_pos t).ne'
  have hη_lt : ∀ t : ℕ, dist (ηs t) 0 < δ := fun t => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos t)]
    have h2t : (1 : ℝ) < (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hη_tendsto : Tendsto ηs atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℕ => (t : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  have hex : ∀ t : ℕ, ∃ g ∈ Set.Icc a b, ψ g (ηs t) = ζ := fun t => by
    have hpt := hδ (hη_lt t) (hη_ne t)
    have hc : ContinuousOn (fun g => ψ g (ηs t)) (Set.Icc a b) := by
      have hpair : ContinuousOn (fun g : ℝ => (g, ηs t)) (Set.Icc a b) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hmaps : Set.MapsTo (fun g : ℝ => (g, ηs t)) (Set.Icc a b) (Set.univ ×ˢ {0}ᶜ) :=
        fun g _ => ⟨trivial, hη_ne t⟩
      exact hcont.comp hpair hmaps
    exact intermediate_value_Icc hab hc ⟨hpt.1.le, hpt.2.le⟩
  choose γs hγ_mem hγ_eq using hex
  refine ⟨γs, ηs, ⟨max |a| |b|, fun t => ?_⟩, hη_ne, hη_tendsto, hγ_eq⟩
  have hmem := hγ_mem t
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hmem.1],
         by linarith [le_abs_self b, le_max_right |a| |b|, hmem.2]⟩

end OMA.S_arxiv_2502_16673

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := OMA.S_arxiv_2502_16673.main_proof
