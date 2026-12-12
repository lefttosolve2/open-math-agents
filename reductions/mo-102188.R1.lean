import OMAStatements.S_mo_102188
import Mathlib.MeasureTheory.Measure.LevyConvergence

-- Reduction mo-102188.R1 of Limiting distribution of the cardinal of a Markovian set
-- Credit: @para1lel
-- The transition operator acts on observables of a finite configuration.

namespace OMA.R_mo_102188_R1

open Filter MeasureTheory OMA.S_mo_102188
open scoped Topology unitInterval

/-- Integrate out the independent insertion and deletion draws at each transition. -/
def H1 : Prop :=
  let transition (f : Finset I → ℂ) (s : Finset I) : ℂ :=
    ∫ u : I, ∫ v : I, f (update s u v)
  (∀ n : ℕ, AEMeasurable (fun draws => (configuration draws n).card) drawLaw) ∧
  ∀ (n : ℕ) (g : ℕ → ℂ),
    (∫ draws, g (configuration draws n).card ∂drawLaw) =
      ∫ u : I, (transition^[n]) (fun s => g s.card) {u}

/-- Pointwise asymptotics of the deterministic transition iterates for exponential observables. -/
def H2 : Prop :=
  let transition (f : Finset I → ℂ) (s : Finset I) : ℂ :=
    ∫ u : I, ∫ v : I, f (update s u v)
  ∃ (center scale : ℕ → ℝ) (ν : ProbabilityMeasure ℝ),
    (∀ n, 0 < scale n) ∧
    (∀ x : ℝ, (ν : Measure ℝ) ≠ Measure.dirac x) ∧
    ∀ t : ℝ,
      Tendsto (fun n => ∫ u : I, (transition^[n]) (fun s =>
        Complex.exp ((t : ℂ) * (((s.card : ℝ) - center n) / scale n : ℝ) * Complex.I)) {u})
        atTop (𝓝 (charFun (ν : Measure ℝ) t))

theorem main : H1 → H2 → type_of% @OMA.S_mo_102188.main := by
  intro h1 h2
  rcases h1 with ⟨hcard, htransition⟩
  rcases h2 with ⟨center, scale, ν, hscale, hν, hlimit⟩
  refine ⟨center, scale, ν, hscale, hν, ?_⟩
  let output (n : ℕ) (draws : ℕ → I) : ℝ :=
    (((configuration draws n).card : ℝ) - center n) / scale n
  have hout (n : ℕ) : AEMeasurable (output n) drawLaw :=
    (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
      (hcard n)).sub_const _).div_const _
  refine { forall_aemeasurable := hout, tendsto := ?_ }
  rw! [Measure.map_id]
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  change Tendsto (fun n => charFun (drawLaw.map (output n)) t) atTop
    (𝓝 (charFun (ν : Measure ℝ) t))
  convert hlimit t using 1
  funext n
  change charFun (drawLaw.map (output n)) t = _
  rw [charFun_apply_real, integral_map (hout n)]
  · exact htransition n (fun k =>
      Complex.exp ((t : ℂ) * (((k : ℝ) - center n) / scale n : ℝ) * Complex.I))
  · fun_prop

end OMA.R_mo_102188_R1
