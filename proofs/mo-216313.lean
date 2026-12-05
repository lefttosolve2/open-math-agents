import OMAStatements.S_mo_216313
import Mathlib
open MeasureTheory Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hm hc hi hu
  classical
  let U : Ω → E := fun w => if h : ∃ x, Sol w x then h.choose else Classical.arbitrary E
  have h : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [hc, hi, hu] with w c i uniq
    obtain ⟨r, hr, x, hx⟩ := c id strictMono_id
    have ex : ∃ x, Sol w x := ⟨x, i r x hr hx⟩
    have hs : Sol w (U w) := by simpa [U, ex] using ex.choose_spec
    refine ⟨hs, ?_⟩
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r, hr, y, hy⟩ := c (ns ∘ φ) hnsφ
    have hSol : Sol w y := i (ns ∘ φ ∘ r) y (hnsφ.comp hr) (by
      simpa [Function.comp_def] using hy)
    have he : y = U w := uniq y (U w) hSol hs
    refine ⟨φ ∘ r, ?_⟩
    simpa [Function.comp_def, he] using hy
  refine ⟨U, ?_, h⟩
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hm n).aemeasurable) (h.mono fun _ hw => hw.2)
