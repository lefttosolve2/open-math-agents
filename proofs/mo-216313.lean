import OMAStatements.S_mo_216313
import Mathlib

/-!
Pointwise, every subsequence has a further subsequence converging to a solution, and solutions are
unique, so all subsequential limits agree and the whole sequence converges to the solution. The limit,
chosen when it exists, is an a.e. limit of measurable maps, hence a.e. measurable.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu h1 h2 h3
  classical
  have key : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    obtain ⟨r₀, hr₀, x₀, hx₀⟩ := hw1 id strictMono_id
    have hS₀ : Sol w x₀ := hw2 r₀ x₀ hr₀ hx₀
    refine ⟨x₀, hS₀, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
    obtain ⟨φ, hφ, hsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r, hr, x, hx⟩ := hw1 (ns ∘ φ) hsφ
    have hSx : Sol w x := hw2 (ns ∘ φ ∘ r) x (hsφ.comp hr) hx
    have hxe : x = x₀ := hw3 x x₀ hSx hS₀
    subst hxe
    exact ⟨φ ∘ r, hx⟩
  let U : Ω → E := fun w =>
    if h : ∃ x, Tendsto (fun n => u n w) atTop (𝓝 x) then h.choose else Classical.arbitrary E
  have hfin : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [key] with w ⟨x, hSx, hTx⟩
    have hex : ∃ x, Tendsto (fun n => u n w) atTop (𝓝 x) := ⟨x, hTx⟩
    have hU : U w = x := (dif_pos hex).trans (tendsto_nhds_unique hex.choose_spec hTx)
    rw [hU]
    exact ⟨hSx, hTx⟩
  exact ⟨U, aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hu n).aemeasurable)
    (hfin.mono fun w hw => hw.2), hfin⟩
