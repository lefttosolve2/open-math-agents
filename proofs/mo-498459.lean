import OMAStatements.S_mo_498459
import Mathlib

namespace OMA.B498459

open Filter Topology

def step (k : ℕ) : ℕ → ℝ := fun n => if n < k then 0 else 1

theorem step_tendsto (k : ℕ) : Tendsto (step k) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => by
    simp [step, not_lt.mpr hn]⟩)

theorem step_cauchy (k : ℕ) : CauchySeq (step k) := (step_tendsto k).cauchySeq

end OMA.B498459

open Filter Topology UniformSpace OMA.B498459 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498459.main) := by
  intro h
  obtain ⟨q, hlim, hq⟩ := h ℝ
  let σ : ℕ → {s : ℕ → ℝ // CauchySeq s} := fun k => ⟨step k, step_cauchy k⟩
  let σ0 : {s : ℕ → ℝ // CauchySeq s} := ⟨fun _ => 0, cauchySeq_const 0⟩
  have hT : Tendsto σ atTop (𝓝 σ0) := by
    rw [tendsto_subtype_rng]
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n + 1, fun k hk => ?_⟩)
    show (0 : ℝ) = step k n
    simp only [step]
    rw [if_pos (by omega)]
  have hc := (hq.continuous.tendsto σ0).comp hT
  have h1 : ∀ k, q (σ k) = ((1 : ℝ) : Completion ℝ) := by
    intro k
    apply tendsto_nhds_unique (hlim (σ k))
    exact (Completion.continuous_coe ℝ).continuousAt.tendsto.comp (step_tendsto k)
  have h0 : q σ0 = ((0 : ℝ) : Completion ℝ) := by
    apply tendsto_nhds_unique (hlim σ0)
    exact tendsto_const_nhds
  have hc' : Tendsto (fun _ : ℕ => ((1 : ℝ) : Completion ℝ)) atTop (𝓝 ((0 : ℝ) : Completion ℝ)) := by
    have := hc
    rw [h0] at this
    refine this.congr (fun k => ?_)
    exact h1 k
  have e := tendsto_nhds_unique tendsto_const_nhds hc'
  have := Completion.coe_injective ℝ e
  norm_num at this
