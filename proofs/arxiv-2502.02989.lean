import OMAStatements.S_arxiv_2502_02989
import Mathlib

open Filter Topology MeasureTheory

namespace OMA.S_arxiv_2502_02989_aux

theorem scaling_aux : ∀ {n : ℕ} (V : ℝ → ℝ) {d z M : ℝ},
    (n : ℝ) - 1 ≤ d → d < n → 0 < z → 0 < M →
    Tendsto (fun r : ℝ => V r / r ^ ((n : ℝ) - d))
      (𝓝[>] 0) (𝓝 M) →
    (fun r => V (z * r) - z ^ ((n : ℝ) - d) * V r)
      =o[𝓝[>] 0] (fun r => r ^ ((n : ℝ) - d)) := by
  intro n V d z M _ _ hz _ h
  set s := (n : ℝ) - d with hs
  have hzr : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => ?_⟩
    · have : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact mul_pos hz hr
  have h2 := h.comp hzr
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun r => z ^ s * (V (z * r) / (z * r) ^ s) - z ^ s * (V r / r ^ s))
        (𝓝[>] 0) (𝓝 (z ^ s * M - z ^ s * M)) :=
      (h2.const_mul _).sub (h.const_mul _)
    rw [sub_self] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hzs : 0 < z ^ s := Real.rpow_pos_of_pos hz s
    have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
    simp only [Function.comp_apply]
    rw [Real.mul_rpow hz.le hr0.le]
    field_simp
  · exact eventually_nhdsWithin_of_forall fun r hr h0 => absurd h0 (Real.rpow_pos_of_pos hr _).ne'

end OMA.S_arxiv_2502_02989_aux

open OMA.S_arxiv_2502_02989 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ h1 h2 hz hM h
  exact OMA.S_arxiv_2502_02989_aux.scaling_aux (n := n) (sausageVolume Ω) h1 h2 hz hM h
