import OMAStatements.S_mo_319587

open OMA.S_mo_319587

namespace OMA.P_mo_319587

lemma bo_mono (f : ℕ → C(ℝ, ℝ)) {x x' r s : ℝ} (h : Metric.ball x' r ⊆ Metric.ball x s) :
    ballOscillation f x' r ≤ ballOscillation f x s := by
  unfold ballOscillation
  refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
  exact le_iSup_of_le n (le_iSup_of_le ⟨y.1, h y.2⟩ (le_iSup_of_le ⟨z.1, h z.2⟩ le_rfl))

lemma le_bo (f : ℕ → C(ℝ, ℝ)) {x r y z : ℝ} (hy : y ∈ Metric.ball x r)
    (hz : z ∈ Metric.ball x r) (n : ℕ) :
    edist (f n y) (f n z) ≤ ballOscillation f x r := by
  unfold ballOscillation
  exact le_iSup_of_le n (le_iSup_of_le ⟨y, hy⟩ (le_iSup_of_le ⟨z, hz⟩ le_rfl))

end OMA.P_mo_319587

theorem OMA.solution : type_of% @OMA.S_mo_319587.main := by
  intro f
  refine ⟨?_, ?_⟩
  · intro x c hc
    unfold localOscillation at hc
    obtain ⟨⟨r, hr⟩, hrc⟩ := iInf_lt_iff.1 hc
    have hb : Metric.ball x (r / 2) ∈ nhds x := Metric.ball_mem_nhds x (by linarith)
    filter_upwards [hb] with x' hx'
    have h1 : localOscillation f x' ≤ ballOscillation f x' (r / 2) := by
      unfold localOscillation
      exact iInf_le_of_le ⟨r / 2, by linarith⟩ le_rfl
    have h2 : ballOscillation f x' (r / 2) ≤ ballOscillation f x r := by
      apply OMA.P_mo_319587.bo_mono
      intro w hw
      rw [Metric.mem_ball] at hw hx' ⊢
      calc dist w x ≤ dist w x' + dist x' x := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hw hx'
        _ = r := by ring
    exact lt_of_le_of_lt (h1.trans h2) hrc
  · intro x
    rw [Metric.equicontinuousAt_iff]
    constructor
    · intro h ε hε
      have hlt : localOscillation f x < ENNReal.ofReal ε := by
        rw [h]; exact ENNReal.ofReal_pos.2 hε
      unfold localOscillation at hlt
      obtain ⟨⟨r, hr⟩, hrc⟩ := iInf_lt_iff.1 hlt
      refine ⟨r, hr, fun y hy n => ?_⟩
      have h1 := OMA.P_mo_319587.le_bo f (Metric.mem_ball_self hr) hy n
      have h2 := lt_of_le_of_lt h1 hrc
      rw [edist_dist] at h2
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
    · intro h
      apply le_antisymm _ (zero_le)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨δ, hδ, hδ'⟩ := h ((ε : ℝ) / 2) (by positivity)
      rw [zero_add]
      unfold localOscillation
      refine iInf_le_of_le ⟨δ, hδ⟩ ?_
      unfold ballOscillation
      refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
      have hy := hδ' y y.2 n
      have hz := hδ' z z.2 n
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have t := dist_triangle (f n y) (f n x) (f n z)
      rw [dist_comm (f n y) (f n x)] at t
      linarith
