import OMAStatements.S_mo_215792
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hsem hcont hclosed hinit hbd x hx t ht
  let A := (fun u : ℝ => φ u x) ⁻¹' N
  have hc : IsClosed A := hclosed.preimage (hcont x)
  have hz : (0 : ℝ) ∈ A := by simpa [A, h0] using hinit hx
  obtain ⟨u, hu, hmax⟩ := (isCompact_Icc.inter_left hc).exists_isGreatest (show (A ∩ Icc 0 t).Nonempty from ⟨0, hz, le_rfl, ht⟩)
  by_cases he : u = t
  · exact he ▸ hu.1
  have hut : u < t := lt_of_le_of_ne hu.2.2 he
  have R : ∃ δ > (0 : ℝ), Ico u (u+δ) ⊆ A := by
    by_cases hi : φ u x ∈ interior N
    · obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage (hcont x)) u hi
      refine ⟨δ, hd, fun v hv => (show φ v x ∈ N from interior_subset (hs (show v ∈ Metric.ball u δ from ?_))) ⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hv.2]
    · obtain ⟨δ, hd, hs⟩ := hbd x hx u hu.2.1 (show φ u x ∈ frontier N from ⟨subset_closure hu.1, hi⟩)
      refine ⟨δ, hd, fun v hv => ?_⟩
      have hh := hs (v-u) (show v-u ∈ Ico 0 δ by constructor <;> linarith [hv.1, hv.2])
      rwa [← hsem, sub_add_cancel] at hh
  obtain ⟨δ, hd, hs⟩ := R
  let v := min t (u + δ/2)
  have huv : u < v := lt_min hut (by linarith)
  have hv := hmax (show v ∈ A ∩ Icc 0 t from ⟨hs ⟨huv.le, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, hu.2.1.trans huv.le, min_le_left _ _⟩)
  exact (not_le_of_gt huv hv).elim
