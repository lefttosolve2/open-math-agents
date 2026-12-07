import OMAStatements.S_mo_450952
import Mathlib

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_450952.main := by
  intro X _ _ _ _ μ _ _ _ _ hμ _ _ _ C hC1 hCtop hC l _ hl r hr _
  obtain ⟨s, hs0, hsr, hs3⟩ := hC r hr
  obtain ⟨u, -, hu, hv⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x : X => ball x s) Set.univ (fun _ => s) 2 (by norm_num) (fun _ _ => hs0.le) s
    (fun _ _ => le_rfl) fun x _ => ⟨x, mem_ball_self hs0⟩
  obtain ⟨v, hvu, hvf, hcov⟩ := isCompact_univ.elim_finite_subcover_image (b := u)
    (c := fun x => ball x (3 * s)) (fun _ _ => isOpen_ball) fun y _ => by
    obtain ⟨b, hb, ⟨z, hz1, hz2⟩, -⟩ := hv y trivial
    exact Set.mem_biUnion hb (by
      rw [mem_ball] at *; linarith [dist_triangle y z b, dist_comm y z])
  obtain ⟨F, rfl⟩ := hvf.exists_finset_coe
  refine ⟨s, hs0, hsr, F, hu.subset hvu, ?_⟩
  calc l * μ Set.univ < C⁻¹ * μ Set.univ := ENNReal.mul_lt_mul_left hμ (measure_ne_top μ _) hl
    _ ≤ C⁻¹ * (C * ∑ x ∈ F, μ (ball x s)) := by
      gcongr
      calc μ Set.univ ≤ μ (⋃ x ∈ F, ball x (3 * s)) := measure_mono (by simpa using hcov)
        _ ≤ ∑ x ∈ F, μ (ball x (3 * s)) := measure_biUnion_finset_le F _
        _ ≤ ∑ x ∈ F, C * μ (ball x s) := Finset.sum_le_sum fun x _ => hs3 x
        _ = C * ∑ x ∈ F, μ (ball x s) := (Finset.mul_sum ..).symm
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (zero_lt_one.trans_le hC1).ne' hCtop.ne, one_mul]
