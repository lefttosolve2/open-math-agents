import OMAStatements.S_oeis_a102379

open OMA.S_oeis_a102379

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102379.main) := by
  intro h
  exact absurd (h.2 3 (by decide)).1 (by
    have hc : fixedCount 6 = 0 := by decide +kernel
    rw [show 2*3 = 6 by rfl, hc]
    have h₁ : treeCount 1 = 0 := by rw [treeCount]; decide
    have h₂ : treeCount 2 = 1 := by rw [treeCount]; norm_num [h₁]
    have h₃ : treeCount 3 = 2 := by rw [treeCount]; norm_num [h₁, h₂]
    rw [h₃]
    decide)
