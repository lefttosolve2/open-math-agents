import OMAStatements.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := fun a X C hX hs hC j =>
  (tsum_of_norm_bounded (f := fun i => a i j * X i) (hs j).hasSum fun i => by simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg (a i j)) (hX i)).trans (hC j)
