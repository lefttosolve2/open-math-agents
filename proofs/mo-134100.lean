import OMAStatements.S_mo_134100

open Filter OMA.S_mo_134100

theorem OMA.solution : type_of% @OMA.S_mo_134100.main := by
  intro E _ _ _ T A h hT _ hbounded hsum
  obtain ⟨C, hC⟩ := hbounded
  let p : ℕ → E := fun n ↦ prefixProduct A n h
  have hstep (n : ℕ) : dist (p n) (p (n + 1)) ≤ C * ‖A n h - T h‖ := by
    rw [dist_comm, dist_eq_norm]
    change ‖prefixProduct A n (A n h) - prefixProduct A n h‖ ≤ _
    rw [← map_sub, hT]
    exact ((prefixProduct A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hc : CauchySeq p :=
    cauchySeq_of_summable_dist ((hsum.mul_left C).of_nonneg_of_le (fun _ ↦ dist_nonneg) hstep)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨l, (hl.comp (tendsto_add_atTop_nat 1)).cesaro_smul⟩
