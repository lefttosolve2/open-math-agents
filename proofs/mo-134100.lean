import OMAStatements.S_mo_134100

theorem OMA.solution : type_of% @OMA.S_mo_134100.main := by
  intro E _ _ _ T A h hT _ ⟨C, hC⟩ hA
  let u : ℕ → E := fun n => OMA.S_mo_134100.prefixProduct A n h
  let d : ℕ → E := fun n => u (n + 1) - u n
  have hb (n : ℕ) : ‖d n‖ ≤ C * ‖A n h - T h‖ := by
    rw [hT]
    change ‖OMA.S_mo_134100.prefixProduct A (n + 1) h -
      OMA.S_mo_134100.prefixProduct A n h‖ ≤ C * ‖A n h - h‖
    rw [OMA.S_mo_134100.prefixProduct, ContinuousLinearMap.comp_apply, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hd : Summable d := (hA.mul_left C).of_norm_bounded hb
  let L := (∑' n, d n) + u 0
  have ht : Filter.Tendsto u Filter.atTop (nhds L) := by
    have htel (n : ℕ) : (∑ i ∈ Finset.range n, d i) + u 0 = u n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_right_comm, ih]
        simp [d]
    simpa only [htel] using hd.hasSum.tendsto_sum_nat.add
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => u 0) Filter.atTop (nhds (u 0)))
  exact ⟨L, (ht.comp (Filter.tendsto_add_atTop_nat 1)).cesaro_smul⟩
