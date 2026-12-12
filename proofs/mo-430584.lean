import OMAStatements.S_mo_430584
open Filter Topology MulAction

theorem OMA.solution : type_of% @OMA.S_mo_430584.main := by
  intro I G X _ _ _ _ block E a q opp gen comm cont hq h1 roots x
  refine ⟨fun ha => ?_, fun h => h a⟩
  let H := stabilizer G x
  have cross (i j) (hij : block i ≠ block j) (u : ℝ) : E i j u ∈ H := by
    obtain ⟨b, hb, law⟩ := roots i j hij
    have fix : b • x = x := by
      rcases hb with rfl | rfl
      · exact ha
      · exact inv_smul_eq_iff.mpr ha.symm
    have step (v : ℝ) : dist (E i j (q*v) • x) x = dist (E i j v • x) x := by
      have h := dist_smul b (E i j v • x) x
      rw [← mul_smul, law, mul_smul, fix] at h
      exact h
    have eq (n : ℕ) : dist (E i j (q^n*u) • x) x = dist (E i j u • x) x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, step, ih]
    have tend : Tendsto (fun n : ℕ => q^n*u) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).mul_const u
    have limit : Tendsto (fun n : ℕ => dist (E i j (q^n*u) • x) x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, dist_self] using
        ((cont i j hij x).comp tend).dist (tendsto_const_nhds (x := x))
    simp_rw [eq] at limit
    exact mem_stabilizer_iff.mpr (dist_eq_zero.mp
      (tendsto_nhds_unique tendsto_const_nhds limit))
  have top : H = ⊤ := by
    apply gen
    intro i j hij u
    by_cases h : block i = block j
    · obtain ⟨k, hk⟩ := opp i
      have hkj : block k ≠ block j := by rw [← h]; exact Ne.symm hk
      rw [comm i j k hij (ne_of_apply_ne _ hk) (ne_of_apply_ne _ hkj.symm) u]
      have r := cross i k hk u
      have s := cross k j hkj 1
      exact H.mul_mem (H.mul_mem (H.mul_mem r s) (H.inv_mem r)) (H.inv_mem s)
    · exact cross i j h u
  intro g
  exact mem_stabilizer_iff.mp (show g ∈ H by rw [top]; exact Subgroup.mem_top g)
