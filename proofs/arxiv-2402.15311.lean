import OMAStatements.S_arxiv_2402_15311
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  classical
  intro V inst N a u v du dv ha hu hv hineq h0 T hT k
  let w := fun (s : ℝ) (i : V) => u s i - v s i
  have hd (s : ℝ) (hs : 0 ≤ s) (i : V) : HasDerivWithinAt (fun z => w z i) (du s i - dv s i) (Ici 0) s :=
    (hu s hs i).sub (hv s hs i)
  let S : Set ℝ := {s | ∀ i, 0 ≤ w s i}
  have hc : IsClosed (S ∩ Icc 0 T) := by
    have he : S ∩ Icc 0 T = ⋂ i : V, {s | s ∈ Icc 0 T ∧ 0 ≤ w s i} := by
      ext s
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, S]
      exact ⟨fun h i => ⟨h.2, h.1 i⟩, fun h => ⟨fun i => (h i).2, (h k).1⟩⟩
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_Icc.isClosed_le (f := fun _ => (0 : ℝ)) (g := fun s => w s i) continuousOn_const
    intro s hs
    exact (hd s hs.1 i).continuousWithinAt.mono Icc_subset_Ici_self
  have hz : (0 : ℝ) ∈ S := fun i => sub_nonneg.mpr (h0 i)
  have hr : ∀ x ∈ S ∩ Ico 0 T, S ∈ 𝓝[>] x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.2.1
    change ∀ᶠ z in 𝓝[>] x, ∀ i, 0 ≤ w z i
    apply eventually_all.mpr
    intro i
    have hd' := (hd x hx0 i).mono (Ioi_subset_Ici hx0)
    rcases (hx.1 i).eq_or_lt with he | hp
    · have eqi : u x i = v x i := by change 0 = u x i - v x i at he; linarith
      have hsum : (∑ j ∈ N i, a x i j * (v x j - v x i)) ≤ ∑ j ∈ N i, a x i j * (u x j - u x i) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (ha x hx0 i j hj)
        rw [eqi]
        exact sub_le_sub_right (sub_nonneg.mp (hx.1 j)) _
      have hpos : 0 < du x i - dv x i := by linarith [hineq x hx0 i]
      have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).mp hd'
      filter_upwards [hsl.eventually_const_lt hpos, self_mem_nhdsWithin] with z hz hz'
      rw [slope_def_field] at hz
      have hzx : 0 < z - x := sub_pos.mpr hz'
      have h := (div_pos_iff_of_pos_right hzx).mp hz
      simpa [← he] using h.le
    · exact (hd'.continuousWithinAt.tendsto.eventually_const_lt hp).mono fun _ h => h.le
  have hlast := hc.Icc_subset_of_forall_mem_nhdsWithin hz hr (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
  exact sub_nonneg.mp (hlast k)
