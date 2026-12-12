import OMAStatements.S_arxiv_2611_15505

/- If g existed, Σ z_i (B g)_i > 0 (all terms ≥ 0, one > 0), but swapping sums and using yᵀE = zᵀB it equals Σ y_i (E g)_i = 0. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_15505.main := by
  intro m n d E B y z hz hzpos hyz
  rintro ⟨g, hE, hB⟩
  have hpos : 0 < ∑ i, z i * ∑ j, B i j * g j := by
    obtain ⟨i0, hi0⟩ := hzpos
    calc (0 : ℝ) < z i0 * ∑ j, B i0 j * g j := mul_pos hi0 (hB i0)
      _ ≤ ∑ i, z i * ∑ j, B i j * g j :=
        Finset.single_le_sum (f := fun i => z i * ∑ j, B i j * g j)
          (fun i _ => mul_nonneg (hz i) (hB i).le) (Finset.mem_univ i0)
  have hzero : ∑ i, z i * ∑ j, B i j * g j = ∑ i, y i * ∑ j, E i j * g j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => y i * (E i j * g j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hyz j
    calc ∑ i, z i * (B i j * g j) = (∑ i, z i * B i j) * g j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, y i * E i j) * g j := by rw [this]
      _ = ∑ i, y i * (E i j * g j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hzero] at hpos
  simp [hE] at hpos
