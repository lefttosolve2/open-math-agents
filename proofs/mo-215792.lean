import OMAStatements.S_mo_215792

open Set

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hbound x hx T hT
  let S := {t : ℝ | φ t x ∈ N}
  have hS : IsClosed S := hN.preimage (hcont x)
  have hstart : (0 : ℝ) ∈ S := by simpa [S, h0] using hInit hx
  suffices Icc 0 T ⊆ S from this ⟨hT, le_rfl⟩
  apply (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_gt hstart
  rintro t ⟨htN, ht0, _⟩ y hy
  have hlocal : ∃ δ > (0 : ℝ), ∀ s ∈ Ico 0 δ, φ s (φ t x) ∈ N := by
    by_cases hf : φ t x ∈ frontier N
    · exact hbound x hx t ht0 hf
    · have hi : φ t x ∈ interior N := by
        by_contra hn
        exact hf (by simpa [frontier, hN.closure_eq] using (show φ t x ∈ N ∧
          φ t x ∉ interior N from ⟨htN, hn⟩))
      have he : (fun s : ℝ => φ s (φ t x)) ⁻¹' interior N ∈ nhds 0 :=
        (isOpen_interior.preimage (hcont _)).mem_nhds (by simpa [h0] using hi)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
      refine ⟨δ, hδ, fun s hs => interior_subset (hball ?_)⟩
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using hs.2
  obtain ⟨δ, hδ, hstay⟩ := hlocal
  let s := min (δ / 2) ((y - t) / 2)
  have hs : 0 < s := lt_min (by linarith) (by have : t < y := hy; linarith)
  have hsδ : s < δ := (min_le_left (δ / 2) ((y - t) / 2)).trans_lt (by linarith)
  have hsy : s + t ≤ y := by
    have h := min_le_right (δ / 2) ((y - t) / 2)
    change s ≤ (y - t) / 2 at h
    change t < y at hy
    linarith
  refine ⟨s + t, ?_, by linarith, hsy⟩
  change φ (s + t) x ∈ N
  rw [hadd]
  exact hstay s ⟨hs.le, hsδ⟩
