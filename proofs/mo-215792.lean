import OMAStatements.S_mo_215792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hfr x hx T hT
  by_contra hTN
  -- B is the set of bad times, τ its infimum
  obtain ⟨B, hBdef⟩ : ∃ B : Set ℝ, B = {t : ℝ | 0 ≤ t ∧ φ t x ∉ N} := ⟨_, rfl⟩
  have hBmem : ∀ t, t ∈ B ↔ (0 ≤ t ∧ φ t x ∉ N) := by
    intro t
    rw [hBdef]
    exact Iff.rfl
  have hBne : B.Nonempty := ⟨T, (hBmem T).mpr ⟨hT, hTN⟩⟩
  have hBbdd : BddBelow B := ⟨0, fun b hb => ((hBmem b).mp hb).1⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = sInf B := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτdef]
    exact le_csInf hBne (fun b hb => ((hBmem b).mp hb).1)
  have hlow : ∀ b ∈ B, τ ≤ b := by
    intro b hb
    rw [hτdef]
    exact csInf_le hBbdd hb
  have hbelow : ∀ t, 0 ≤ t → t < τ → φ t x ∈ N := by
    intro t ht0 htτ
    by_contra h
    exact absurd (hlow t ((hBmem t).mpr ⟨ht0, h⟩)) (not_le.mpr htτ)
  have hγ : Continuous fun t => φ t x := hcont x
  -- Step 1: the trajectory is in N at time τ
  have hτN : φ τ x ∈ N := by
    by_contra hnot
    have hτpos : 0 < τ := by
      rcases hτ0.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hnot
        rw [← h, h0]
        exact hInit hx
    have hmem : (fun t => φ t x) ⁻¹' Nᶜ ∈ nhds τ :=
      hγ.continuousAt.preimage_mem_nhds (hN.isOpen_compl.mem_nhds hnot)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hmin : 0 < min (ε / 2) (τ / 2) := lt_min (by linarith) (by linarith)
    have h1 : min (ε / 2) (τ / 2) ≤ ε / 2 := min_le_left _ _
    have h2 : min (ε / 2) (τ / 2) ≤ τ / 2 := min_le_right _ _
    have hin : τ - min (ε / 2) (τ / 2) ∈ Metric.ball τ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hbad : φ (τ - min (ε / 2) (τ / 2)) x ∈ Nᶜ := hball hin
    exact hbad (hbelow _ (by linarith) (by linarith))
  -- Step 2: the trajectory is on the frontier of N at time τ
  have hτfr : φ τ x ∈ frontier N := by
    rw [hN.frontier_eq]
    refine ⟨hτN, fun hint => ?_⟩
    have hmem : (fun t => φ t x) ⁻¹' (interior N) ∈ nhds τ :=
      hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hle : τ + ε ≤ sInf B := by
      apply le_csInf hBne
      intro b hb
      by_contra hlt
      push_neg at hlt
      have hbτ := hlow b hb
      have hin : b ∈ Metric.ball τ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hbint : φ b x ∈ interior N := hball hin
      exact ((hBmem b).mp hb).2 (interior_subset hbint)
    rw [← hτdef] at hle
    linarith
  -- Step 3: the inward condition at time τ pushes the infimum up
  obtain ⟨δ, hδ, hδN⟩ := hfr x hx τ hτ0 hτfr
  have hle : τ + δ ≤ sInf B := by
    apply le_csInf hBne
    intro b hb
    by_contra hlt
    push_neg at hlt
    have hbτ := hlow b hb
    have hmemN : φ (b - τ) (φ τ x) ∈ N :=
      hδN (b - τ) ⟨by linarith, by linarith⟩
    rw [← hadd, sub_add_cancel] at hmemN
    exact ((hBmem b).mp hb).2 hmemN
  rw [← hτdef] at hle
  linarith
