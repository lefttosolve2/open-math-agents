import OMAStatements.S_mo_215792
import Mathlib

/-!
# Positive invariance from a boundary inward condition

Proves `OMA.S_mo_215792.main` by a first-exit-time argument: if `φ t x ∉ N` for some
`x ∈ Init` and `t ≥ 0`, let `t₀ = sInf {τ ∈ [0, t] | φ τ x ∉ N}`. Openness of
`(φ · x)⁻¹' Nᶜ` forces `t₀ ∉ E` (so `φ t₀ x ∈ N` and `t₀ < t`), openness of
`(φ · x)⁻¹' interior N` forces `φ t₀ x ∉ interior N` (so `φ t₀ x ∈ frontier N`),
and the boundary inward condition over `[0, δ)` pushes the lower bound on `E` to
`t₀ + δ`, contradicting `t₀ = sInf E`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hsemi hcont hN hInit hfront x hx t ht
  by_contra hnot
  let E : Set ℝ := {τ ∈ Set.Icc 0 t | φ τ x ∉ N}
  have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ hτ => hτ.1.1⟩
  let t₀ : ℝ := sInf E
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hE_ne (fun _ hτ => hτ.1.1)
  have ht₀_le : t₀ ≤ t := csInf_le hE_bdd ⟨⟨ht, le_rfl⟩, hnot⟩
  have ht₀_notMem : t₀ ∉ E := by
    intro ht₀E
    have hφ0 : φ 0 x ∈ N := by rw [h0 x]; exact hInit hx
    have hτ_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (fun h => by rw [h] at hφ0; exact ht₀E.2 hφ0)
    have hU : IsOpen ((fun u => φ u x) ⁻¹' Nᶜ) := hN.isOpen_compl.preimage (hcont x)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.1 hU t₀ ht₀E.2
    let τ' : ℝ := max 0 (t₀ - ε / 2)
    have hτ'_lt : τ' < t₀ := max_lt hτ_pos (by linarith)
    have hτ'_le : τ' ≤ t := le_trans hτ'_lt.le ht₀_le
    have hτ'_dist : dist τ' t₀ < ε := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hτ'_lt.le)]
      have h1 : t₀ - ε / 2 ≤ τ' := le_max_right _ _
      linarith
    have hτ'_mem : τ' ∈ E := ⟨⟨le_max_left _ _, hτ'_le⟩, hball hτ'_dist⟩
    exact absurd (csInf_le hE_bdd hτ'_mem) (not_le_of_gt hτ'_lt)
  have ht₀_in : φ t₀ x ∈ N := by
    by_contra h
    exact ht₀_notMem ⟨⟨ht₀_nonneg, ht₀_le⟩, h⟩
  have ht₀_front : φ t₀ x ∈ frontier N := by
    refine ⟨subset_closure ht₀_in, ?_⟩
    intro hint
    have hU : IsOpen ((fun u => φ u x) ⁻¹' interior N) := isOpen_interior.preimage (hcont x)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.1 hU t₀ hint
    have hlb : t₀ + ε ≤ t₀ := by
      refine le_csInf hE_ne fun τ hτ => ?_
      have hlt : t₀ < τ := lt_of_le_of_ne (csInf_le hE_bdd hτ) (fun h => ht₀_notMem (h ▸ hτ))
      by_contra hlt_eps
      have hdist : dist τ t₀ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]
        linarith
      exact hτ.2 (interior_subset (hball hdist))
    linarith
  obtain ⟨δ, hδ_pos, hδ_stay⟩ := hfront x hx t₀ ht₀_nonneg ht₀_front
  have hlb : t₀ + δ ≤ t₀ := by
    refine le_csInf hE_ne fun τ hτ => ?_
    have hlt : t₀ < τ := lt_of_le_of_ne (csInf_le hE_bdd hτ) (fun h => ht₀_notMem (h ▸ hτ))
    by_contra hlt_delta
    have hs_mem : τ - t₀ ∈ Set.Ico 0 δ := ⟨sub_nonneg.2 hlt.le, by linarith⟩
    have hstay := hδ_stay (τ - t₀) hs_mem
    rw [← hsemi (τ - t₀) t₀ x, sub_add_cancel] at hstay
    exact hτ.2 hstay
  linarith
