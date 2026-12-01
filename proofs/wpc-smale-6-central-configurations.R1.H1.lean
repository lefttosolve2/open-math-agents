import OMAReductions.R_wpc_smale_6_central_configurations_R1

-- Step wpc-smale-6-central-configurations.R1.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R1
-- Credit: @Tarard
-- H1 := ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → n ≤ 2 →     ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →       ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1.H1 := by
  intro n m _ hn
  refine ⟨{fun i : Fin n => ((i : ℕ) : ℂ)}, fun q hq =>
    ⟨fun i : Fin n => ((i : ℕ) : ℂ), Finset.mem_singleton_self _, ?_⟩⟩
  obtain ⟨hinj, -⟩ := hq
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact ⟨1, 0, one_ne_zero, fun i => Fin.elim0 i⟩
  · refine ⟨1, q 0, one_ne_zero, fun i => ?_⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    simp
  · refine ⟨q 1 - q 0, q 0, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro h
      have h10 : q 1 = q 0 := sub_eq_zero.mp h
      exact absurd (hinj h10) (by decide)
    · simp
    · simp
