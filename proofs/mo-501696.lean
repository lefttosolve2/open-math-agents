import OMAStatements.S_mo_501696

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro h
  let W : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (Set.range fun k : ℕ => Pi.single k (1 : ℚ))
  have hfin : ∀ x ∈ W, ∃ N : ℕ, ∀ k, N ≤ k → x k = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨j + 1, fun k hk => by simp [Pi.single_apply, show k ≠ j by omega]⟩
    | zero => exact ⟨0, fun k _ => rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨N1, h1⟩ := hy; obtain ⟨N2, h2⟩ := hz
      exact ⟨max N1 N2, fun k hk => by
        simp [h1 k (le_of_max_le_left hk), h2 k (le_of_max_le_right hk)]⟩
    | smul c y _ hy =>
      obtain ⟨N, hN⟩ := hy
      exact ⟨N, fun k hk => by simp [hN k hk]⟩
  let ones : ℕ → ℚ := fun _ => 1
  have hones : ones ∉ W := by
    intro hm
    obtain ⟨N, hN⟩ := hfin ones hm
    have := hN N le_rfl
    simp [ones] at this
  have hq : W.mkQ ones ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hones
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℚ ((ℕ → ℚ) ⧸ W), ψ (W.mkQ ones) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp hc)
  obtain ⟨s, α, hφ⟩ := h ℚ (ψ ∘ₗ W.mkQ)
  have hα : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have hmem : Pi.single k (1 : ℚ) ∈ W := Submodule.subset_span ⟨k, rfl⟩
    have e := hφ (Pi.single k 1)
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero] at e
    simp [Pi.single_apply, hk] at e
    exact e.symm
  have e := hφ ones
  rw [Finset.sum_eq_zero (fun k hk => by rw [hα k hk, zero_mul])] at e
  exact hψ e
