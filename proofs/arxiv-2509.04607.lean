import OMAStatements.S_arxiv_2509_04607

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  intro Λ Ξ _ _ _ _ _ _ p hp hrank Γ hanti hfin hinter
  set K := p.ker
  have hne : ∀ n, (Γ n).relIndex K ≠ 0 := fun n =>
    ne_zero_of_dvd_ne_zero (hfin n).index_ne_zero (AddSubgroup.relIndex_dvd_index_of_normal _ _)
  have hid : ∀ n, ((Γ n).map p).index / ((Γ n).index : ℝ) = ((((Γ n).relIndex K : ℕ) : ℝ))⁻¹ := by
    intro n
    have h1 := AddSubgroup.relIndex_mul_index (le_sup_left : Γ n ≤ Γ n ⊔ K)
    rw [AddSubgroup.relIndex_sup_left] at h1
    rw [AddSubgroup.index_map, p.range_eq_top_of_surjective hp, AddSubgroup.index_top, mul_one,
      ← h1]
    have h2 : (Γ n ⊔ K).index ≠ 0 := by
      intro h; rw [h, mul_zero] at h1; exact (hfin n).index_ne_zero h1.symm
    push_cast
    field_simp
    rfl
  have hKne : ∃ x ∈ K, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective p := by
      rw [injective_iff_map_eq_zero]
      intro x hx; exact hcon x (by simpa [K] using hx)
    have e := LinearEquiv.ofBijective p.toIntLinearMap ⟨hinj, hp⟩
    exact absurd e.finrank_eq (ne_of_gt hrank)
  obtain ⟨x, hxK, hx0⟩ := hKne
  have hmono : Monotone fun n => (Γ n).relIndex K := fun m n hmn =>
    AddSubgroup.relIndex_le_of_le_left (hanti hmn) (hne n)
  have hunb : ∀ N, ∃ n, N ≤ (Γ n).relIndex K := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := hcon
    have hmem : ∀ n, N.factorial • x ∈ Γ n := fun n =>
      (AddSubgroup.nsmul_mem_of_relIndex_ne_zero_of_dvd (hne n) hxK
        (fun m hm hle => Nat.dvd_factorial hm (le_of_lt (lt_of_le_of_lt hle (hN n))))).1
    have h0 : N.factorial • x ∈ (⨅ n, Γ n) := AddSubgroup.mem_iInf.2 hmem
    rw [hinter, AddSubgroup.mem_bot] at h0
    rw [← natCast_zsmul, smul_eq_zero] at h0
    rcases h0 with h | h
    · exact Nat.factorial_ne_zero N (by exact_mod_cast h)
    · exact hx0 h
  have ht : Filter.Tendsto (fun n => (Γ n).relIndex K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone hmono hunb
  simp_rw [hid]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
