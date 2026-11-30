import OMAStatements.S_mo_294375

open OMA.S_mo_294375

theorem OMA.solution : type_of% @OMA.S_mo_294375.main := by
  intro R _ _ _ hAss M _ _
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have hex : ∃ n : ℕ, ∀ r ∈ IsLocalRing.maximalIdeal R ^ n, r • x = 0 := hx
  classical
  have hn : ∀ r ∈ IsLocalRing.maximalIdeal R ^ Nat.find hex, r • x = 0 := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hx0
    have := hn 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    simpa using this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  have hmin : ¬ ∀ r ∈ IsLocalRing.maximalIdeal R ^ k, r • x = 0 :=
    Nat.find_min hex (by omega)
  push_neg at hmin
  obtain ⟨r, hr, hrx⟩ := hmin
  have hmem : IsLocalRing.maximalIdeal R ∈ Ass R (M ⧸ torsionSub (IsLocalRing.maximalIdeal R) M) := by
    refine ⟨(IsLocalRing.maximalIdeal.isMaximal R).isPrime, r • x,
      fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · rw [smul_smul]
      apply hn
      rw [mul_comm, hk, pow_succ]
      exact Ideal.mul_mem_mul hr hs
    · by_contra hsm
      have hu : IsUnit s := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hsm
      exact hrx ((hu.smul_eq_zero).1 hs)
  rw [hAss M] at hmem
  exact hmem
