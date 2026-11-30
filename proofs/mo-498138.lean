import OMAStatements.S_mo_498138

private theorem prime_iff_no_shifted_factors {k : ℕ} (hk : 2 ≤ k) :
    k.Prime ↔ ∀ u v : ℕ, k ≠ (u + 2) * (v + 2) := by
  rw [Nat.prime_iff_not_exists_mul_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, h⟩ u v rfl
    have hu : u + 2 < (u + 2) * (v + 2) := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < v + 2 by omega)
        (show 0 < u + 2 by omega)
    have hv : v + 2 < (u + 2) * (v + 2) := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < u + 2 by omega)
        (show 0 < v + 2 by omega)
    exact h ⟨u + 2, v + 2, hu, hv, rfl⟩
  · intro h
    refine ⟨hk, ?_⟩
    rintro ⟨a, b, ha, hb, hab⟩
    have ha₂ : 2 ≤ a := by
      by_contra! hlt
      interval_cases a <;> simp_all
    have hb₂ : 2 ≤ b := by
      by_contra! hlt
      interval_cases b <;> simp_all
    apply h (a - 2) (b - 2)
    rwa [Nat.sub_add_cancel ha₂, Nat.sub_add_cancel hb₂, eq_comm]

theorem OMA.solution : type_of% @OMA.S_mo_498138.main := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (x + 1)
    have hn : 1 ≤ x + 1 + y := by omega
    have hk : 2 ≤ (x + 1 + y) * (x + 1 + y) + 1 := by
      have := Nat.mul_le_mul hn hn
      omega
    exact ⟨x + 1 + y, by omega, (prime_iff_no_shifted_factors hk).mpr hy⟩
  · intro h x
    obtain ⟨n, hn, hp⟩ := h x
    refine ⟨n - x, ?_⟩
    rw [Nat.add_comm x, Nat.sub_add_cancel hn]
    exact (prime_iff_no_shifted_factors hp.two_le).mp hp
