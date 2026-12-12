import OMAStatements.S_oeis_a211175

/-!
Assume that only finitely many k give a prime k ^ 2 + 1. The index k = 1 gives the prime 2, so
the set of such indices has a greatest element, called last. For k > last the number k ^ 2 + 1
is not prime. A prime divisor p of k ^ 2 + 1 makes -1 a square modulo p, so p = 2 or p is
congruent to 1 modulo 4. Conversely, 2 divides (2 * last + 1) ^ 2 + 1, and for a prime p
congruent to 1 modulo 4 there is y with y ^ 2 = -1 modulo p, and then p divides k ^ 2 + 1 for
k = y + p * (last + 1), which is larger than last.
-/

open OMA.S_oeis_a211175 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hfin
  have hne : primeIndices.Nonempty := ⟨1, by
    show (1 ^ 2 + 1).Prime
    norm_num⟩
  have hne' : hfin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact hne
  have hmem : hfin.toFinset.max' hne' ∈ primeIndices :=
    (Set.Finite.mem_toFinset hfin).1 (Finset.max'_mem _ hne')
  have hle : ∀ k, k ∈ primeIndices → k ≤ hfin.toFinset.max' hne' := fun k hk =>
    Finset.le_max' _ k ((Set.Finite.mem_toFinset hfin).2 hk)
  generalize hfin.toFinset.max' hne' = last at hmem hle
  refine ⟨last, ⟨hmem, hle⟩, ?_⟩
  have hbig : ∀ k, last < k → ¬ (k ^ 2 + 1).Prime := fun k hk hp =>
    absurd (hle k hp) (not_le.2 hk)
  ext p
  simp only [row, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, -, -, -, hdvd⟩
    by_cases h2 : p = 2
    · exact Or.inl h2
    · refine Or.inr ⟨hp, ?_⟩
      have := Fact.mk hp
      have h3 : p % 4 ≠ 3 := by
        apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (k : ZMod p))
        have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
        push_cast at h0
        linear_combination h0
      have hodd := hp.eq_two_or_odd.resolve_left h2
      omega
  · rintro (rfl | ⟨hp, h4⟩)
    · refine ⟨Nat.prime_two, 2 * last + 1, by omega, WithTop.coe_lt_top _, hbig _ (by omega), ?_⟩
      exact ⟨2 * last ^ 2 + 2 * last + 1, by ring⟩
    · have := Fact.mk hp
      obtain ⟨y, hy⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
      have hlt : last < y.val + p * (last + 1) := by
        have := hp.pos
        nlinarith
      refine ⟨hp, y.val + p * (last + 1), hlt, WithTop.coe_lt_top _, hbig _ hlt, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, ZMod.natCast_self, zero_mul, add_zero]
      rw [pow_two, ← hy]
      ring
