import OMAStatements.S_mo_484365

theorem OMA.solution : type_of% @OMA.S_mo_484365.main := by
  intro R _ _ _ n m hn
  have annihilates {I : Ideal R} (hI : I * m = ⊥) :
      I ≤ (⊥ : Ideal R).colon (m : Set R) := by
    intro x hx
    apply Submodule.mem_colon.mpr
    intro y hy
    rw [← hI]
    exact Ideal.mul_mem_mul hx hy
  constructor
  · intro h I hI
    rw [← h]
    apply annihilates
    rcases lt_or_eq_of_le (Ideal.mul_le_left : I * m ≤ I) with hlt | he
    · exact hI.2 _ hlt
    · exfalso
      have hpow : ∀ k : ℕ, I * m ^ k = I := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ← mul_assoc, ih, he]
      exact hI.1 (by simpa [hn] using (hpow (n + 1)).symm)
  · intro h
    apply le_antisymm _ (annihilates (by rw [← pow_succ, hn]))
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · let J : Ideal R := Ideal.span {x}
      have hxJ : x ∈ J := Ideal.mem_span_singleton_self x
      have hJ : IsAtom J := by
        refine ⟨fun hzero => hx0 (Ideal.span_singleton_eq_bot.mp hzero), ?_⟩
        intro K hK
        by_contra hK0
        have hne : ∃ y ∈ K, y ≠ (0 : R) := by
          by_contra! h
          apply hK0
          exact le_antisymm (fun y hy => by simpa using h y hy) bot_le
        obtain ⟨y, hy, hy0⟩ := hne
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hK.le hy : y ∈ J)
        have hau : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp (fun ha =>
          hy0 (by
            have hh := Submodule.mem_colon.mp hx a ha
            simpa [mul_comm] using hh))
        apply hK.not_ge
        apply Ideal.span_le.mpr
        intro z hz
        obtain rfl : z = x := Set.mem_singleton_iff.mp hz
        obtain ⟨u, rfl⟩ := hau
        simpa [mul_assoc] using K.mul_mem_left (↑u⁻¹ : R) hy
      exact h J hJ hxJ
