import OMAStatements.S_mo_105477

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a hz hcov
  set T := (Finset.range z).filter Nat.Prime with hT
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hmem : ∀ p, p.Prime → p < z → p ∈ T := fun p hp hpz =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpz, hp⟩
  set P := ∏ p ∈ T, p with hP
  have hP0 : 0 < P := Finset.prod_pos fun p hp => (hTp p hp).pos
  have hcop : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hTp p hp) (hTp q hq)).mpr hpq
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id T
    (fun p hp => (hTp p hp).ne_zero) hcop
  set n := z + 1 + (k + P * (z + 1) - (z + 1)) % P with hn
  have hnk : n ≡ k [MOD P] := by
    have h1 : (k + P * (z + 1) - (z + 1)) % P ≡ (k + P * (z + 1) - (z + 1)) [MOD P] :=
      Nat.mod_modEq _ _
    have hle : z + 1 ≤ P * (z + 1) := Nat.le_mul_of_pos_left _ hP0
    have h2 : z + 1 + (k + P * (z + 1) - (z + 1)) = k + P * (z + 1) := by omega
    calc n = z + 1 + (k + P * (z + 1) - (z + 1)) % P := rfl
      _ ≡ z + 1 + (k + P * (z + 1) - (z + 1)) [MOD P] := Nat.ModEq.add_left _ h1
      _ = k + P * (z + 1) := h2
      _ ≡ k [MOD P] := by simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  have hdivn : ∀ p, p.Prime → p < z → p ∣ n + a p := by
    intro p hp hpz
    have hpT := hmem p hp hpz
    have h1 : n ≡ k [MOD p] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hpT) hnk
    have h2 : k ≡ p - a p % p [MOD p] := hk p hpT
    have h3 : p ∣ (p - a p % p) + a p := by
      have hlt : a p % p < p := Nat.mod_lt _ hp.pos
      have hd := Nat.mod_add_div (a p) p
      exact ⟨1 + a p / p, by rw [mul_add, mul_one]; omega⟩
    have h4 : n + a p ≡ (p - a p % p) + a p [MOD p] := Nat.ModEq.add_right _ (h1.trans h2)
    exact (Nat.modEq_zero_iff_dvd.mp (h4.trans (Nat.modEq_zero_iff_dvd.mpr h3)))
  refine ⟨n, by omega, ?_, hdivn, ?_⟩
  · have := Nat.mod_lt (k + P * (z + 1) - (z + 1)) hP0
    omega
  · intro j hj1 hjy hprime
    obtain ⟨p, hp, hpz, hmod⟩ := hcov j hj1 hjy
    have h1 : n + j ≡ n + a p [MOD p] := Nat.ModEq.add_left _ hmod
    have h2 : p ∣ n + j := (Nat.modEq_zero_iff_dvd.mp
      (h1.trans (Nat.modEq_zero_iff_dvd.mpr (hdivn p hp hpz))))
    rcases hprime.eq_one_or_self_of_dvd p h2 with h | h
    · exact hp.one_lt.ne' h
    · omega
