import OMAReductions.R_Green46_green_46_variants_lower_R3

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R3.H1 := by
  intro x y ⟨a, ha⟩
  by_contra! hcon
  have hs : ∀ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (id p : ℕ) ≠ 0 :=
    fun p hp => (Finset.mem_filter.1 hp).2.ne_zero
  have pp : Set.Pairwise (((Finset.range (x + 1)).filter Nat.Prime : Finset ℕ) : Set ℕ)
      (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 hpq
  have hklt := Nat.chineseRemainderOfFinset_lt_prod (fun p => a p + 1) id hs pp
  have hk := (Nat.chineseRemainderOfFinset (fun p => a p + 1) id _ hs pp).2
  set k : ℕ := (Nat.chineseRemainderOfFinset (fun p => a p + 1) id _ hs pp : ℕ)
  set P : ℕ := ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p with hPdef
  have hPid : (∏ i ∈ (Finset.range (x + 1)).filter Nat.Prime, id i) = P := by simp [hPdef]
  rw [hPid] at hklt
  have hP : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
  obtain ⟨m, hm1, hmP, hmk⟩ : ∃ m : ℕ, 1 ≤ m ∧ m ≤ P ∧
      ∀ p ∈ (Finset.range (x + 1)).filter Nat.Prime, m ≡ a p + 1 [MOD p] := by
    by_cases h0 : k = 0
    · refine ⟨P, hP, le_rfl, fun p hp => ?_⟩
      have h1 : P ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 (Finset.dvd_prod_of_mem _ hp)
      have h2 : k ≡ a p + 1 [MOD p] := hk p hp
      rw [h0] at h2
      exact h1.trans h2
    · exact ⟨k, Nat.pos_of_ne_zero h0, hklt.le, fun p hp => hk p hp⟩
  obtain ⟨p, hpx, hp, hmod⟩ := ha m (Finset.mem_Icc.2 ⟨hm1, hmP.trans hcon⟩)
  have hpt : p ∈ (Finset.range (x + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpx), hp⟩
  have h1 : a p ≡ a p + 1 [MOD p] := hmod.symm.trans (hmk p hpt)
  have hdvd : p ∣ 1 := by simpa using (Nat.modEq_iff_dvd' (Nat.le_succ (a p))).1 h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 hdvd)
