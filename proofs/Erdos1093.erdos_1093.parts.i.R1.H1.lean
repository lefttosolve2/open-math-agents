import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1

-- Credit: @Oceanswave
/-! Singleton-filter `deficiency n k = 1` unpacking and pair-set infinitude bridge
(`Erdos1093.erdos_1093.parts.i.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R1.H1 := by
  intro h2 hfin
  have hfin_sum : ((fun x : ℕ × ℕ => x.1 + x.2) '' {x : ℕ × ℕ |
      let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}).Finite := hfin.image _
  obtain ⟨B, hB⟩ := hfin_sum.bddAbove
  obtain ⟨k, n, i₀, hknB, hk1, h2kn, hi₀, hsmooth, hother, hchoose⟩ := h2 (B + 1)
  have hdef1 : Erdos1093.deficiency n k = 1 := by
    unfold Erdos1093.deficiency
    have hfilt : (Finset.range k).filter (fun i => n - i ∈ Nat.smoothNumbers (k + 1)) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.mem_smoothNumbers]
      constructor
      · rintro ⟨hik, ⟨hne0, hp_lt⟩⟩
        by_contra hne
        obtain ⟨p, hp, hkp, hpdvd⟩ := hother i hik hne
        have hlt : p < k + 1 := hp_lt p ((Nat.mem_primeFactorsList hne0).mpr ⟨hp, hpdvd⟩)
        omega
      · rintro rfl
        refine ⟨hi₀, by omega, fun p hp => ?_⟩
        obtain ⟨hp_prime, hp_dvd⟩ := (Nat.mem_primeFactorsList (by omega)).mp hp
        have hle := hsmooth p hp_prime hp_dvd
        omega
    rw [hfilt, Finset.card_singleton]
  have hmem : (k, n) ∈ {x : ℕ × ℕ |
      let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p} :=
    ⟨h2kn, hdef1, hchoose⟩
  have hle : k + n ≤ B := hB ⟨(k, n), hmem, rfl⟩
  omega
