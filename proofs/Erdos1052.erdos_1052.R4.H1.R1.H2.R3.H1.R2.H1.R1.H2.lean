import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H2.R3.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R4.H1.R1.H2.R3.H1.R2.H1.R1
-- Credit: @NathanNT
-- H2 := ∀ d m C : ℕ, 0 < d → 0 < m →     d.gcd ((2 * m).choose m) ≤ (m + 1) ^ C →     (d.primeFactors.filter (fun p => m ≤ p ∧ p ≤ 2 * m)).card ≤ C + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro d m C hd hm h
  let S := d.primeFactors.filter fun p => m ≤ p ∧ p ≤ 2 * m
  let T := S.erase m
  let g := d.gcd ((2 * m).choose m)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  -- The lower endpoint is the only one not covered by the binomial argument.
  have hT (p : ℕ) (hp : p ∈ T) : m < p ∧ p ∈ g.primeFactors := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
    obtain ⟨hf, hlo, hhi⟩ := Finset.mem_filter.mp hs
    obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hf
    have hmp : m < p := by omega
    have hpc : p ∣ (2 * m).choose m := hprime.dvd_choose hmp (by omega) hhi
    exact ⟨hmp, Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_gcd hpd hpc, hg.ne'⟩⟩
  have hdiv : (∏ p ∈ T, p) ∣ g :=
    (Finset.prod_dvd_prod_of_subset T g.primeFactors id
      (fun p hp => (hT p hp).2)).trans (Nat.prod_primeFactors_dvd g)
  have hpow : (m + 1) ^ T.card ≤ (m + 1) ^ C := by
    calc
      _ = ∏ _p ∈ T, (m + 1) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p hp => (hT p hp).1)
      _ ≤ g := Nat.le_of_dvd hg hdiv
      _ ≤ _ := h
  have hc := (Nat.pow_le_pow_iff_right (by omega : 1 < m + 1)).mp hpow
  change S.card ≤ C + 1
  have he : T.card = if m ∈ S then S.card - 1 else S.card := Finset.card_erase_eq_ite
  split at he <;> omega
