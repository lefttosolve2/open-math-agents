import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2
-- Credit: @Bondyboy2001
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

lemma factorization_two_eq_one_of_mod_four_eq_two {x : ℕ} (hx0 : x ≠ 0)
    (hx : x ≡ 2 [MOD 4]) : x.factorization 2 = 1 := by
  have hx2mod : x ≡ 0 [MOD 2] := by
    have h := hx.of_dvd (by decide : 2 ∣ 4)
    exact h.trans rfl
  have hdvd2 : 2 ∣ x := Nat.modEq_zero_iff_dvd.mp hx2mod
  have h1le : 1 ≤ x.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hx0).mp hdvd2
  have hnot4 : ¬ 4 ∣ x := by
    intro h4
    have h0 : x ≡ 0 [MOD 4] := h4.modEq_zero_nat
    have hzero : x % 4 = 0 := h0
    have htwo : x % 4 = 2 := hx
    omega
  have hn2le : ¬ 2 ≤ x.factorization 2 := by
    intro hle
    have hd : 2 ^ 2 ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr hle
    exact hnot4 (by simpa using hd)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H1 := by
  intro p e hp hp2 hcases
  have hn0 : 1 + p ^ e ≠ 0 := by positivity
  rcases hcases with heven | hp4
  · obtain ⟨k, hk⟩ := heven
    subst e
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have hpkodd : Odd (p ^ k) := hpodd.pow
    have hsq8dvd : 8 ∣ (p ^ k) ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hpkodd
    have hpkpos : 0 < p ^ k := pow_pos hp.pos k
    have hsqpos0 : 0 < (p ^ k) ^ 2 := pow_pos hpkpos 2
    have hsqpos : 1 ≤ (p ^ k) ^ 2 := Nat.succ_le_of_lt hsqpos0
    have h1mod : 1 ≡ (p ^ k) ^ 2 [MOD 8] := (Nat.modEq_iff_dvd' hsqpos).mpr hsq8dvd
    have hsq1 : (p ^ k) ^ 2 ≡ 1 [MOD 8] := h1mod.symm
    have hsum8sq : 1 + (p ^ k) ^ 2 ≡ 2 [MOD 8] := by
      simpa using (Nat.ModEq.refl 1).add hsq1
    have hpoweq : p ^ (k + k) = (p ^ k) ^ 2 := by rw [pow_add, pow_two]
    have hsum8 : 1 + p ^ (k + k) ≡ 2 [MOD 8] := by
      rw [hpoweq]
      exact hsum8sq
    have hsum4 : 1 + p ^ (k + k) ≡ 2 [MOD 4] := hsum8.of_dvd (by decide : 4 ∣ 8)
    exact factorization_two_eq_one_of_mod_four_eq_two hn0 hsum4
  · have hp1 : p ≡ 1 [MOD 4] := hp4
    have hpepow : p ^ e ≡ 1 ^ e [MOD 4] := hp1.pow e
    have hpe1 : p ^ e ≡ 1 [MOD 4] := by simpa using hpepow
    have hsum4 : 1 + p ^ e ≡ 2 [MOD 4] := by
      simpa using (Nat.ModEq.refl 1).add hpe1
    exact factorization_two_eq_one_of_mod_four_eq_two hn0 hsum4

