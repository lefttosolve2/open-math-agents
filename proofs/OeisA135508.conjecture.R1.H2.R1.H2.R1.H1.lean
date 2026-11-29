import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1
open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff)
open OMA.R_OeisA135508_conjecture_R1_H2_R1 (witness_divides_later)

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro q hq hq5
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have : q % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.Prime.eq_one_or_self_of_dvd hq 3 h3) with h | h <;> omega
    omega
  -- pick a residue a with a ≡ 2 (mod 3) and a ≡ -2 (mod q)
  obtain ⟨a, ha3, haq, hcop⟩ : ∃ a : ℕ, a % 3 = 2 ∧ q ∣ a + 2 ∧ a.Coprime (3 * q) := by
    have hcq : ∀ a : ℕ, q ∣ a + 2 → a.Coprime q := by
      intro a ha
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      intro hd
      have : q ∣ 2 := (Nat.dvd_add_right hd).1 ha
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hc3 : ∀ a : ℕ, a % 3 = 2 → a.Coprime 3 := by
      intro a ha
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    rcases hq3 with h | h
    · refine ⟨q - 2, by omega, ⟨1, by omega⟩, ?_⟩
      exact Nat.Coprime.mul_right (hc3 _ (by omega)) (hcq _ ⟨1, by omega⟩)
    · refine ⟨2 * q - 2, by omega, ⟨2, by omega⟩, ?_⟩
      exact Nat.Coprime.mul_right (hc3 _ (by omega)) (hcq _ ⟨2, by omega⟩)
  obtain ⟨s, hs5, hsp, hsmod⟩ := Nat.forall_exists_prime_gt_and_modEq 5 (by omega : 3 * q ≠ 0) hcop
  refine ⟨s, hsp, hs5, ?_, ?_⟩
  · have := (Nat.ModEq.of_mul_right q hsmod)
    unfold Nat.ModEq at this
    omega
  · have h1 := Nat.ModEq.of_mul_left 3 hsmod
    have h2 : (s + 2) ≡ (a + 2) [MOD q] := Nat.ModEq.add_right 2 h1
    exact (Nat.modEq_zero_iff_dvd.1 (h2.trans (Nat.modEq_zero_iff_dvd.2 haq)))
