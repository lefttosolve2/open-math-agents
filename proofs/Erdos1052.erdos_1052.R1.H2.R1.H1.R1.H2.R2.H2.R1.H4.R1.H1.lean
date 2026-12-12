import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1

namespace OMA.StepH1Sieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1 (tpd)

theorem kill_l {n l r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (h11 : 11 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17) (hrd : r ∣ 2 ^ (4 * l) + 1)
    (ha : padicValNat 2 n % (2 * (4 * l)) = 4 * l)
    (hk : (3 ∣ r + 1 ∧ r ≠ 11) ∨ ∃ c, c.Prime ∧ c ≠ 2 ∧ c ≠ 17 ∧ c * c ∣ r + 1) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have h17sq : 17 ^ 2 ∣ n := ((hs 17).mpr rfl).2.2
  have hzn : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans h17sq
  have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 17 → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hrz ((hs r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n → q ∈ P := by
    intro q hq hq2 hqz hd
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨hq2, hq, hd, hn.2.ne'⟩, hqz⟩
  obtain ⟨-, F2, F3, -, -, F6, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hrd' : r ∣ 2 ^ padicValNat 2 n + 1 := hrd.trans (tpd ha)
  have hr17' : r ∉ ({17} : Finset ℕ) := by simpa using hr17
  have hrP : r ∈ P := F2 r hr hr2 hr17' hrd'
  rcases hk with ⟨h3, hr11⟩ | ⟨c, hc, hc2, hc17, hcc⟩
  · have h11P : 11 ∈ P := hmem_P 11 (by norm_num) (by norm_num) (by norm_num) h11
    have := F3 3 Nat.prime_three (by norm_num) (by simp) 11 h11P r hrP (by norm_num) h3
    exact hr11 this.symm
  · exact F6 c hc hc2 (by simpa using hc17) r hrP hcc

end OMA.StepH1Sieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1.H1 := by
  intro n hn hs ha h11 l hl hld
  obtain ⟨j, hj⟩ := hld
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.StepH1Sieve.kill_l (l := 3) (r := 241) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inr ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 11) (r := 353) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 17) (r := 354689) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 19) (r := 1217) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 29) (r := 59393) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 31) (r := 290657) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 41) (r := 13121) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 59) (r := 1889) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 61) (r := 977) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 67) (r := 75041) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 71) (r := 2273) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 79) (r := 994769) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 103) (r := 454849) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 109) (r := 598193) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact OMA.StepH1Sieve.kill_l (l := 113) (r := 9041) hn hs h11 (by norm_num) (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide)) (by omega)
      (Or.inl ⟨by norm_num, by norm_num⟩)

