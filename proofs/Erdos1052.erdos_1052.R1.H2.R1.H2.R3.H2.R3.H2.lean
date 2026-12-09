import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H2
-- Credit: @dogaozden (Claude Opus 5.5); the unitary-divisor product formula is from @adammcarter / @mijuny (merged step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1)
-- a = 2^k m with m ≥ 3; 4 | a gives k ≥ 2; 2^(2^k)+1 | 2^a+1 whose prime factors are odd prime factors of n.

-- prod_eq_two_mul is cited from the root reduction Erdos1052.erdos_1052.R1, an imported ancestor of this step.
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

namespace OpusB_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H2

theorem odd_dvd_of_dvd_two_mul {r m : ℕ} (hr : Odd r) (h : r ∣ 2 * m) : r ∣ m := by
  have hcop : Nat.Coprime r 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hr.not_two_dvd_nat).symm
  exact hcop.dvd_of_dvd_mul_left h

theorem dvd_of_dvd_factor {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : Odd q) (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hid := prod_eq_two_mul hn
  have h1 : (1 + p ^ n.factorization p) ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
    Finset.dvd_prod_of_mem _ hp
  rw [hid] at h1
  exact odd_dvd_of_dvd_two_mul hq (hd.trans h1)

theorem odd_fermat {a : ℕ} (ha : 1 ≤ a) : Odd (2 ^ a + 1) :=
  (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one

theorem two_mem_pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩

theorem fermat_dvd_n {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2)
    (hd : q ∣ 2 ^ n.factorization 2 + 1) : q ∣ n :=
  dvd_of_dvd_factor h (two_mem_pf h ha) ((odd_fermat ha).of_dvd_nat hd) (by rw [add_comm]; exact hd)

theorem pf_fermat_sub {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (odd_fermat ha)) (even_iff_two_dvd.mpr hpd)
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, fermat_dvd_n h ha hpd, h.2.ne'⟩⟩

end OpusB_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H2

open OpusB_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H2
  intro n hn ha h4 h3 hF
  rw [← Nat.factorization_def n Nat.prime_two] at ha h4 h3 hF ⊢
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have hk : 2 ^ (n.factorization 2).factorization 2 ∣ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr le_rfl
  refine ⟨?_, ?_, ?_⟩
  · have e := Nat.mul_div_cancel' hk
    have h := Nat.mul_le_mul_left (2 ^ (n.factorization 2).factorization 2) h3
    rw [e] at h
    linarith
  · have h4' : 2 ^ 2 ∣ n.factorization 2 := by simpa using h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp h4'
  · exact (Nat.primeFactors_mono hF (by positivity)).trans (pf_fermat_sub hn (by omega))
