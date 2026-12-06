import OMAReductions.R_mo_194216_R1_H2_R1

-- Step mo-194216.R1.H2.R1.H1: hypothesis H1 of reduction mo-194216.R1.H2.R1
-- Credit: @EN1AK

namespace OMA.R_mo_194216_R1_H2_R1

def certQs : Finset ℕ :=
  {5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149,
    167, 173, 179, 197}

def certDs : Finset ℕ :=
  {7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151,
    163, 167, 179, 191, 211}

def certRs : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
    331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
    421, 431, 433, 439, 443}

def certTs : Finset (ℕ × ℕ × ℕ) :=
  {(7, 1, 1), (7, 1, 4), (7, 2, 11), (7, 3, 1), (7, 3, 4), (7, 3, 8),
    (7, 3, 11), (7, 5, 8), (7, 5, 23), (7, 6, 1), (7, 6, 11), (7, 7, 1),
    (7, 9, 4), (7, 9, 8), (7, 11, 8), (7, 12, 1), (7, 13, 1), (7, 13, 4),
    (7, 15, 4), (7, 19, 4), (11, 1, 1), (11, 1, 3), (11, 1, 5), (11, 2, 1),
    (11, 2, 3), (11, 2, 5), (11, 2, 15), (11, 2, 17), (11, 3, 5), (11, 5, 1),
    (11, 5, 3), (11, 7, 1), (11, 7, 3), (11, 8, 3), (11, 9, 1), (11, 14, 1),
    (11, 17, 15), (15, 1, 1), (15, 1, 4), (15, 2, 1), (15, 5, 2), (15, 5, 4),
    (15, 9, 1), (15, 9, 2), (15, 11, 4), (15, 13, 44), (19, 1, 1), (19, 2, 5),
    (19, 2, 11), (19, 3, 1), (19, 9, 5), (19, 12, 35), (23, 1, 3), (23, 1, 4),
    (23, 1, 8), (23, 1, 12), (23, 2, 3), (23, 3, 4), (23, 3, 16), (23, 4, 3),
    (23, 5, 12), (23, 7, 4), (31, 1, 10), (31, 1, 28), (31, 4, 7), (31, 13, 4),
    (35, 2, 3), (35, 7, 1), (23, 49, 8), (11, 66, 1), (19, 32, 5),
    (23, 43, 72), (31, 33, 76), (11, 44, 15)}

abbrev CertificateAt (k : ℕ) : Prop :=
  (∃ r ∈ certRs, 1 < r ∧ r < 48 * k + 25 ∧ r ∣ 48 * k + 25) ∨
  (∃ q ∈ certQs, q ∣ (48 * k + 25 + 3) / 4 ∧ q % 3 = 2) ∨
  (∃ d ∈ certDs, d ∣ 48 * k + 25 + 1 ∧ d % 4 = 3) ∨
  ∃ t ∈ certTs, t.2.2 * (2 * t.1 * t.2.1 - t.2.2) ∣ 48 * k + 25 + t.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_0 : ∀ k ∈ Finset.Ico 0 500, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_500 : ∀ k ∈ Finset.Ico 500 1000, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_1000 : ∀ k ∈ Finset.Ico 1000 1500, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_1500 : ∀ k ∈ Finset.Ico 1500 2000, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_2000 : ∀ k ∈ Finset.Ico 2000 2500, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_2500 : ∀ k ∈ Finset.Ico 2500 3000, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_3000 : ∀ k ∈ Finset.Ico 3000 3500, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_3500 : ∀ k ∈ Finset.Ico 3500 4000, CertificateAt k := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certified_4000 : ∀ k ∈ Finset.Ico 4000 4167, CertificateAt k := by decide +kernel

theorem certified (k : ℕ) (hk : k ∈ Finset.range 4167) : CertificateAt k := by
  rw [Finset.mem_range] at hk
  by_cases h500 : k < 500
  · exact certified_0 k (by simp [h500])
  by_cases h1000 : k < 1000
  · exact certified_500 k (by simp; omega)
  by_cases h1500 : k < 1500
  · exact certified_1000 k (by simp; omega)
  by_cases h2000 : k < 2000
  · exact certified_1500 k (by simp; omega)
  by_cases h2500 : k < 2500
  · exact certified_2000 k (by simp; omega)
  by_cases h3000 : k < 3000
  · exact certified_2500 k (by simp; omega)
  by_cases h3500 : k < 3500
  · exact certified_3000 k (by simp; omega)
  by_cases h4000 : k < 4000
  · exact certified_3500 k (by simp; omega)
  · exact certified_4000 k (by simp; omega)

end OMA.R_mo_194216_R1_H2_R1

theorem OMA.solution : OMA.R_mo_194216_R1_H2_R1.H1 := by
  intro p hp hp4 hp48 hp200000 hq hd _
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hres : p % 48 = 1 ∨ p % 48 = 5 ∨ p % 48 = 9 ∨ p % 48 = 13 ∨
      p % 48 = 17 ∨ p % 48 = 21 ∨ p % 48 = 25 ∨ p % 48 = 29 ∨
      p % 48 = 33 ∨ p % 48 = 37 ∨ p % 48 = 41 ∨ p % 48 = 45 := by
    omega
  have hres25 : p % 48 = 25 := by
    rcases hres with h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hp48 h).elim
    · have hdiv : 2 ∣ (p + 3) / 4 := Nat.dvd_of_mod_eq_zero (by omega)
      exact (hq 2 hdiv (by decide)).elim
    · exact (hp3 (Nat.dvd_of_mod_eq_zero (by omega))).elim
    · have hdiv : (p + 1) / 2 ∣ p + 1 := ⟨2, by omega⟩
      exact (hd _ hdiv (by omega)).elim
    · exact (hq ((p + 3) / 4) dvd_rfl (by omega)).elim
    · exact (hp3 (Nat.dvd_of_mod_eq_zero (by omega))).elim
    · exact h
    · exact (hq ((p + 3) / 4) dvd_rfl (by omega)).elim
    · exact (hp3 (Nat.dvd_of_mod_eq_zero (by omega))).elim
    · have hdiv : (p + 1) / 2 ∣ p + 1 := ⟨2, by omega⟩
      exact (hd _ hdiv (by omega)).elim
    · exact (hq ((p + 3) / 4) dvd_rfl (by omega)).elim
    · exact (hp3 (Nat.dvd_of_mod_eq_zero (by omega))).elim
  let k := p / 48
  have hpk : p = 48 * k + 25 := by dsimp [k]; omega
  have hk : k ∈ Finset.range 4167 := Finset.mem_range.mpr (by dsimp [k]; omega)
  have hcert := OMA.R_mo_194216_R1_H2_R1.certified k hk
  simp only [OMA.R_mo_194216_R1_H2_R1.CertificateAt, ← hpk] at hcert
  rcases hcert with ⟨r, _, hr1, hrp, hdiv⟩ | ⟨q, _, hdiv, hqmod⟩ |
    ⟨d, _, hdiv, hdmod⟩ | ⟨t, _, hdiv⟩
  · have hr := hp.eq_one_or_self_of_dvd r hdiv
    omega
  · exact (hq q hdiv hqmod).elim
  · exact (hd d hdiv hdmod).elim
  · rename_i ht
    have hvalid : ∀ t ∈ OMA.R_mo_194216_R1_H2_R1.certTs,
        t.1 % 4 = 3 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 < 2 * t.1 * t.2.1 := by
      decide +kernel
    have hv := hvalid t ht
    exact ⟨t.1, t.2.1, t.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hdiv⟩
