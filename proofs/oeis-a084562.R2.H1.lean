import OMAReductions.R_oeis_a084562_R2

-- Step oeis-a084562.R2.H1: hypothesis H1 of reduction oeis-a084562.R2
-- Credit: @Aafimalek
-- H1 := ∀ n : ℕ, Even n → n ≤ 2000 → numPartitions n ≤ 2 → n ≤ 68
-- Certificate proof: for every even 70 ≤ n ≤ 2000, three odd primes p from a fixed list
-- (3 ≤ p ≤ 139) satisfy 2 * p ≤ n with n - p prime (trial division up to 44, valid below 2025),
-- checked by the kernel; these p lie in the filter defining numPartitions n, so it is at least 3.

namespace OMA.A084562R2H1Cert

open OMA.S_oeis_a084562

/-- `noDiv k m`: no `d` with `2 ≤ d ≤ k + 1` and `d < m` divides `m`. -/
def noDiv : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m => (decide (m ≤ k + 2) || m % (k + 2) != 0) && noDiv k m

theorem noDiv_spec : ∀ (k m : ℕ), noDiv k m = true →
    ∀ d, 2 ≤ d → d ≤ k + 1 → d < m → m % d ≠ 0
  | 0, m, _, d, h2, h1, _ => by omega
  | k + 1, m, h, d, h2, h1, hdm => by
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases Nat.lt_or_ge d (k + 2) with hd | hd
    · exact noDiv_spec k m h.2 d h2 (by omega) hdm
    · have hdk : d = k + 2 := by omega
      subst hdk
      rcases h.1 with h' | h'
      · omega
      · exact h'

/-- Trial division by `2 .. 44`: a primality test for numbers below `2025 = 45 ^ 2`. -/
def isPrimeB (m : ℕ) : Bool := decide (2 ≤ m) && noDiv 43 m

theorem prime_of_isPrimeB {m : ℕ} (h : isPrimeB m = true) (hm : m < 2025) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hq := Nat.minFac_prime hm1
  have hq2 := hq.two_le
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  rw [sq] at hsq
  have hq44 : m.minFac ≤ 44 := by
    by_contra hc
    have : 45 * 45 ≤ m.minFac * m.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqm : m.minFac < m := by
    have : 2 * m.minFac ≤ m.minFac * m.minFac := Nat.mul_le_mul_right _ hq2
    omega
  exact noDiv_spec 43 m hnd m.minFac hq2 (by omega) hqm
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

/-- The odd primes from `3` to `139`, used as smaller parts. -/
def L : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139]

theorem L_spec : ∀ p ∈ L, isPrimeB p = true ∧ p % 2 = 1 ∧ p ≤ 139 := by
  decide +kernel

theorem L_nodup : L.Nodup := by
  decide +kernel

/-- `p` is the smaller part of a partition of `n`, given that `p` is an odd prime. -/
def ok (n p : ℕ) : Bool := decide (2 * p ≤ n) && isPrimeB (n - p)

/-- `cnt l n k`: at least `k` members `p` of `l` pass `ok n p` (scanning stops after `k`). -/
def cnt : List ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | p :: l, n, k + 1 => if ok n p then cnt l n k else cnt l n (k + 1)

theorem cnt_spec (n : ℕ) : ∀ (l : List ℕ) (k : ℕ), cnt l n k = true →
    k ≤ (l.filter (ok n)).length
  | _, 0, _ => Nat.zero_le _
  | [], k + 1, h => by simp [cnt] at h
  | p :: l, k + 1, h => by
    by_cases hp : ok n p = true
    · simp only [cnt, hp, if_true] at h
      rw [List.filter_cons_of_pos hp, List.length_cons]
      exact Nat.succ_le_succ (cnt_spec n l k h)
    · simp only [cnt, hp] at h
      rw [List.filter_cons_of_neg hp]
      exact cnt_spec n l (k + 1) h

set_option maxRecDepth 100000 in
theorem good_all : ∀ n, n ≤ 2000 → 70 ≤ n → n % 2 = 0 → cnt L n 3 = true := by
  decide +kernel

theorem three_le {n : ℕ} (hn : n ≤ 2000) (h70 : 70 ≤ n) (hev : n % 2 = 0) :
    3 ≤ numPartitions n := by
  have h3 := cnt_spec n L 3 (good_all n hn h70 hev)
  rw [← List.toFinset_card_of_nodup (L_nodup.filter (ok n))] at h3
  refine le_trans h3 (Finset.card_le_card ?_)
  intro p hp
  rw [List.mem_toFinset, List.mem_filter] at hp
  obtain ⟨hpL, hok⟩ := hp
  obtain ⟨hpp, hpodd, hp139⟩ := L_spec p hpL
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h2p, hq⟩ := hok
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, prime_of_isPrimeB hpp (by omega), Nat.odd_iff.mpr hpodd,
    prime_of_isPrimeB hq (by omega), Nat.odd_iff.mpr (by omega), by omega⟩

end OMA.A084562R2H1Cert

theorem OMA.solution : OMA.R_oeis_a084562_R2.H1 := by
  intro n hev hn hle
  by_contra hgt
  have h2 : n % 2 = 0 := Nat.even_iff.mp hev
  have h3 := OMA.A084562R2H1Cert.three_le hn (by omega) h2
  omega
