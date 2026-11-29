import OMAStatements.S_oeis_a058213
import Mathlib.Tactic

namespace OMA.D_oeis_a058213

open OMA.S_oeis_a058213

/- The five known Fermat primes. -/
private lemma mem_fp3 : (3 : ℕ) ∈ FermatPrimes :=
  ⟨by norm_num, ⟨0, by norm_num⟩⟩
private lemma mem_fp5 : (5 : ℕ) ∈ FermatPrimes :=
  ⟨by norm_num, ⟨1, by norm_num⟩⟩
private lemma mem_fp17 : (17 : ℕ) ∈ FermatPrimes :=
  ⟨by norm_num, ⟨2, by norm_num⟩⟩
private lemma mem_fp257 : (257 : ℕ) ∈ FermatPrimes :=
  ⟨by norm_num, ⟨3, by norm_num⟩⟩
private lemma mem_fp65537 : (65537 : ℕ) ∈ FermatPrimes :=
  ⟨by norm_num, ⟨4, by norm_num⟩⟩

/-- For odd `b`, `x + 1` divides `x ^ b + 1`. -/
private lemma add_one_dvd_pow_add_one {b : ℕ} (hb : Odd b) (x : ℕ) :
    x + 1 ∣ x ^ b + 1 := by
  have hx : (x : ℤ) ≡ -1 [ZMOD (x : ℤ) + 1] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have h2 := hx.pow b
  rw [hb.neg_one_pow] at h2
  have h3 : ((x : ℤ) + 1) ∣ (x : ℤ) ^ b + 1 := by
    have hd := Int.modEq_iff_dvd.mp h2
    rw [show (-1 : ℤ) - (x : ℤ) ^ b = -((x : ℤ) ^ b + 1) by ring] at hd
    exact dvd_neg.mp hd
  have h4 : ((x : ℤ) + 1) ∣ ((x ^ b + 1 : ℕ) : ℤ) := by
    have : ((x ^ b + 1 : ℕ) : ℤ) = (x : ℤ) ^ b + 1 := by push_cast; ring
    rwa [this]
  exact Int.natCast_dvd_natCast.mp h4

/-- If `2 ^ j + 1` is prime with `0 < j`, then `j` is a power of two. -/
private lemma eq_two_pow_of_prime {j : ℕ} (hj : 0 < j) (hp : (2 ^ j + 1).Prime) :
    ∃ k, j = 2 ^ k := by
  classical
  -- Write j = 2 ^ s * b with b odd, s = j.factorization 2.
  set s := j.factorization 2 with hs
  set b := j / 2 ^ s with hb
  have hjb : 2 ^ s * b = j := Nat.ordProj_mul_ordCompl_eq_self j 2
  have hbpos : 0 < b := Nat.ordCompl_pos 2 (Nat.pos_iff_ne_zero.mp hj)
  have hbfac : b.factorization 2 = 0 := by
    have := Nat.factorization_ordCompl j 2
    rw [show j / 2 ^ j.factorization 2 = b from rfl] at this
    rw [this, Finsupp.erase_same]
  have h2d : ¬ (2 : ℕ) ∣ b := by
    intro h2d
    have hpos : 0 < b.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hbpos.ne' h2d
    omega
  have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
  -- The candidate divisor 2 ^ (2 ^ s) + 1 divides 2 ^ j + 1.
  have hdvd : 2 ^ (2 ^ s) + 1 ∣ 2 ^ j + 1 := by
    rw [← hjb, pow_mul]
    exact add_one_dvd_pow_add_one hbodd _
  -- It is > 1, hence equals the prime itself.
  have hgt : 2 ≤ 2 ^ (2 ^ s) := by
    have h := pow_le_pow_right' (a := 2) (n := 1) (m := 2 ^ s) (by norm_num)
      Nat.one_le_two_pow
    exact h
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · -- 2 ^ (2 ^ s) + 1 = 2 ^ j + 1, so 2 ^ s = j.
    have heq : 2 ^ (2 ^ s) = 2 ^ j := by omega
    have hsinj : 2 ^ s = j := Nat.pow_right_injective (le_refl 2) heq
    exact ⟨s, hsinj.symm⟩

/-- An odd prime divisor `q` of `x` with `φ x` a power of two is a Fermat prime. -/
private lemma fermat_prime {q x n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (_hx : 0 < x)
    (hd : q ∣ x) (hφ : x.totient = 2 ^ n) : q ∈ FermatPrimes := by
  refine ⟨hq, ?_⟩
  have h1 : q - 1 ∣ 2 ^ n := by
    have h := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hq, hφ] at h
    exact h
  obtain ⟨j, -, hqj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hqge : 3 ≤ q := by
    have h2 := hq.two_le
    omega
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exfalso
      rw [h] at hqj
      simp at hqj
      omega
    · exact h
  have hqeq : q = 2 ^ j + 1 := by omega
  have hp : (2 ^ j + 1).Prime := hqeq ▸ hq
  obtain ⟨k, hk⟩ := eq_two_pow_of_prime hj0 hp
  refine ⟨k, ?_⟩
  rw [hk] at hqeq
  exact hqeq

/-- An odd prime `q` divides `x` exactly to the first power when `φ x` is a power of two. -/
private lemma factorization_eq_one {q x n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 0 < x)
    (hd : q ∣ x) (hφ : x.totient = 2 ^ n) : x.factorization q = 1 := by
  classical
  set e := x.factorization q with he
  have he0 : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hx.ne' hd
  have hdvd : q ^ e ∣ x := Nat.ordProj_dvd x q
  have hφd : (q ^ e).totient ∣ 2 ^ n := by
    have h := Nat.totient_dvd_of_dvd hdvd
    rwa [hφ] at h
  rw [Nat.totient_prime_pow hq he0] at hφd
  have h3 : q ^ (e - 1) ∣ 2 ^ n := (dvd_mul_right (q ^ (e - 1)) (q - 1)).trans hφd
  obtain ⟨m, -, hqm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h3
  by_contra hne
  have hge : 1 < e := by omega
  have hqd : q ∣ 2 ^ m := hqm ▸ dvd_pow_self q (by omega : e - 1 ≠ 0)
  have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
  exact hq2 hqeq

theorem main' : FermatPrimes.ncard = 5 →
    {m | ∃ x, 0 < x ∧ (∃ n, Nat.totient x = 2 ^ n) ∧ oddPart x = m} =
      {d | d ∣ 2 ^ 32 - 1} := by
  intro hcard
  -- FermatPrimes is finite (ncard 5 > 0).
  rw [Set.ncard_def] at hcard
  have hfin : FermatPrimes.Finite := by
    by_contra hnf
    rw [Set.Infinite.encard_eq hnf] at hcard
    simp at hcard
  -- FermatPrimes equals the five known primes.
  have hFenc : FermatPrimes.encard = 5 := by
    rw [hfin.encard_eq_coe, hcard]
    norm_num
  have hsetenc : (↑({3, 5, 17, 257, 65537} : Finset ℕ) : Set ℕ).encard = 5 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    norm_num
  have hsub : (↑({3, 5, 17, 257, 65537} : Finset ℕ) : Set ℕ) ⊆ FermatPrimes := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact mem_fp3
    · exact mem_fp5
    · exact mem_fp17
    · exact mem_fp257
    · exact mem_fp65537
  have hF : FermatPrimes = ↑({3, 5, 17, 257, 65537} : Finset ℕ) := by
    have e := hfin.eq_of_subset_of_encard_le' hsub (le_of_eq (hFenc.trans hsetenc.symm))
    exact e.symm
  have hN : (2 : ℕ) ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537 := by norm_num
  have hNpos : (0 : ℕ) < 2 ^ 32 - 1 := by norm_num
  ext m
  constructor
  · -- If oddPart x = m with φ x a power of two, then m divides 2 ^ 32 - 1.
    rintro ⟨x, hx0, ⟨n, hφn⟩, rfl⟩
    have hmpos : 0 < oddPart x := Nat.ordCompl_pos 2 hx0.ne'
    show oddPart x ∣ 2 ^ 32 - 1
    rw [← Nat.factorization_le_iff_dvd hmpos.ne' hNpos.ne']
    rw [Finsupp.le_iff]
    intro q hqsup
    have hof : (oddPart x).factorization = x.factorization.erase 2 :=
      Nat.factorization_ordCompl x 2
    by_cases hq2 : q = 2
    · subst hq2
      rw [hof, Finsupp.erase_same]
      exact zero_le
    · rw [hof] at hqsup ⊢
      rw [Finsupp.erase_ne hq2]
      have hqf0 : x.factorization q ≠ 0 := by
        have h := Finsupp.mem_support_iff.mp hqsup
        rwa [Finsupp.erase_ne hq2] at h
      have hqp : q.Prime := Classical.byContradiction
        (mt (Nat.factorization_eq_zero_of_not_prime x) hqf0)
      have hqd : q ∣ x := Nat.dvd_of_factorization_pos hqf0
      have hfe : x.factorization q = 1 := factorization_eq_one hqp hq2 hx0 hqd hφn
      rw [hfe]
      have hqmem : q ∈ FermatPrimes := fermat_prime hqp hq2 hx0 hqd hφn
      rw [hF] at hqmem
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqmem
      have hqN : q ∣ 2 ^ 32 - 1 := by
        rcases hqmem with rfl | rfl | rfl | rfl | rfl <;> norm_num [hN]
      exact Nat.Prime.factorization_pos_of_dvd hqp hNpos.ne' hqN
  · -- Every divisor of 2 ^ 32 - 1 arises.
    intro hd
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hd hNpos
    have h2nm : ¬ (2 : ℕ) ∣ m := by
      intro h2
      have h2N : (2 : ℕ) ∣ 2 ^ 32 - 1 := h2.trans hd
      norm_num at h2N
    have hfac2 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2nm
    refine ⟨m, hm0, ?_, ?_⟩
    · -- φ m divides φ (2 ^ 32 - 1) = 2 ^ 31.
      have hφN : (2 ^ 32 - 1 : ℕ).totient = 2 ^ 31 := by
        rw [hN]
        rw [Nat.totient_mul (by decide : Nat.Coprime (3 * 5 * 17 * 257) 65537),
            Nat.totient_mul (by decide : Nat.Coprime (3 * 5 * 17) 257),
            Nat.totient_mul (by decide : Nat.Coprime (3 * 5) 17),
            Nat.totient_mul (by decide : Nat.Coprime 3 5)]
        rw [Nat.totient_prime (by norm_num : (3 : ℕ).Prime),
            Nat.totient_prime (by norm_num : (5 : ℕ).Prime),
            Nat.totient_prime (by norm_num : (17 : ℕ).Prime),
            Nat.totient_prime (by norm_num : (257 : ℕ).Prime),
            Nat.totient_prime (by norm_num : (65537 : ℕ).Prime)]
        norm_num
      have hφdvd : m.totient ∣ 2 ^ 31 := hφN ▸ Nat.totient_dvd_of_dvd hd
      obtain ⟨j, -, hjm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hφdvd
      exact ⟨j, hjm⟩
    · unfold oddPart
      rw [hfac2]
      simp

end OMA.D_oeis_a058213

open OMA.D_oeis_a058213 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058213.main :=
  OMA.D_oeis_a058213.main'
