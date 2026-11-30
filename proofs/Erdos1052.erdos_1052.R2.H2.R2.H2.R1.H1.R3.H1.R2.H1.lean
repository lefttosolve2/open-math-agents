import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2
-- Credit: @tsik2011-dev

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H1 := by
  intro c a hc ha S
  dsimp only
  intro hS4 hS hbal p r hp hr hpr
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hc
    omega
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 h2b
  have heven : ∀ s ∈ S, 2 ∣ 1 + s := by
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  -- the core primes each contribute a factor 2 to u
  have hpf : c.primeFactors ⊆ (2 ^ a * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (2 ^ a)) hb0
  have hU : 2 ^ c.primeFactors.card ∣
      ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hpf)
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => ?_)
    have hqc : q ∣ c := Nat.dvd_of_mem_primeFactors hq
    have hqodd : Odd q := Odd.of_dvd_nat hc hqc
    have hpw : Odd (q ^ (2 ^ a * c).factorization q) := hqodd.pow
    obtain ⟨k, hk⟩ := hpw
    exact ⟨k + 1, by omega⟩
  -- the shifted primes of S each contribute a factor 2, and p, r contribute their full 2-parts
  have hrp : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hpr.symm, hr⟩
  have hsplit : ∏ s ∈ S, (1 + s) = (1 + p) * ((1 + r) * ∏ s ∈ (S.erase p).erase r, (1 + s)) := by
    rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hrp]
  have hcard : ((S.erase p).erase r).card = S.card - 2 := by
    rw [Finset.card_erase_of_mem hrp, Finset.card_erase_of_mem hp]
    omega
  have hRest : 2 ^ (S.card - 2) ∣ ∏ s ∈ (S.erase p).erase r, (1 + s) := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => ?_)
    exact heven s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have hP : 2 ^ (1 + p).factorization 2 ∣ 1 + p := Nat.ordProj_dvd (1 + p) 2
  have hR : 2 ^ (1 + r).factorization 2 ∣ 1 + r := Nat.ordProj_dvd (1 + r) 2
  have hA : 2 ^ (c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
      (S.card - 2)) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have e1 : 2 ^ (c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
        (S.card - 2)) = 2 ^ c.primeFactors.card * (2 ^ (1 + p).factorization 2 *
          (2 ^ (1 + r).factorization 2 * 2 ^ (S.card - 2))) := by
      rw [pow_add, pow_add, pow_add]
      ring
    have e2 : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = 2 * (2 ^ a * c) * ∏ s ∈ S, s := by ring
    rw [e1, e2, ← hbal, hsplit]
    exact Nat.mul_dvd_mul hU (Nat.mul_dvd_mul hP (Nat.mul_dvd_mul hR hRest))
  -- the right side has exactly a + 1 factors of 2
  have hnot2 : ¬ 2 ∣ c * ∏ s ∈ S, s := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h2 | h2
    · obtain ⟨k, hk⟩ := hc
      omega
    · obtain ⟨s, hs, h2s⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
      obtain ⟨k, hk⟩ := hodd s hs
      omega
  have hcop : Nat.Coprime (2 ^ (c.primeFactors.card + (1 + p).factorization 2 +
      (1 + r).factorization 2 + (S.card - 2))) (c * ∏ s ∈ S, s) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).pow_left _
  have hle : c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
      (S.card - 2) ≤ a + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hA)
  refine ⟨hle, ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
