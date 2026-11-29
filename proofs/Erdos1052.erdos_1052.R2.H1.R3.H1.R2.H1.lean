import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H1 := by
  intro n hn
  dsimp only
  intro hS4
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2_pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_mem : p ∈ n.primeFactors := hS_sub hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.1
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
    have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
    obtain ⟨k, hk⟩ := hpow_odd
    exact ⟨k + 1, by omega⟩
  have hS_dvd_all : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have h4_dvd : 2 ^ 2 ∣ 2 * n :=
    dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ S.card)) (dvd_trans h2_pow_dvd hS_dvd_all)
  have h2_dvd_n : 2 ∣ n := by
    obtain ⟨k, hk⟩ := h4_dvd
    exact ⟨k, by omega⟩
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_n, hn0⟩
  have h2_fac : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2_dvd_n
  refine ⟨h2_fac, ?_⟩
  let f : ℕ → ℚ := fun p => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹
  have hprod_all : (∏ p ∈ n.primeFactors, f p) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        f p = ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
        exact pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _
      dsimp only [f]
      push_cast
      field_simp [hp_pos.ne']
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [← Nat.cast_prod, ← Nat.cast_prod, hsum, prod_primeFactors_pow_self hn0]
    have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    push_cast
    field_simp [hn_q]
  have hsplit2 : ∏ p ∈ n.primeFactors, f p = f 2 * ∏ p ∈ n.primeFactors.erase 2, f p :=
    (Finset.mul_prod_erase n.primeFactors f h2_mem).symm
  have hR_eq : R = (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) := by
    ext p
    simp [R, and_assoc, and_left_comm, and_comm]
  have hS_eq : S = (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) := by
    ext p
    simp [S, and_assoc, and_left_comm, and_comm]
  have hsplitRS :
      ∏ p ∈ n.primeFactors.erase 2, f p = (∏ q ∈ R, f q) * (∏ p ∈ S, f p) := by
    rw [hR_eq, hS_eq, Finset.prod_filter_mul_prod_filter_not]
  have hS_simp : ∏ p ∈ S, f p = ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp only [f]
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  calc
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
        (∏ p ∈ S, (1 + (p : ℚ)⁻¹))
      = f 2 * ((∏ q ∈ R, f q) * (∏ p ∈ S, f p)) := by
        rw [← hS_simp, mul_assoc]
        rfl
    _ = f 2 * ∏ p ∈ n.primeFactors.erase 2, f p := by rw [← hsplitRS]
    _ = ∏ p ∈ n.primeFactors, f p := by rw [← hsplit2]
    _ = 2 := hprod_all
