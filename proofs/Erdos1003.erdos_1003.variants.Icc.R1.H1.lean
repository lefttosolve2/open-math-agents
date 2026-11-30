import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1

/-!
Proves that adjacent prime-factor radical cross-multiplication equations
`a * ∏_{p∣a}(p - 1) * ∏_{q∣b} q = b * ∏_{q∣b}(q - 1) * ∏_{p∣a} p` imply `φ(a) = φ(b)` via
`Nat.totient_mul_prod_primeFactors`, telescopes across `i < k` to obtain `φ(n) = φ(n + i)` for all
`i ∈ Set.Icc 1 k`, and deduces infinitude from unbounded witnesses `n ≥ N`.
-/

namespace OMA.R_Erdos1003_erdos_1003_variants_Icc_R1

private lemma totient_mul_rad (m : ℕ) :
    Nat.totient m * ∏ p ∈ m.primeFactors, p = m * ∏ p ∈ m.primeFactors, (p - 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hq : (Nat.totient m : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors m
    have hrad_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, (p : ℚ) := by
      refine Finset.prod_pos fun p hp => ?_
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hmul : (Nat.totient m : ℚ) * ∏ p ∈ m.primeFactors, (p : ℚ) =
        (m : ℚ) * ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℚ) := by
      rw [hq, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      field_simp
    have hcast : ((Nat.totient m * ∏ p ∈ m.primeFactors, p : ℕ) : ℚ) =
        ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℚ) := by
      push_cast
      exact hmul
    exact_mod_cast hcast

private lemma rad_pos (m : ℕ) : 0 < ∏ p ∈ m.primeFactors, p :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end OMA.R_Erdos1003_erdos_1003_variants_Icc_R1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H1 := by
  intro h2 k hk
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hnM, _hn1, hadj⟩ := h2 k hk (M + 1)
  have hstep : ∀ i : ℕ, i < k → Nat.totient (n + i) = Nat.totient (n + i + 1) := by
    intro i hi
    have heq := hadj i hi
    have h1 := OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.totient_mul_rad (n + i)
    have h2' := OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.totient_mul_rad (n + i + 1)
    have hprod : Nat.totient (n + i) *
        ((∏ p ∈ (n + i).primeFactors, p) * (∏ q ∈ (n + i + 1).primeFactors, q)) =
        Nat.totient (n + i + 1) *
        ((∏ p ∈ (n + i).primeFactors, p) * (∏ q ∈ (n + i + 1).primeFactors, q)) := by
      calc Nat.totient (n + i) *
            ((∏ p ∈ (n + i).primeFactors, p) * (∏ q ∈ (n + i + 1).primeFactors, q))
          = (Nat.totient (n + i) * ∏ p ∈ (n + i).primeFactors, p) *
              (∏ q ∈ (n + i + 1).primeFactors, q) := by ring
        _ = (n + i) * (∏ p ∈ (n + i).primeFactors, (p - 1)) *
              (∏ q ∈ (n + i + 1).primeFactors, q) := by rw [h1]
        _ = (n + i + 1) * (∏ q ∈ (n + i + 1).primeFactors, (q - 1)) *
              (∏ p ∈ (n + i).primeFactors, p) := heq
        _ = (Nat.totient (n + i + 1) * ∏ q ∈ (n + i + 1).primeFactors, q) *
              (∏ p ∈ (n + i).primeFactors, p) := by rw [h2']
        _ = Nat.totient (n + i + 1) *
            ((∏ p ∈ (n + i).primeFactors, p) * (∏ q ∈ (n + i + 1).primeFactors, q)) := by ring
    have hrad : 0 < (∏ p ∈ (n + i).primeFactors, p) * (∏ q ∈ (n + i + 1).primeFactors, q) :=
      Nat.mul_pos (OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.rad_pos _)
        (OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.rad_pos _)
    exact Nat.eq_of_mul_eq_mul_right hrad hprod
  have hall : ∀ i ≤ k, Nat.totient n = Nat.totient (n + i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), show n + (j + 1) = n + j + 1 by omega]
      exact hstep j (by omega)
  have hmem : n ∈ {n : ℕ | ∀ i ∈ Set.Icc 1 k, Nat.totient n = Nat.totient (n + i)} :=
    fun i hi => hall i hi.2
  have hnle : n ≤ M := hM hmem
  omega
