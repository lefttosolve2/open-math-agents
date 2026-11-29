import OMAStatements.S_oeis_a143512

-- Problem: A143512, the sum of 1/m over the numbers m = 3^a 5^b 17^c 257^d 65537^e equals
-- 4294967295/2147483648.
-- Upstream: statements/oeis-a143512.lean (declaration OMA.S_oeis_a143512.main)
--
-- Proof outline. The terms are exactly the positive integers all of whose prime factors lie in
-- s = {3, 5, 17, 257, 65537} (Mathlib's factoredNumbers s). For the completely multiplicative
-- function n -> 1/n the Euler product over s gives the sum Prod_{p in s} (1 - 1/p)^(-1).

namespace OMA.P143512

open OMA.S_oeis_a143512

def s : Finset ℕ := {3, 5, 17, 257, 65537}

lemma s_prime : ∀ p ∈ s, p.Prime := by
  intro p hp
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma mem_s {p : ℕ} : p ∈ s ↔ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537 := by
  simp [s]

lemma term_eq : {m : ℕ | IsTerm m} = Nat.factoredNumbers s := by
  ext m
  constructor
  · rintro ⟨a, b, c, d, e, rfl⟩
    rw [Nat.mem_factoredNumbers']
    intro p hp hdvd
    have h3 : Nat.Prime 3 := by norm_num
    have h5 : Nat.Prime 5 := by norm_num
    have h17 : Nat.Prime 17 := by norm_num
    have h257 : Nat.Prime 257 := by norm_num
    have h65537 : Nat.Prime 65537 := by norm_num
    rw [mem_s]
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h3).mp (hp.dvd_of_dvd_pow h))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h5).mp (hp.dvd_of_dvd_pow h)))
        · exact Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hp h17).mp (hp.dvd_of_dvd_pow h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hp h257).mp (hp.dvd_of_dvd_pow h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ((Nat.prime_dvd_prime_iff_eq hp h65537).mp (hp.dvd_of_dvd_pow h)))))
  · intro hm
    have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm
    have hsub : m.primeFactors ⊆ s := Nat.primeFactors_subset_of_mem_factoredNumbers hm
    have hprod : m = ∏ p ∈ s, p ^ m.factorization p := by
      have h1 := Nat.factorization_prod_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization] at h1
      rw [← Finset.prod_subset hsub]
      · exact h1.symm
      · intro p _ hp
        have : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        rw [this, pow_zero]
    refine ⟨m.factorization 3, m.factorization 5, m.factorization 17, m.factorization 257,
      m.factorization 65537, ?_⟩
    have hexp : ∏ p ∈ s, p ^ m.factorization p =
        3 ^ m.factorization 3 * 5 ^ m.factorization 5 * 17 ^ m.factorization 17 *
          257 ^ m.factorization 257 * 65537 ^ m.factorization 65537 := by
      unfold s
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    show m = _
    rw [← hexp]
    exact hprod

/-- `n ↦ 1/n` as a monoid homomorphism. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := ((n : ℝ))⁻¹
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_inv]

lemma invHom_lt {p : ℕ} (hp : p.Prime) : ‖invHom p‖ < 1 := by
  show ‖((p : ℝ))⁻¹‖ < 1
  rw [norm_inv, Real.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma prod_val : ∏ p ∈ s with p.Prime, (1 - invHom p)⁻¹ = (4294967295 / 2147483648 : ℝ) := by
  rw [Finset.filter_true_of_mem s_prime]
  unfold s
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  show (1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ * ((1 - ((5 : ℕ) : ℝ)⁻¹)⁻¹ * ((1 - ((17 : ℕ) : ℝ)⁻¹)⁻¹ *
    ((1 - ((257 : ℕ) : ℝ)⁻¹)⁻¹ * (1 - ((65537 : ℕ) : ℝ)⁻¹)⁻¹))) = _
  norm_num

end OMA.P143512

open OMA.S_oeis_a143512 OMA.P143512 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143512.main := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => invHom_lt hp) s).2
  rw [prod_val, ← term_eq] at h
  have e : (fun m : {m : ℕ // IsTerm m} => 1 / ((m : ℕ) : ℝ)) =
      fun m : ({m : ℕ | IsTerm m} : Set ℕ) => invHom m := by
    funext m
    show 1 / ((m : ℕ) : ℝ) = (((m : ℕ) : ℝ))⁻¹
    rw [one_div]
  rw [e]
  exact h
