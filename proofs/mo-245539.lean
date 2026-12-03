import OMAStatements.S_mo_245539
import Mathlib

open ArithmeticFunction in
theorem OMA.musum (m : ℕ) (h : m ≠ 1) : ∑ n ∈ m.divisors, ((ArithmeticFunction.moebius n : ℤ) : ℝ) = 0 := by
  have := congrArg (fun F : ArithmeticFunction ℝ => F m) (coe_zeta_mul_coe_moebius (R := ℝ))
  simp only [coe_zeta_mul_apply, one_apply_ne h] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q ℓ f g weights _ _ hB hB2 _ _ hfg hg hw
  -- key: for q prime factor of d ∣ Q, ℓ q ∈ P.primeFactors
  have hprime : ∀ d ∈ Q.divisors, ∀ q ∈ d.primeFactors, ℓ q ∈ P.primeFactors := by
    intro d hd q hq
    have hqQ : q ∈ Q.divisors := by
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨(Nat.dvd_of_mem_primeFactors hq).trans hd.1, hd.2⟩
    have h1 := (hB2 q hqQ).mapsTo (show q ∈ (↑q.primeFactors : Set ℕ) by
      simp [Nat.prime_of_mem_primeFactors hq])
    have h2 := hB.mapsTo hqQ
    simp only [Finset.mem_coe] at h1 h2
    rw [Nat.mem_divisors] at h2
    exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, h2.1, h2.2⟩
  have hprod : ∀ d ∈ Q.divisors, ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) =
      ∏ p ∈ (ℓ d).primeFactors, (g p - 1) := by
    intro d hd
    exact Finset.prod_nbij ℓ (fun a ha => (hB2 d hd).mapsTo ha) (fun a ha b hb h => (hB2 d hd).injOn ha hb h)
      (fun b hb => (hB2 d hd).surjOn hb) (fun _ _ => rfl)
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    by_cases h1 : d = 1
    · subst h1; simp
    · have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
      obtain ⟨q0, hq0⟩ : d.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]; omega
      have hl1 : ℓ d ≠ 1 := by
        intro h
        have := (hB2 d hd).mapsTo hq0
        simp [h] at this
      have hwle : OMA.S_mo_245539.divisorWeight weights (ℓ d) ≤ 0 := by
        have := hw (ℓ d) (hB.mapsTo hd)
        rwa [OMA.musum _ hl1] at this
      have hpos : ∀ q ∈ d.primeFactors, 0 < g (ℓ q) - 1 := by
        intro q hq
        have := hg _ (hprime d hd q hq); linarith
      have hle : ∀ q ∈ d.primeFactors, g (ℓ q) - 1 ≤ f q - 1 := by
        intro q hq
        have hqQ : q ∈ Q.divisors := by
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨(Nat.dvd_of_mem_primeFactors hq).trans hd.1, hd.2⟩
        have := hfg q hqQ; linarith
      have hA : 0 < ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) := Finset.prod_pos hpos
      have hAB : ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) ≤ ∏ q ∈ d.primeFactors, (f q - 1) :=
        Finset.prod_le_prod (fun q hq => (hpos q hq).le) hle
      rw [div_le_div_iff₀ hA (hA.trans_le hAB)]
      exact mul_le_mul_of_nonpos_left hAB hwle
  · apply Finset.sum_nbij ℓ (fun a ha => hB.mapsTo ha) (fun a ha b hb h => hB.injOn ha hb h)
      (fun b hb => hB.surjOn hb)
    intro d hd
    rw [hprod d hd]
