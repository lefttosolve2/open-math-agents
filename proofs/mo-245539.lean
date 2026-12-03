import OMAStatements.S_mo_245539
import Mathlib

theorem OMA.W259.mu_sum (n : ℕ) (hn : n ≠ 1) :
    ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℝ) = 0 := by
  have := congrArg (fun F => F n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply_ne hn] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q ℓ f g weights _ _ hbij hpf _ _ hgf hg1 hw
  -- key fact: for q prime dividing Q, ℓ q is a prime factor of P
  have hprime : ∀ d ∈ Q.divisors, ∀ q ∈ d.primeFactors, 1 < g (ℓ q) ∧ g (ℓ q) ≤ f q := by
    intro d hd q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have hQ : Q ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hqQ : q ∈ Q.divisors :=
      Nat.mem_divisors.mpr ⟨hqd.trans (Nat.mem_divisors.mp hd).1, hQ⟩
    have hm : ℓ q ∈ (ℓ q).primeFactors := by
      apply (hpf q hqQ).mapsTo
      simp [Nat.Prime.primeFactors hqp]
    have hlp : (ℓ q).Prime := Nat.prime_of_mem_primeFactors hm
    have hlP : ℓ q ∈ P.divisors := hbij.mapsTo hqQ
    have hlPf : ℓ q ∈ P.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hlp, (Nat.mem_divisors.mp hlP).1, (Nat.mem_divisors.mp hlP).2⟩
    exact ⟨hg1 _ hlPf, hgf q hqQ⟩
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    have hA : 0 < ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) :=
      Finset.prod_pos fun q hq => by linarith [(hprime d hd q hq).1]
    have hB : 0 < ∏ q ∈ d.primeFactors, (f q - 1) :=
      Finset.prod_pos fun q hq => by linarith [(hprime d hd q hq).1, (hprime d hd q hq).2]
    have hAB : ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) ≤ ∏ q ∈ d.primeFactors, (f q - 1) :=
      Finset.prod_le_prod (fun q hq => by linarith [(hprime d hd q hq).1])
        (fun q hq => by linarith [(hprime d hd q hq).2])
    by_cases h1 : d.primeFactors = ∅
    · rw [h1, Finset.prod_empty, Finset.prod_empty]
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h1
      have hm : ℓ q ∈ (ℓ d).primeFactors := (hpf d hd).mapsTo hq
      have hne : ℓ d ≠ 1 := by
        intro h; rw [h] at hm; simp at hm
      have hw0 : OMA.S_mo_245539.divisorWeight weights (ℓ d) ≤ 0 := by
        have := hw (ℓ d) (hbij.mapsTo hd)
        rwa [OMA.W259.mu_sum _ hne] at this
      rw [div_le_div_iff₀ hA hB]
      nlinarith
  · apply Finset.sum_nbij ℓ (fun d hd => hbij.mapsTo hd) (hbij.injOn) (by
      intro n hn
      obtain ⟨d, hd, rfl⟩ := hbij.surjOn hn
      exact ⟨d, hd, rfl⟩)
    intro d hd
    congr 1
    apply Finset.prod_nbij ℓ (fun q hq => (hpf d hd).mapsTo hq) (hpf d hd).injOn (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := (hpf d hd).surjOn hn
      exact ⟨q, hq, rfl⟩)
    intro q _
    rfl
