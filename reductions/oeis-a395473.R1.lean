import OMAStatements.S_oeis_a395473

/-!
# Reduction R1 for A395473

Credit: @hafidh561

`H1` is the OEIS character-field identity: for a prime `p > 2`, the fields `Q(chi)`
are exactly the cyclotomic subfields `Q(zeta_d)` with `d` an even divisor of
`p - 1`, so there are `tau((p-1)/2)` of them.  This is standard cyclotomic
Galois theory (Kronecker--Weber for the character values), but it is not in
Mathlib.

`H2` is the prime-tuple input used by the OEIS entry: for each composite `k`
there are `f`, `g >= 1` with `(f+1)*(g+1) = k` and infinitely many primes `t`
such that `2*3^f*t^g + 1` is prime.  For `t` such a prime, the modulus
`q = 2*3^f*t^g + 1` satisfies `(q-1)/2 = 3^f * t^g`, whose divisor count is
`k`.  `H2` is a special case of Schinzel's Hypothesis H applied to the pair of
polynomials `X` and `2*3^f*X^g + 1` (the second is irreducible by Capelli's
criterion, since `2*3^f` is not a `p`-th power for any `p | g`).
-/

namespace OMA.R_oeis_a395473_R1
open OMA.S_oeis_a395473

/-- OEIS identity for prime moduli: `a(p) = tau((p-1)/2)` for odd primes `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → a p = (Nat.divisors ((p - 1) / 2)).card

/-- Prime-tuple input (an instance of Schinzel's Hypothesis H). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → ¬ k.Prime →
    ∃ f g : ℕ, 1 ≤ g ∧ (f + 1) * (g + 1) = k ∧
      Set.Infinite {t : ℕ | t.Prime ∧ (2 * 3 ^ f * t ^ g + 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395473.main := by
  intro h1 h2 k hk1 hkcomp
  obtain ⟨f, g, hg1, hfg, hinf⟩ := h2 k hk1 hkcomp
  have hS : Set.Infinite {t : ℕ | t.Prime ∧ (2 * 3 ^ f * t ^ g + 1).Prime ∧ t ≠ 3} := by
    have hd := hinf.sdiff (Set.finite_singleton (3 : ℕ))
    convert hd using 1
    ext t
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    tauto
  have hinj : Function.Injective (fun t : ℕ => 2 * 3 ^ f * t ^ g + 1) := by
    intro t u htu
    have hg0 : g ≠ 0 := by omega
    have h1' : 2 * 3 ^ f * t ^ g = 2 * 3 ^ f * u ^ g := by
      exact Nat.add_right_cancel htu
    have h2 : t ^ g = u ^ g := by
      exact Nat.mul_left_cancel (by positivity) h1'
    exact Nat.pow_left_injective hg0 h2
  have hImg : Set.Infinite
      ((fun t : ℕ => 2 * 3 ^ f * t ^ g + 1) '' {t : ℕ | t.Prime ∧ (2 * 3 ^ f * t ^ g + 1).Prime ∧ t ≠ 3}) :=
    hS.image (fun _ _ _ _ h => hinj h)
  refine hImg.mono ?_
  rintro q ⟨t, ⟨htp, hqp, ht3⟩, rfl⟩
  have ht2 : 2 ≤ t := htp.two_le
  have h3f : 1 ≤ 3 ^ f := Nat.one_le_pow f 3 (by norm_num)
  have htg : 2 ≤ t ^ g := by
    calc (2 : ℕ) ≤ t := ht2
      _ = t ^ 1 := by simp
      _ ≤ t ^ g := Nat.pow_le_pow_right (by omega) hg1
  have hq2 : 2 < 2 * 3 ^ f * t ^ g + 1 := by nlinarith [h3f, htg]
  have hval := h1 (2 * 3 ^ f * t ^ g + 1) hqp hq2
  refine ⟨le_trans (by norm_num : 1 ≤ 3) (Nat.succ_le_of_lt hq2), ?_⟩
  rw [hval]
  have hqdiv : (2 * 3 ^ f * t ^ g + 1 - 1) / 2 = 3 ^ f * t ^ g := by
    rw [Nat.add_sub_cancel, mul_assoc]
    exact Nat.mul_div_right _ (by norm_num)
  rw [hqdiv]
  have h3t : Nat.Coprime (3 : ℕ) t := by
    rw [Nat.coprime_comm]
    exact (htp.coprime_iff_not_dvd).mpr
      (fun hd => ht3 ((Nat.prime_three.dvd_iff_eq (by omega : t ≠ 1)).mp hd).symm)
  have hcop : Nat.Coprime (3 ^ f) (t ^ g) := h3t.pow f g
  rw [hcop.card_divisors_mul]
  have h3 : (3 ^ f).divisors.card = f + 1 := by
    rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 3)]
    simp
  have ht : (t ^ g).divisors.card = g + 1 := by
    rw [Nat.divisors_prime_pow htp]
    simp
  rw [h3, ht, hfg]

end OMA.R_oeis_a395473_R1
