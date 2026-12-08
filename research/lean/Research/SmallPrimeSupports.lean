import Research.PrimeDivisorsOfSolutions
import Research.PrimePolynomialRange

/-! # Two-prime supports in A327468 with a prescribed small divisor -/

namespace A327468

private theorem two_factor_shape {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m)
    (hcard : m.primeFactors.card ≤ 2) :
    ∃ e : ℕ, 0 < e ∧ (m = p^e ∨ ∃ q f : ℕ, q.Prime ∧ q ≠ p ∧ 0 < f ∧ m = p^e * q^f) := by
  let e := m.factorization p
  let u := m / p ^ e
  refine ⟨e, hp.factorization_pos_of_dvd hm.ne' hd, ?_⟩
  have hu := Nat.ordCompl_pos p hm.ne'
  have he : p ^ e * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hm.ne'
  by_cases hu1 : u = 1
  · exact Or.inl (by simpa [hu1] using he.symm)
  have hsmall : u.primeFactors ⊆ m.primeFactors.erase p := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨fun eq => hpu (eq ▸ Nat.dvd_of_mem_primeFactors hq), ?_⟩
    exact Nat.primeFactors_mono (Nat.ordCompl_dvd m p) hm.ne' hq
  have hb := Finset.card_le_card hsmall
  rw [Finset.card_erase_of_mem (hp.mem_primeFactors hd hm.ne')] at hb
  have hup : 0 < u := hu
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < u))
  obtain ⟨q, f, hq, hf, hpow⟩ := (isPrimePow_nat_iff u).mp
    (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))
  have hqd : q ∣ u := hpow ▸ dvd_pow_self q hf.ne'
  exact Or.inr ⟨q, f, hq, fun eq => hpu (eq ▸ hqd), hf, he.symm.trans (by rw [hpow])⟩

private theorem cofactor_test {k r q f : ℕ} (hq : q.Prime) (hf : 0 < f)
    (sol : r * q^f ∣ k ^ (r * q^f) + (k-1)) : q ∣ k^r + (k-1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd := ((dvd_pow_self q hf.ne').trans (dvd_mul_left (q^f) r)).trans sol
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, pow_mul, ZMod.pow_card_pow] at hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow]
  exact hd

/-- With at most two distinct prime divisors, the only terms divisible by three
in the sequence m ∣ 8^m+7 are 3 and 519. -/
theorem base_eight_three_dvd {m : ℕ} (hm : 0 < m) (hd : 3 ∣ m)
    (hcard : m.primeFactors.card ≤ 2) : m ∣ 8 ^ m + 7 ↔ m = 3 ∨ m = 519 := by
  constructor
  · intro sol
    have maxE {e : ℕ} (he : 0 < e) (hd : 3^e ∣ m) : e = 1 := by
      by_contra! h
      have hb := prime_power_bound (by decide : 3 ≤ 8) hm sol (by decide : Nat.Prime 3) he hd
      have := (pow_dvd_pow 3 (by omega : 2 ≤ e)).trans hb
      norm_num at this
    obtain ⟨e, he, hm' | ⟨q, f, hq, hne, hf, hm'⟩⟩ :=
      two_factor_shape hm (by decide : Nat.Prime 3) hd hcard
    · have he1 := maxE he (hm' ▸ dvd_rfl)
      simp [hm', he1]
    · have he1 := maxE he (hm' ▸ dvd_mul_right ..)
      rw [he1, pow_one] at hm'
      have hdq := cofactor_test (k := 8) hq hf (r := 3) (hm' ▸ sol)
      change q ∣ 3 * 173 at hdq
      obtain h3 | h173 := hq.dvd_mul.mp hdq
      · exact (hne ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3)).elim
      have hq173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)).mp h173
      subst q
      have hf1 : f = 1 := by
        by_contra! h
        have hb := prime_power_bound (by decide : 3 ≤ 8) hm sol hq hf (hm' ▸ dvd_mul_left ..)
        have bad := (pow_dvd_pow 173 (by omega : 2 ≤ f)).trans hb
        norm_num at bad
      exact Or.inr (by simpa [hf1] using hm')
  · rintro (rfl | rfl) <;> exact of_decide_eq_true (by decide +kernel)

private theorem prime_large_factor : Nat.Prime 518763225032024191 := by
  have p0 := PocklingtonBlocks.pk 956113 2 20 [(19919,1)]
    ⟨by norm_num, trivial⟩ (by decide +kernel)
  have p1 := PocklingtonBlocks.pk 214974359147 2 38 [(956113,1)]
    ⟨p0, trivial⟩ (by decide +kernel)
  have p2 := PocklingtonBlocks.pk 15908102576879 2 44 [(214974359147,1)]
    ⟨p1, trivial⟩ (by decide +kernel)
  exact PocklingtonBlocks.pk _ 2 59 [(15908102576879,1)]
    ⟨p2, trivial⟩ (by decide +kernel)

private theorem no_double_lift {q : ℕ} (hq : q = 3 ∨ q = 19 ∨ q = 23 ∨ q = 971 ∨
    q = 518763225032024191) : ¬ q^2 ∣ 7^(q-1) - 1 := by
  intro hd
  have hpos : 1 ≤ 7^(q-1) := Nat.one_le_pow _ _ (by decide)
  have hc := (Nat.modEq_iff_dvd' hpos).mpr hd
  change 1 % (q^2) = 7^(q-1) % (q^2) at hc
  have small : q-1 < 2^59 := by rcases hq with h | h | h | h | h <;> omega
  rw [← PocklingtonBlocks.pm_eq 59 _ _ _ small] at hc
  have impossible : 1 % (q^2) ≠ PocklingtonBlocks.pm 59 7 (q-1) (q^2) := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact impossible hc

private theorem forbidden_mod_four {m : ℕ} (hm : m % 4 = 3) (h5 : 5 ∣ m) :
    ¬ m ∣ 8^m + 7 := by
  intro sol
  have h := h5.trans sol
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  have he : m = 3 + 4 * (m/4) := by omega
  rw [he, pow_add, pow_mul, show (8 : ZMod 5)^4 = 1 by decide, one_pow, mul_one] at h
  exact (by decide : (8 : ZMod 5)^3 + 7 ≠ 0) h

/-- For a positive term with at most two different prime divisors, a factor
of five forces the term to be one of the two pure powers 5 and 25. -/
theorem base_eight_five_dvd {m : ℕ} (hm : 0 < m) (hd : 5 ∣ m)
    (hcard : m.primeFactors.card ≤ 2) : m ∣ 8 ^ m + 7 ↔ m = 5 ∨ m = 25 := by
  constructor
  · intro sol
    have maxE {e : ℕ} (he : 0 < e) (hd : 5^e ∣ m) : e = 1 ∨ e = 2 := by
      by_contra! h
      have hb := prime_power_bound (by decide : 3 ≤ 8) hm sol (by decide : Nat.Prime 5) he hd
      have := (pow_dvd_pow 5 (by omega : 3 ≤ e)).trans hb
      norm_num at this
    obtain ⟨e, he, hm' | ⟨q, f, hq, hne, hf, hm'⟩⟩ :=
      two_factor_shape hm (by decide : Nat.Prime 5) hd hcard
    · rcases maxE he (hm' ▸ dvd_rfl) with rfl | rfl <;> simp [hm']
    · have he12 := maxE he (hm' ▸ dvd_mul_right ..)
      have hdq := cofactor_test (k := 8) hq hf (r := 5^e) (hm' ▸ sol)
      have hbad : q ∣ 3 * 5 * 5 * 19 * 23 * 971 * 518763225032024191 := by
        apply hdq.trans
        rcases he12 with rfl | rfl <;> decide +kernel
      simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5), hne, or_false,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 971),
        Nat.prime_dvd_prime_iff_eq hq prime_large_factor, or_assoc] at hbad
      have hf1 : f = 1 := by
        by_contra! h
        have hb := prime_power_bound (by decide : 3 ≤ 8) hm sol hq hf (hm' ▸ dvd_mul_left ..)
        exact no_double_lift hbad ((pow_dvd_pow q (by omega : 2 ≤ f)).trans hb)
      have hq3 : q % 4 = 3 := by rcases hbad with rfl | rfl | rfl | rfl | rfl <;> decide
      have he5 : 5 ^ e % 4 = 1 := by rcases he12 with rfl | rfl <;> decide
      have hm3 : m % 4 = 3 := by rw [hm', hf1, pow_one, Nat.mul_mod, he5, hq3]
      exact (forbidden_mod_four hm3 hd sol).elim
  · rintro (rfl | rfl) <;> decide +kernel

#print axioms base_eight_three_dvd
#print axioms base_eight_five_dvd

end A327468
