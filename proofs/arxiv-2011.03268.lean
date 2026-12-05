import OMAStatements.S_arxiv_2011_03268

-- Proof (Doğa Özden and Claude) of Claim 5.8 of arXiv:2011.03268 (Krishnamoorthy–Sheng).
-- Mod N the sum for p equals the sum S = 1 + q + ⋯ + q^(f−1), and (q − 1) S = q^f − 1. Let
-- M = N d^(k+1) and f = φ(M); q is prime to M, so M ∣ q^f − 1. For a prime power ℓ^e ∣ N:
-- if ℓ ∤ q − 1, then ℓ^e ∣ M ∣ (q − 1) S gives ℓ^e ∣ S; if ℓ ∣ q − 1, then ℓ ∣ d, so
-- ℓ^(e+1) ∣ N d ∣ M and ℓ^e ∣ φ(ℓ^(e+1)) ∣ f, and ℓ^e ∣ 1 + q + ⋯ + q^(ℓ^e m − 1) whenever
-- q ≡ 1 (mod ℓ) (lifting the exponent: each block of ℓ consecutive powers of q^n sums to 0 mod ℓ).
-- (This avoids the published lcm step, which can fail, e.g. N = 294, q = 145.)

namespace OMA.P2011_03268

open Finset

theorem geom_split (x a b : ℕ) :
    ∑ i ∈ range (a * b), x ^ i = (∑ i ∈ range a, x ^ i) * ∑ j ∈ range b, (x ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add, add_right_inj, mul_comm,
      sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, mul_comm a b, add_comm]

theorem L (t q : ℕ) (hq : q ≡ 1 [MOD t]) : ∀ e m : ℕ, t ^ e ∣ ∑ i ∈ range (t ^ e * m), q ^ i := by
  intro e
  induction e with
  | zero => intro m; simp
  | succ e ih =>
    intro m
    have h1 : t ^ (e + 1) * m = (t ^ e * m) * t := by ring
    rw [h1, geom_split, pow_succ]
    refine mul_dvd_mul (ih m) ?_
    have hx : q ^ (t ^ e * m) ≡ 1 [MOD t] := by simpa using hq.pow (t ^ e * m)
    have : (∑ j ∈ range t, (q ^ (t ^ e * m)) ^ j) ≡ ∑ j ∈ range t, 1 [MOD t] := by
      unfold Nat.ModEq
      rw [sum_nat_mod]
      conv_rhs => rw [sum_nat_mod]
      congr 1
      apply sum_congr rfl
      intro j _
      have := hx.pow j
      rw [one_pow] at this
      exact this
    rw [sum_const, card_range, smul_eq_mul, mul_one] at this
    exact (Nat.modEq_zero_iff_dvd).1 (this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))

theorem main_proof : ∀ (N p q : ℕ), p.Prime → Nat.Coprime p N → 1 ≤ q → q ≤ N - 1 → q ≡ p [MOD N] →
    ∀ d N' q' : ℕ, d = Nat.gcd N (q - 1) → N = d * N' → q - 1 = d * q' →
    ∀ k : ℕ, (d = 1 ∨ (d ^ k ∣ q' ∧ ¬ d ^ (k + 1) ∣ q')) →
      N ∣ ∑ i ∈ Finset.range (Nat.totient (N * d ^ (k + 1))), p ^ i := by
  intro N p q hp hpN hq1 hqN hqp d N' q' hd hN hq' k _
  set f := Nat.totient (N * d ^ (k + 1)) with hf
  set M := N * d ^ (k + 1) with hM
  -- reduce from p to q
  have hsum : (∑ i ∈ range f, p ^ i) ≡ ∑ i ∈ range f, q ^ i [MOD N] := by
    unfold Nat.ModEq
    rw [sum_nat_mod]
    conv_rhs => rw [sum_nat_mod]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (hqp.symm.pow i)
  refine (Nat.modEq_zero_iff_dvd.1 (hsum.trans (Nat.modEq_zero_iff_dvd.2 ?_)))
  have hqN' : Nat.Coprime q N := by
    unfold Nat.Coprime; rw [hqp.gcd_eq]; exact hpN
  have hdN : d ∣ N := hd ▸ Nat.gcd_dvd_left N (q - 1)
  have hqM : Nat.Coprime q M :=
    Nat.Coprime.mul_right hqN' (Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right hdN hqN'))
  have hMdvd : M ∣ q ^ f - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq1)).1 (Nat.ModEq.pow_totient hqM).symm
  set S := ∑ i ∈ range f, q ^ i with hS
  have hgeom : (q - 1) * S = q ^ f - 1 := by
    have h1 : ((q : ℤ) - 1) * ∑ i ∈ range f, (q : ℤ) ^ i = (q : ℤ) ^ f - 1 := mul_geom_sum _ _
    have : (((q - 1) * S : ℕ) : ℤ) = ((q ^ f - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1), Nat.cast_mul, Nat.cast_sub hq1]
      push_cast [hS]
      exact h1
    exact_mod_cast this
  have hNM : N ∣ M := Dvd.intro _ rfl
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l e hl hle
  by_cases hlq : l ∣ q - 1
  · rcases Nat.eq_zero_or_pos e with he | he
    · rw [he, pow_zero]; exact one_dvd _
    have hlN : l ∣ N := (dvd_pow_self l he.ne').trans hle
    have hld : l ∣ d := hd ▸ Nat.dvd_gcd hlN hlq
    have h1 : l ^ (e + 1) ∣ M := by
      rw [pow_succ, hM]
      exact mul_dvd_mul hle (hld.trans (dvd_pow_self d (Nat.succ_ne_zero k)))
    have h2 : l ^ e ∣ f := by
      have := Nat.totient_dvd_of_dvd h1
      rw [Nat.totient_prime_pow_succ hl] at this
      exact (Dvd.intro _ rfl).trans this
    obtain ⟨m, hm⟩ := h2
    have hq1l : q ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' hq1).2 hlq).symm
    rw [hS, hm]
    exact L l q hq1l e m
  · have hc : Nat.Coprime (l ^ e) (q - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hlq)
    have : l ^ e ∣ (q - 1) * S := hgeom ▸ (hle.trans (hNM.trans hMdvd))
    exact hc.dvd_of_dvd_mul_left this

end OMA.P2011_03268

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main :=
  OMA.P2011_03268.main_proof
