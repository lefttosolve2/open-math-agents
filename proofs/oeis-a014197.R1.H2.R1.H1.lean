import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a014197_R1_H2_R1.H1` (Carmichael's totient-multiplicity conjecture for the
family `1806² ∣ x`, `8 ∤ x`, from a prime dividing `x` exactly once).

Klee's construction (cf. Ford, *The Distribution of Totients*, Lemma 7.2): write `x = p · u`.
Every prime factor of `p - 1` lies in `{2, 3, 7, 43}` - each listed predecessor divides
`2^8 · 3^4 · 7^2 · 43`, so a prime divisor of `p - 1` divides `2 · 3 · 7 · 43 = 1806`, hence `x`
(as `1806² ∣ x`); and it is not `p` (as `p ∤ p - 1`), hence it divides `u`. So all prime factors
of `p - 1` divide `u`, which gives the totient-preserving move `y = (p - 1) · u`: for any `m ≠ 0`
and `s ≠ 0` whose prime factors all divide `m`, one has `φ(m · s) = φ(m) · s` (each prime
exponent only increases), so `φ(y) = φ(u) · (p - 1) = φ(x)`, and `y < x` is distinct.
-/

namespace OMAProof.A14197

/-- Increasing the exponents of primes already dividing `m` scales the totient:
if all prime factors of `s` divide `m`, then `φ (m * s) = φ m * s`. -/
lemma totient_mul_of_prime_dvd {m : ℕ} (_hm : m ≠ 0) :
    ∀ s : ℕ, (∀ q ∈ s.primeFactors, q ∣ m) → (m * s).totient = m.totient * s := by
  intro s
  refine Nat.strong_induction_on s (fun s ih => ?_)
  intro h
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · rcases eq_or_ne s 1 with rfl | hs1
    · simp
    · have hs2 : 2 ≤ s := by omega
      have hqp : s.minFac.Prime := Nat.minFac_prime (by omega : s ≠ 1)
      have hqd : s.minFac ∣ s := Nat.minFac_dvd s
      obtain ⟨t, htfl⟩ : ∃ t, s = s.minFac * t :=
        ⟨s / s.minFac, (Nat.mul_div_cancel' hqd).symm⟩
      have ht0 : t ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at htfl
        omega
      have h1m : 1 < s.minFac := hqp.one_lt
      have htt : t < s := by
        have h : 1 * t < s.minFac * t := Nat.mul_lt_mul_of_pos_right h1m (Nat.pos_of_ne_zero ht0)
        rw [Nat.one_mul] at h
        exact lt_of_lt_of_le h (le_of_eq htfl.symm)
      have hts : t ∣ s := ⟨s.minFac, htfl.trans (mul_comm _ _)⟩
      have hqr : s.minFac ∣ m :=
        h s.minFac (hqp.mem_primeFactors hqd (Nat.ne_of_gt (by omega)))
      have htm : ∀ r ∈ t.primeFactors, r ∣ m := by
        intro r hr
        obtain ⟨hrp, hrt, -⟩ := Nat.mem_primeFactors.mp hr
        exact h r (hrp.mem_primeFactors (Nat.dvd_trans hrt hts) (Nat.ne_of_gt (by omega)))
      have hsq : m * s = s.minFac * (m * t) :=
        (congr_arg (fun k => m * k) htfl).trans (by ring : m * (s.minFac * t) = s.minFac * (m * t))
      have hsq2 : m.totient * s = s.minFac * (m.totient * t) :=
        (congr_arg (fun k => m.totient * k) htfl).trans
          (by ring : m.totient * (s.minFac * t) = s.minFac * (m.totient * t))
      calc (m * s).totient = (s.minFac * (m * t)).totient := by rw [hsq]
        _ = s.minFac * (m * t).totient :=
          Nat.totient_mul_of_prime_of_dvd hqp (dvd_mul_of_dvd_left hqr t)
        _ = s.minFac * (m.totient * t) := by rw [ih t htt htm]
        _ = m.totient * s := hsq2.symm

/-- A prime divisor of a divisor of `2^8 · 3^4 · 7^2 · 43` divides `2 · 3 · 7 · 43 = 1806`. -/
lemma smooth_dvd_1806 {r n : ℕ} (hr : r.Prime) (hn : n ∣ 2 ^ 8 * 3 ^ 4 * 7 ^ 2 * 43)
    (hrn : r ∣ n) : r ∣ 1806 := by
  have hrN : r ∣ 2 ^ 8 * 3 ^ 4 * 7 ^ 2 * 43 := dvd_trans hrn hn
  rcases hr.dvd_mul.mp hrN with h12 | h43
  · rcases hr.dvd_mul.mp h12 with h1 | h7
    · rcases hr.dvd_mul.mp h1 with h2 | h3
      · exact dvd_trans (hr.dvd_of_dvd_pow h2) (by decide : (2 : ℕ) ∣ 1806)
      · exact dvd_trans (hr.dvd_of_dvd_pow h3) (by decide : (3 : ℕ) ∣ 1806)
    · exact dvd_trans (hr.dvd_of_dvd_pow h7) (by decide : (7 : ℕ) ∣ 1806)
  · exact dvd_trans h43 (by decide : (43 : ℕ) ∣ 1806)

/-- The 16 listed primes, and that each predecessor divides `2^8 · 3^4 · 7^2 · 43`. -/
lemma hlist : ∀ q ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
    List ℕ), q.Prime ∧ (q - 1) ∣ 2 ^ 8 * 3 ^ 4 * 7 ^ 2 * 43 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num, by norm_num⟩
  all_goals exact ⟨by norm_num, by norm_num⟩

theorem main : OMA.R_oeis_a014197_R1_H2_R1.H1 := by
  intro x p hx h18 h8 hp hpx hp2
  obtain ⟨hpp, hN⟩ := hlist p hp
  obtain ⟨u, hxp⟩ : ∃ u, x = p * u := ⟨x / p, (Nat.mul_div_cancel' hpx).symm⟩
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hxp, hz, mul_zero] at hx
    omega
  have hup : 0 < u := Nat.pos_of_ne_zero hu0
  have h16 : (1806 : ℕ) ∣ 1806 ^ 2 := pow_dvd_pow 1806 (by norm_num : 1 ≤ 2)
  have hsm : ∀ r ∈ (p - 1).primeFactors, r ∣ u := by
    intro r hr
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hr
    have h1806 : r ∣ 1806 := smooth_dvd_1806 hrp hN hrd
    have hrx : r ∣ x := dvd_trans h1806 (dvd_trans h16 h18)
    rw [hxp] at hrx
    rcases hrp.dvd_mul.mp hrx with hrp' | hru
    · exfalso
      rcases Nat.Prime.eq_one_or_self_of_dvd hpp r hrp' with e | he
      · exact hrp.ne_one e
      · rw [he] at hr
        have hd : p ∣ p - 1 := Nat.dvd_of_mem_primeFactors hr
        have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
        have := Nat.le_of_dvd hpos hd
        omega
    · exact hru
  have hp1 : 1 < p := hpp.one_lt
  refine ⟨u * (p - 1), mul_pos hup (Nat.sub_pos_of_lt hp1), ?_, ?_⟩
  · have hlt : u * (p - 1) < x := by
      have hlt2 : u * (p - 1) < u * p :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (Nat.Prime.pos hpp).ne') hup
      have hupe : u * p = x := (mul_comm u p).trans hxp.symm
      exact lt_of_lt_of_le hlt2 (le_of_eq hupe)
    exact Nat.ne_of_lt hlt
  · have hcu : Nat.Coprime p u := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hu'
      exact hp2 (by rw [hxp]; simpa [pow_two] using mul_dvd_mul_left p hu')
    calc (u * (p - 1)).totient = u.totient * (p - 1) := totient_mul_of_prime_dvd hu0 (p - 1) hsm
      _ = (p * u).totient := by
        rw [Nat.totient_mul hcu, Nat.totient_prime hpp]
        exact Nat.mul_comm _ _
      _ = x.totient := by rw [hxp]

end OMAProof.A14197

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H1 := OMAProof.A14197.main
