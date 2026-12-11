import OMAStatements.S_mo_235733

/-!
# Bound an even near-perfect number in terms of its odd part

Write `n = 2^k * m` with `m` odd, and let `d` be the omitted divisor.
The divisor-sum identity gives `σ(m) + d = 2^(k+1) * (σ(m) - m)`.
The part of `d` supported on 2 divides `σ(m)`, and the remaining part
is a divisor of `m`. This bounds `n` for a fixed `m`.
-/

namespace OMA.R_mo_235733_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_mo_235733 (IsNearPerfect)

/-- Finiteness for the odd subfamily. -/
def H1 : Prop := {n : ℕ | IsNearPerfect n ∧ 4 < n.primeFactors.card ∧ ¬ 2 ∣ n}.Finite

/-- A uniform bound on the odd parts of the even subfamily. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ,
  IsNearPerfect n → 4 < n.primeFactors.card → 2 ∣ n → ordCompl[2] n ≤ B

private lemma sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

/-- The near-perfect identity bounds each fiber of the odd-part map. -/
lemma le_oddPart_bound {n : ℕ} (hn : IsNearPerfect n) :
    n ≤ ordCompl[2] n * (ordCompl[2] n + 1) * (ordCompl[2] n)^2 := by
  obtain ⟨hnpos, d, hd, he⟩ := hn
  let a : ℕ := 2 ^ n.factorization 2
  let m : ℕ := ordCompl[2] n
  let s : ℕ := σ 1 m
  have hm : 0 < m := Nat.ordCompl_pos 2 hnpos.ne'
  have hs : 0 < s := sigma_pos 1 m hm.ne'
  have hnm : a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc : a.Coprime m :=
    (Nat.coprime_ordCompl Nat.prime_two hnpos.ne').pow_left _
  have hdiv : d ∣ a * m := hnm ▸ (Nat.mem_properDivisors.mp hd).1
  have hsig : σ 1 a * s = 2 * (a * m) + d := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, hnm, sigma_one_apply, he]
  have htwo : σ 1 a + 1 = 2 * a := sigma_two_pow _
  have hbalance : (2 * a) * s = (s + d) + (2 * a) * m := by
    calc
      (2 * a) * s = (σ 1 a + 1) * s := by rw [htwo]
      _ = σ 1 a * s + s := by rw [Nat.add_mul, one_mul]
      _ = (s + d) + (2 * a) * m := by rw [hsig]; ring
  have hex : s + d = (2 * a) * (s - m) := by
    rw [Nat.mul_sub]
    omega
  let g := d.gcd a
  have hga : g ∣ a := Nat.gcd_dvd_right d a
  have hgd : g ∣ d := Nat.gcd_dvd_left d a
  have hgsd : g ∣ s + d := by
    rw [hex]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hga 2) _
  have hgs : g ∣ s := (Nat.dvd_add_iff_left hgd).mpr hgsd
  have hdf : g * d.gcd m = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hdiv
  have hbd : d ≤ s * m := by
    rw [← hdf]
    exact Nat.mul_le_mul (Nat.le_of_dvd hs hgs) (Nat.le_of_dvd hm (Nat.gcd_dvd_right d m))
  have hgap : 1 ≤ s - m := by
    by_contra h
    have hz : s - m = 0 := by omega
    rw [hz, mul_zero] at hex
    omega
  have hlin : 2 * a ≤ s + d := by
    rw [hex]
    simpa using Nat.mul_le_mul_left (2 * a) hgap
  have ha : a ≤ (m + 1) * s := by
    rw [Nat.add_mul, one_mul, mul_comm m s]
    omega
  have hss : s ≤ m ^ 2 := by simpa [s] using sigma_le_pow_succ 1 m
  calc
    n = a * m := hnm.symm
    _ ≤ ((m + 1) * s) * m := Nat.mul_le_mul_right m ha
    _ = m * (m + 1) * s := by ring
    _ ≤ m * (m + 1) * m ^ 2 := Nat.mul_le_mul_left _ hss

theorem main : H1 → H2 → type_of% @OMA.S_mo_235733.main := by
  intro hodd ⟨B, hB⟩
  have heven : {n : ℕ | IsNearPerfect n ∧ 4 < n.primeFactors.card ∧ 2 ∣ n}.Finite := by
    refine (Set.finite_Iic (B * (B + 1) * B ^ 2)).subset ?_
    rintro n ⟨hn, hr, he⟩
    have hm := hB n hn hr he
    change n ≤ B * (B + 1) * B ^ 2
    refine (le_oddPart_bound hn).trans ?_
    gcongr
  refine (hodd.union heven).subset ?_
  rintro n ⟨hn, hr⟩
  by_cases he : 2 ∣ n
  · exact Or.inr ⟨hn, hr, he⟩
  · exact Or.inl ⟨hn, hr, he⟩

end OMA.R_mo_235733_R2
