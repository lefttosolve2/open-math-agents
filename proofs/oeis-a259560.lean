import OMAStatements.S_oeis_a259560
import Mathlib

/-!
# A259560: p + q is prime-partitionable for p = 2*k*q + 1, 2*k <= q - 3

AI-assisted (Claude).
Credit: @timlantin
OEIS A259560 author: Christopher Hunt Gribble (https://oeis.org/A259560); the conjecture and the
remark that the partition can be taken with P1 = {q, p} are recorded in A245664.

Proof. Put p = 2*k*q + 1, m = p + q, P1 = {q, p} and P2 = the primes below m other than q, p
(so 2 is in P2). Let n1 be odd with 1 <= n1 < m and n2 = m - n1. If q or p divides n1 we are
done. Otherwise n2 is not 1 (else n1 = q*(2*k+1)), so let r be the least prime factor of n2.
If r = q then n2 = q*t; t = 1 gives n1 = p, and t > 1 gives t >= q, so
n2 >= q*q >= (2*k+3)*q > m. If r = p then n2 = p*t; t = 1 gives n1 = q, and t >= 2 gives
n2 >= 2*p > m. Hence r is in P2 and divides n2.
-/

namespace OMA.P259560

theorem partitionable (q k : ℕ) (hq : q.Prime) (hqo : Odd q) (hk : 0 < k)
    (hkq : 2 * k ≤ q - 3) (hp : (2 * k * q + 1).Prime) :
    ∃ P1 P2 : Finset ℕ,
      (∀ r : ℕ, r ∈ P1 ∨ r ∈ P2 ↔ r.Prime ∧ r < 2 * k * q + 1 + q) ∧
      Disjoint P1 P2 ∧
      ∀ n1 : ℕ, 1 ≤ n1 → n1 < 2 * k * q + 1 + q → Odd n1 →
        ∃ p1 ∈ P1, ∃ p2 ∈ P2, p1 ∣ n1 ∨ p2 ∣ (2 * k * q + 1 + q - n1) := by
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    rcases hqo with ⟨j, hj⟩
    omega
  have hkq' : 2 * k + 3 ≤ q := by omega
  have hqa : q ≤ k * q := Nat.le_mul_of_pos_left q hk
  have hsq : (2 * k + 3) * q ≤ q * q := Nat.mul_le_mul_right q hkq'
  have hsq' : (2 * k + 3) * q = 2 * (k * q) + 3 * q := by ring
  have e : 2 * k * q = 2 * (k * q) := by ring
  rw [e] at hp ⊢
  generalize k * q = a at *
  have h2mem : 2 ∈ (Finset.range (2 * a + 1 + q)).filter
      (fun r => r.Prime ∧ r ≠ q ∧ r ≠ 2 * a + 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, by omega, by omega⟩
  refine ⟨{q, 2 * a + 1}, (Finset.range (2 * a + 1 + q)).filter
      (fun r => r.Prime ∧ r ≠ q ∧ r ≠ 2 * a + 1), ?_, ?_, ?_⟩
  · intro r
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((rfl | rfl) | ⟨h1, h2, -⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hp, by omega⟩
      · exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : r = q
      · exact Or.inl (Or.inl h3)
      · by_cases h4 : r = 2 * a + 1
        · exact Or.inl (Or.inr h4)
        · exact Or.inr ⟨h2, h1, h3, h4⟩
  · rw [Finset.disjoint_left]
    intro r hr h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_range] at h2
    rcases hr with h | h
    · exact h2.2.2.1 h
    · exact h2.2.2.2 h
  · intro n1 h1 hlt hodd
    by_cases hqn : q ∣ n1
    · exact ⟨q, by simp, 2, h2mem, Or.inl hqn⟩
    by_cases hpn : (2 * a + 1) ∣ n1
    · exact ⟨2 * a + 1, by simp, 2, h2mem, Or.inl hpn⟩
    obtain ⟨n2, hn2⟩ : ∃ n2, n2 = 2 * a + 1 + q - n1 := ⟨_, rfl⟩
    rw [← hn2]
    have hn2pos : 1 ≤ n2 := by omega
    have hn2ne : n2 ≠ 1 := by
      intro h
      apply hqn
      have h5 : n1 = 2 * a + q := by omega
      have h6 : q ∣ 2 * a + 3 * q := ⟨2 * k + 3, by rw [← hsq']; ring⟩
      have h7 : q ∣ 3 * q := Dvd.intro_left 3 rfl
      have h8 : q ∣ 2 * a := (Nat.dvd_add_left h7).mp h6
      rw [h5]
      exact Dvd.dvd.add h8 (dvd_refl q)
    have hr : n2.minFac.Prime := Nat.minFac_prime hn2ne
    have hrd : n2.minFac ∣ n2 := Nat.minFac_dvd n2
    have hrle : n2.minFac ≤ n2 := Nat.le_of_dvd (by omega) hrd
    by_cases hrq : n2.minFac = q
    · exfalso
      obtain ⟨t, ht⟩ := hrd
      rw [hrq] at ht
      rcases Nat.lt_trichotomy t 1 with h | h | h
      · have : t = 0 := by omega
        rw [this] at ht
        omega
      · rw [h, Nat.mul_one] at ht
        apply hpn
        have : n1 = 2 * a + 1 := by omega
        rw [this]
      · have hs : t.minFac.Prime := Nat.minFac_prime (by omega)
        have hsd : t.minFac ∣ n2 := by
          rw [ht]
          exact Dvd.dvd.mul_left (Nat.minFac_dvd t) q
        have h9 : n2.minFac ≤ t.minFac := Nat.minFac_le_of_dvd hs.two_le hsd
        have h10 : t.minFac ≤ t := Nat.minFac_le (by omega)
        have h11 : q ≤ t := by omega
        have h12 : q * q ≤ q * t := Nat.mul_le_mul_left q h11
        omega
    · by_cases hrp : n2.minFac = 2 * a + 1
      · exfalso
        obtain ⟨t, ht⟩ := hrd
        rw [hrp] at ht
        rcases Nat.lt_trichotomy t 1 with h | h | h
        · have : t = 0 := by omega
          rw [this] at ht
          omega
        · rw [h, Nat.mul_one] at ht
          apply hqn
          have : n1 = q := by omega
          rw [this]
        · have h12 : (2 * a + 1) * 2 ≤ (2 * a + 1) * t := Nat.mul_le_mul_left _ h
          omega
      · refine ⟨q, by simp, n2.minFac, ?_, Or.inr hrd⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hr, hrq, hrp⟩

end OMA.P259560

theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro q k hq hqo hk hkq hp
  exact OMA.P259560.partitionable q k hq hqo hk hkq hp
