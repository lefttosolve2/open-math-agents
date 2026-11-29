import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R1
import Mathlib

/-!
Every n ≥ 1 satisfies n ≤ 2 φ(n) ^ 2 (odd n satisfy n ≤ φ(n) ^ 2 by multiplicativity, and the
power of two costs the factor 2). So any m′ with φ(m′) = φ(m) is 2k or gives an even 2m′ = 2k
with k inside the tested range, and the hypothesis forces m′ = m: the value φ(m) is taken once.
-/

namespace Erdos694Bridge

theorem odd_le_totient_sq : ∀ n : ℕ, Odd n → n ≤ n.totient ^ 2 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h2 | h2
      · subst h2
        exact absurd hodd (by
          rw [Nat.not_odd_iff_even]
          exact (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩))
      · have := hp.two_le
        rcases h2 with ⟨t, ht⟩
        omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, mul_pow, pow_succ]
    have h1 : p ^ j ≤ (p ^ j) ^ 2 := by
      have : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      have : q + 3 - 1 = q + 2 := by omega
      rw [this]
      nlinarith
    exact Nat.mul_le_mul h1 h2
  | zero => intro h; exact absurd h (by decide)
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hoa) (ihb hob)

theorem le_two_mul_totient_sq (n : ℕ) (hn : n ≠ 0) : n ≤ 2 * n.totient ^ 2 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : (2 ^ k).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left k
  rw [Nat.totient_mul hcop, mul_pow]
  have h1 := odd_le_totient_sq m hm
  have h2 : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      simp only [Nat.add_one_sub_one, mul_one]
      rw [pow_succ]
      nlinarith
  exact le_trans (Nat.mul_le_mul h2 h1) (le_of_eq (by ring))

end Erdos694Bridge

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_carmichael_R1.H1 := by
  rintro ⟨m, hm4, hdvd, h⟩
  have hmpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  refine ⟨m.totient, hmpos, m, rfl, ?_⟩
  intro m' hm'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    simp at hm'
    omega
  have hbound := Erdos694Bridge.le_two_mul_totient_sq m' hm'0
  rw [hm'] at hbound
  rcases Nat.even_or_odd m' with hev | hodd
  · obtain ⟨k, rfl⟩ := hev
    by_contra hne
    have h2k : k + k = 2 * k := by ring
    rw [h2k] at hm' hne hbound
    exact h k (by omega) (by omega) hne hm'
  · exfalso
    have h1 := Nat.totient_two_mul_of_odd hodd
    obtain ⟨t, rfl⟩ := hodd
    obtain ⟨q, rfl⟩ := hdvd
    exact h (2 * t + 1) (by omega) hbound (by omega) (by rw [h1, hm'])
