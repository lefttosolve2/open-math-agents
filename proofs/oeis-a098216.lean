import OMAStatements.S_oeis_a098216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a098216.main := by
  intro hgold k hk_odd hk_rep
  constructor
  · constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      omega
    · intro hk1
      rcases hk_odd with ⟨m, rfl⟩
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      exact hgold (2 * m + 1 + 1) (by omega) hev
  · intro p q hp hq hpq hpneq
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpneq
    have htot : (p * q).totient = (p - 1) * (q - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hmul : p * q = (p - 1) * (q - 1) + k := by
      set a := p - 1
      set b := q - 1
      have ha : p = a + 1 := by omega
      have hb : q = b + 1 := by omega
      have hk : k = a + b + 1 := by omega
      rw [ha, hb, hk]
      ring
    have hcot : p * q - (p * q).totient = k := by
      rw [htot, hmul, Nat.add_sub_cancel_left]
    refine ⟨hcot, ?_, ?_, ?_⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · exact Nat.not_prime_mul (by omega) (by omega)
    · rwa [hcot]
