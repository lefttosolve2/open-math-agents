import OMAStatements.S_mo_117296
import Mathlib

-- Problem: prime divisors of Phi_p(n) (MathOverflow 117296)
-- Work in ZMod l: with x = n mod l, (x - 1) * Phi_p(x) = x^p - 1. If Phi_p(x) = 0 then either x = 1
-- (so p = 0 in ZMod l, l = p) or x has order p in the units, so p divides l - 1. Conversely an element
-- of order p (Cauchy) is a root of Phi_p, and n = 1 handles l = p.

namespace OMA.P117296

theorem fwd (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (n : ℤ)
    (h : (l : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i) : l = p ∨ l ≡ 1 [MOD p] := by
  have := Fact.mk hl
  set x : ZMod l := (n : ZMod l) with hx
  have hS : ∑ i ∈ Finset.range p, x ^ i = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h
    simpa [hx] using this
  by_cases h1 : x = 1
  · left
    rw [h1] at hS
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
    have hd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).1 hS
    exact (Nat.prime_dvd_prime_iff_eq hl hp).1 hd
  · right
    have hpow : x ^ p = 1 := by
      have := geom_sum_mul x p
      rw [hS, zero_mul] at this
      exact (sub_eq_zero.1 this.symm)
    have hord : orderOf x = p := by
      have := Fact.mk hp
      exact orderOf_eq_prime hpow h1
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hpow
      exact zero_ne_one hpow
    have hdvd : p ∣ l - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
    exact ((Nat.modEq_iff_dvd' hl.one_le).2 hdvd).symm

theorem bwd (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (h : l = p ∨ l ≡ 1 [MOD p]) :
    ∃ n : ℤ, (l : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i := by
  have := Fact.mk hl
  have := Fact.mk hp
  rcases h with h | h
  · refine ⟨1, ?_⟩
    simp [h]
  · have hdvd : p ∣ Fintype.card (ZMod l)ˣ := by
      rw [ZMod.card_units l]
      exact (Nat.modEq_iff_dvd' hl.one_le).1 h.symm
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hdvd
    refine ⟨((u : ZMod l).val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    set x : ZMod l := (u : ZMod l)
    have hpow : x ^ p = 1 := by
      have : u ^ p = 1 := hu ▸ pow_orderOf_eq_one u
      simpa [x] using congrArg (fun v : (ZMod l)ˣ => (v : ZMod l)) this
    have h1 : x ≠ 1 := by
      intro hx1
      have : u = 1 := Units.ext hx1
      rw [this, orderOf_one] at hu
      exact hp.one_lt.ne hu
    have hm := geom_sum_mul x p
    rw [hpow, sub_self] at hm
    rcases mul_eq_zero.1 hm with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) h1

end OMA.P117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p l hp hl
  exact ⟨fun ⟨n, h⟩ => OMA.P117296.fwd p l hp hl n h, OMA.P117296.bwd p l hp hl⟩
