import FormalConjectures.OEIS.«358684»
import Mathlib.Tactic.ReduceModChar

/-! Single-factor Pocklington certificates (via q-th roots of unity d + 1 mod p) for F_7.
Each prime in the chain has a single prime factor q ∣ p - 1 with q^2 > p.
Original proof credited to @RhizomeSlopGenerator; modular powers by `reduce_mod_char`
as in pull request 111915 by @iansltx; the smallest factor is identified with `Nat.le_minFac`. -/

namespace OMA

theorem pock (p q d : ℕ) (hq : q.Prime)
    (h : 1 < p ∧ p < q * q ∧ Nat.gcd d p = 1 := by decide +kernel)
    (hpow : ((d : ZMod p) + 1) ^ q = 1 := by reduce_mod_char) :
    p.Prime := by
  obtain ⟨hp, hqq, hg⟩ := h
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm : ((d : ZMod r) + 1) ^ q = 1 := by
    simpa only [map_pow, map_add, map_natCast, map_one] using
      congrArg (ZMod.castHom hrp (ZMod r)) hpow
  have hne : (d : ZMod r) + 1 ≠ 1 := fun hb =>
    hr.not_dvd_one (hg ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff d r).mp (by simpa using hb)) hrp)
  have ho := orderOf_eq_prime hm hne ▸
    ZMod.orderOf_dvd_card_sub_one fun h0 => by rw [h0, zero_pow hq.ne_zero] at hm; exact zero_ne_one hm
  have hr2 := hr.two_le
  have hqr : q < r := by have := Nat.le_of_dvd (by omega) ho; omega
  have hsq : r * r ≤ p := by simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have := Nat.mul_lt_mul'' hqr hqr
  omega

end OMA

open OMA in
theorem OMA.solution : type_of% @OeisA358684.a_7 := by
  let n := Nat.fermatNumber 7
  have hp1 : Nat.Prime 59649589127497217 :=
    pock _ 116503103764643 55 (pock _ 18533742247 2235 (pock _ 1896229 478 (by norm_num)))
  have hp2 : Nat.Prime 5704689200685129054721 :=
    pock _ 733803839347 2500924644267550558591 (pock _ 55515497 1146 (by norm_num))
  have hmf : n.minFac = 59649589127497217 := by
    rw [show n = 59649589127497217 * 5704689200685129054721 by decide]
    exact (Nat.minFac_le_of_dvd hp1.two_le (dvd_mul_right _ _)).antisymm
      ((Nat.le_minFac.2 fun r hr d => (hr.dvd_mul.1 d).elim
        (fun h => ((Nat.prime_dvd_prime_iff_eq hr hp1).1 h).ge)
        fun h => ((Nat.prime_dvd_prime_iff_eq hr hp2).1 h) ▸ by decide).resolve_left (by decide))
  change 2 ^ 7 - Nat.log2 n.minFac = 73
  rw [hmf]
  decide
