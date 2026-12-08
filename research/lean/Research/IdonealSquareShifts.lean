import Mathlib

/-! A candidate of the form `p² - 1` must have an entire family of prime shifts.
A prime factor below `p` would provide a nonzero square root of `1-p²`;
a factor equal to `p` would force the shift to be congruent to ±1. -/

/-! # Prime values forced by the quadratic residue test for p²−1 -/

namespace IdonealSquare

private theorem reduced_root {n q a : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hqa : ¬ q ∣ a) (hd : q ∣ n + a ^ 2) :
    ∃ b : ℕ, 0 < b ∧ 2 * b < q ∧ q ∣ n + b ^ 2 := by
  let r := a % q
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hqa (Nat.dvd_of_mod_eq_zero h))
  have hlt : r < q := Nat.mod_lt _ hq.pos
  have hm : a ≡ r [MOD q] := by simp [Nat.ModEq, r]
  have hdr : q ∣ n + r ^ 2 := (Nat.modEq_zero_iff_dvd).mp
    (((hm.pow 2).add_left n).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  by_cases hsmall : 2 * r < q
  · exact ⟨r, hr, hsmall, hdr⟩
  obtain ⟨k, hk⟩ := hqodd
  refine ⟨q - r, by omega, by omega, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hrz := (ZMod.natCast_eq_zero_iff _ _).mpr hdr
  push_cast [Nat.cast_sub hlt.le] at *
  simpa [ZMod.natCast_self, neg_sq] using hrz

theorem prime_at_coprime_shift {p a : ℕ} (hp : p.Prime)
    (ha : 1 < a) (ha1 : a + 1 < p) (ha2 : a ^ 2 ≤ 2 * p + 1)
    (haodd : Odd a) (hcop : a.Coprime (p^2 - 1))
    (hlocal : ∀ q b : ℕ, q.Prime → q < p → 0 < b → 2 * b < q → ¬ q ∣ p ^ 2 - 1 + b ^ 2) :
    (p ^ 2 - 1 + a ^ 2).Prime := by
  let n := p ^ 2 - 1
  have hn : n + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  let t := n + a ^ 2
  have ht : 1 < t := by dsimp [t]; nlinarith
  by_contra h
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqt : q ∣ t := Nat.minFac_dvd t
  have hle : q ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) h
  have hqp : q ≤ p := by dsimp [t] at hle; nlinarith
  have hqa : ¬ q ∣ a := by
    intro hqa
    have hqn : q ∣ n := (Nat.dvd_add_left (hqa.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp hqt
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqa hqn)
  have hodd : Odd q := by
    apply hq.odd_of_ne_two
    intro hq2
    have hpodd := hp.odd_of_ne_two (by omega)
    have hp2 : Odd (p ^ 2) := hpodd.pow
    have ha2' : Odd (a ^ 2) := haodd.pow
    have he : Even t := even_iff_two_dvd.mpr (hq2 ▸ hqt)
    obtain ⟨_, h1⟩ := hp2
    obtain ⟨_, h2⟩ := ha2'
    obtain ⟨_, h3⟩ := he
    dsimp [t] at h3
    omega
  obtain ⟨b, hb, hbq, hd⟩ := reduced_root hq hodd hqa hqt
  by_cases hlt : q < p
  · exact hlocal q b hq hlt hb hbq hd
  have heq : q = p := by omega
  have hmod : (a : ZMod p)^2 = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (heq ▸ hqt : p ∣ t)
    dsimp [t, n] at hz
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)] at hz
    simp at hz
    linear_combination hz
  let : Fact p.Prime := ⟨hp⟩
  rcases sq_eq_one_iff.mp hmod with h1 | hneg
  · have hc := (ZMod.natCast_eq_natCast_iff a 1 p).mp (by simpa using h1)
    change a % p = 1 % p at hc
    rw [Nat.mod_eq_of_lt (by omega : a < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hc
    omega
  · have hz : ((a + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [hneg]; simp
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (Nat.le_of_dvd (by omega) hd).not_gt ha1

end IdonealSquare

#print axioms IdonealSquare.prime_at_coprime_shift
