import Mathlib
/-! # How good are these probabilistic algorithms for the NP-hard problem gcd of sparse polynomials?
https://mathoverflow.net/questions/298698

Worst-case indistinguishability for any finite budget of prime-power tests: take M a common multiple of all the tested moduli. Even binomials of arbitrarily high degree with only a constant gcd can mimic an instance with a nonconstant gcd at every residue and exhibit a common root throughout the tests. -/
namespace OMA.S_mo_298698
open Polynomial

theorem main : ∀ (M d : ℕ), 2 ≤ M → 0 < d → ∃ f g h : Polynomial ℤ,
  f.natDegree = d ∧ g.natDegree = d ∧ h.natDegree = d ∧
  f.support.card ≤ 2 ∧ g.support.card ≤ 2 ∧ h.support.card ≤ 2 ∧
  f ∣ h ∧ (∀ u : Polynomial ℤ, u ∣ f → u ∣ g → u.natDegree = 0) ∧
  ∀ n : ℕ, 2 ≤ n → n ∣ M →
    g.map (Int.castRingHom (ZMod n)) = h.map (Int.castRingHom (ZMod n)) ∧
    f.eval₂ (Int.castRingHom (ZMod n)) 1 = 0 ∧ g.eval₂ (Int.castRingHom (ZMod n)) 1 = 0 := by sorry
end OMA.S_mo_298698
