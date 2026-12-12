import OMAStatements.S_mo_300694

-- Reduction mo-300694.R1 of Common primitive roots modulo several primes
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sun's sharper bound `g ^ 2 ≤ p * q` (conjunct 2, for `p < q` and `(p, q)` outside the 15
exceptional pairs) implies the weaker bound `g ^ 2 ≤ 4 * p * q + 1` (conjunct 1) for every
non-exceptional pair, because `p * q ≤ 4 * p * q + 1`. Both conjuncts are symmetric in `p` and
`q`, so the case `q < p` follows by swapping. What is left of conjunct 1 is the finite list of
exceptional pairs.

* `H1`: each of the 15 exceptional pairs has a common primitive root `g` with
  `g ^ 2 ≤ 4 * p * q + 1` (finite; the least witnesses are 5, 7, 7, 11, 17, 21, 5, 11, 29, 29,
  38, 38, 17, 19, 31, and `(2, 3)` is tight: `5 ^ 2 = 25 = 4 * 2 * 3 + 1`).
* `H2`: conjunct 2 verbatim, Sun's open core.
-/

open OMA.S_mo_300694

namespace OMA.R_mo_300694_R1

def H1 : Prop := ∀ p q : ℕ, (p, q) ∈ OMA.S_mo_300694.exceptions →
  ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4 * p * q + 1 ∧
    OMA.S_mo_300694.IsPrimRoot g p ∧ OMA.S_mo_300694.IsPrimRoot g q

def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → (p, q) ∉ OMA.S_mo_300694.exceptions →
  ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ p * q ∧
    OMA.S_mo_300694.IsPrimRoot g p ∧ OMA.S_mo_300694.IsPrimRoot g q

/-- Conjunct 1 for an ordered pair `p < q`: the exceptional pairs come from `H1`, every other
pair from `H2`, since `p * q ≤ 4 * p * q + 1`. -/
theorem ordered (h1 : H1) (h2 : H2) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4 * p * q + 1 ∧ IsPrimRoot g p ∧ IsPrimRoot g q := by
  by_cases hex : (p, q) ∈ exceptions
  · exact h1 p q hex
  · obtain ⟨g, hg0, hg, hgp, hgq⟩ := h2 p q hp hq hpq hex
    refine ⟨g, hg0, ?_, hgp, hgq⟩
    have : p * q ≤ 4 * p * q + 1 := by nlinarith [Nat.zero_le (p * q)]
    exact le_trans hg this

theorem main : H1 → H2 → type_of% @OMA.S_mo_300694.main := by
  intro h1 h2
  refine ⟨fun p q hp hq hne => ?_, h2⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ordered h1 h2 p q hp hq h
  · obtain ⟨g, hg0, hg, hgq, hgp⟩ := ordered h1 h2 q p hq hp h
    refine ⟨g, hg0, ?_, hgp, hgq⟩
    rw [show 4 * p * q = 4 * q * p by ring]
    exact hg

end OMA.R_mo_300694_R1
