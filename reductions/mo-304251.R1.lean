import OMAStatements.S_mo_304251

-- Reduction mo-304251.R1 of Conjectural nonvanishing of some combinatorial sums (6j symbols)
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: the exceptional case does vanish, `racahSum 2 3 = 0` (the three terms are
`0, -8, 8`). The other direction is split by `k`: `H1` is `k = 2` (the sum is
`±(C(m+3,7) - 8 C(m+4,7) + C(m+5,7))`, a single polynomial in `m`) and `H2` is `k ≥ 3`.
A computer check finds no other zero for `k ≤ 11`, `m < 80`.
-/

namespace OMA.R_mo_304251_R1

open OMA.S_mo_304251

/-- `k = 2`: the sum vanishes only at `m = 3`. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → m ≠ 3 → racahSum 2 m ≠ 0

/-- `k ≥ 3`: the sum never vanishes. -/
def H2 : Prop := ∀ k m : ℕ, 3 ≤ k → k ≤ m → racahSum k m ≠ 0

lemma racah_two_three : racahSum 2 3 = 0 := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_mo_304251.main := by
  intro h1 h2 k m hk hkm
  constructor
  · intro h0
    by_contra hne
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · obtain rfl : k = 2 := by omega
      exact h1 m hkm (fun hm => hne ⟨rfl, hm⟩) h0
    · exact h2 k m hk3 hkm h0
  · rintro ⟨rfl, rfl⟩
    exact racah_two_three

end OMA.R_mo_304251_R1
