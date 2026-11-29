import OMAStatements.S_oeis_a182049

-- Reduction oeis-a182049.R1 of A182049: numbers m such that m! does not contain every decimal digit.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: 41 is a term (41! = 33452526613163807108170062053440751665152000000000 has no digit 9).
-- What remains: m! contains all ten digits for every m > 41, split into a finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a182049_R1

/-- Finite range: for `41 < m < 10^4`, the decimal expansion of `m!` contains every digit. -/
def H1 : Prop :=
  ∀ m : ℕ, 41 < m → m < 10 ^ 4 → ∀ d < 10, d ∈ Nat.digits 10 (Nat.factorial m)

/-- Tail: for `m ≥ 10^4`, the decimal expansion of `m!` contains every digit. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 4 ≤ m → ∀ d < 10, d ∈ Nat.digits 10 (Nat.factorial m)

theorem factorial_41 :
    Nat.factorial 41 = 33452526613163807108170062053440751665152000000000 := by
  decide

theorem nine_not_mem : 9 ∉ Nat.digits 10 (Nat.factorial 41) := by
  rw [factorial_41]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182049.main := by
  intro h1 h2
  refine ⟨fun h => nine_not_mem (h 9 (by norm_num)), ?_⟩
  intro m hm
  by_contra hle
  have hlt : 41 < m := not_le.mp hle
  exact hm (if hs : m < 10 ^ 4 then h1 m hlt hs else h2 m (not_lt.mp hs))

end OMA.R_oeis_a182049_R1
