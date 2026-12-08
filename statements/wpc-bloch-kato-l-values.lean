import Mathlib

/-!
# Bloch–Kato conjecture on special values of L-functions

Source: https://en.wikipedia.org/wiki/Special_values_of_L-functions
Credit: @theopavlove

For a motive `M` over a number field, the order of vanishing of its L-function at an integer
point `s` equals the rank of the corresponding Bloch–Kato Selmer group, minus the rank of the
group of global invariants, and the leading coefficient of the L-function at `s` is given by
periods, regulators and Tamagawa numbers (the Tamagawa number conjecture). The conjecture
generalizes the Birch and Swinnerton-Dyer conjecture; it is not the Bloch–Kato norm residue
conjecture, which Voevodsky and Rost proved. Both parts are stated below.

Mathlib has no motives, no L-functions of motives, no Selmer groups, and no periods,
regulators or Tamagawa numbers. `Motive F` therefore makes those objects explicit inputs, as
`LocalLanglandsModel` does for the local Langlands conjecture: the data carries the base number
field, the L-function with its order of vanishing and leading coefficient at each integer
point, the ranks of the Bloch–Kato Selmer group and of the global invariants, and the
arithmetic invariants the leading coefficient is compared with. The two equalities stated in
`main` are the content of the conjecture for that data.
-/

namespace OMA.S_wpc_bloch_kato_l_values

/-- A motive over the number field `F`, together with the quantities the Bloch–Kato conjecture
relates: its L-function, the order of vanishing and the leading Taylor coefficient of that
L-function at each integer point, the Bloch–Kato Selmer group and the global invariants, and
the period, regulator, Tamagawa numbers and torsion that the leading coefficient is made of. -/
structure Motive (F : Type) [Field F] [NumberField F] where
  /-- The L-function of the motive. -/
  L : ℂ → ℂ
  /-- The order of vanishing of `L` at the integer point `s`. -/
  vanishingOrder : ℤ → ℕ
  /-- The rank of the Bloch–Kato Selmer group at `s`. -/
  selmerRank : ℤ → ℕ
  /-- The rank of the group of global invariants at `s`. -/
  globalRank : ℤ → ℕ
  /-- The leading coefficient of the Taylor expansion of `L` at `s`. -/
  leadingCoefficient : ℤ → ℂ
  /-- The period of the motive, the determinant of the comparison isomorphism. -/
  period : ℂ
  /-- The regulator of the height pairing. -/
  regulator : ℝ
  /-- The product of the Tamagawa numbers. -/
  tamagawa : ℝ
  /-- The order of the torsion subgroup. -/
  torsion : ℕ

variable {F : Type} [Field F] [NumberField F]

/-- The order of vanishing of the L-function at `s` is the rank of the Bloch–Kato Selmer group
minus the rank of the group of global invariants. -/
def OrderFormula (M : Motive F) (s : ℤ) : Prop :=
  (M.selmerRank s : ℤ) - (M.globalRank s : ℤ) = (M.vanishingOrder s : ℤ)

/-- The leading coefficient of the L-function at `s` is the period times the regulator times
the Tamagawa numbers, divided by the order of the torsion subgroup. -/
def LeadingCoefficientFormula (M : Motive F) (s : ℤ) : Prop :=
  M.leadingCoefficient s =
    M.period * (M.regulator : ℂ) * (M.tamagawa : ℂ) / (M.torsion : ℂ)

/-- The Bloch–Kato conjecture on special values of L-functions: for every motive `M` over a
number field and every integer point `s`, the order of vanishing of `L(M, s)` is the rank of
the Bloch–Kato Selmer group modulo the global invariants, and the leading coefficient of
`L(M, s)` is the period times the regulator times the Tamagawa numbers divided by the torsion
(the Tamagawa number conjecture). -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F] (M : Motive F) (s : ℤ),
      OrderFormula M s ∧ LeadingCoefficientFormula M s := by
  sorry

end OMA.S_wpc_bloch_kato_l_values
