import Mathlib

/-!
# Integral Basis of Weight 24 Level One Modular Forms in Terms of Q and R

Source: https://mathoverflow.net/questions/491434
Credit: @pankajarm

Consider the `ℤ`-lattice `L` consisting of all modular forms `f = ∑_{n ≥ 0} a_n q^n` of weight `24`
and level `1` (for `SL(2, ℤ)`) such that `a_n ∈ ℤ` for all `n ≥ 1` (with no integrality condition
imposed on the constant term `a_0`). The source asks for a `ℤ`-basis of `L` expressed explicitly
in terms of Ramanujan's modular forms `Q = E₄` and `R = E₆`.

What is stated:
Let `Q = EisensteinSeries.E₄` and `R = EisensteinSeries.E₆`, and form the three weight-24 modular
forms `Q6 = Q^6`, `Q3R2 = Q^3 R^2`, and `R4 = R^4` in `ModularForm 𝒮ℒ 24`. Writing
`Δ = (Q^3 - R^2) / 1728`, we define the three explicit weight-24 forms in terms of `Q` and `R`:
* `b1 = (103 / 64696320) Q^6 + (37 / 6469632) Q^3 R^2 + (29 / 90574848) R^4`
  (equivalently `(1 / 131040) (Q^6 - 1440 Q^3 Δ + 125280 Δ^2)`),
* `b2 = (1 / 1728) (Q^6 - Q^3 R^2)` (equivalently `Q^3 Δ`),
* `b3 = (1 / 2985984) (Q^6 - 2 Q^3 R^2 + R^4)` (equivalently `Δ^2`).

`main` states that `b1, b2, b3` belong to the lattice `InLattice` (all positive-index Fourier
coefficients are integers) and form a `ℤ`-basis of it: every `f ∈ ModularForm 𝒮ℒ 24` with
`InLattice f` can be written uniquely as a `ℤ`-linear combination of `b1, b2, b3`.
-/

namespace OMA.S_mo_491434

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

/-- `Q^6 = E₄^6` as a level-1 modular form of weight 24. -/
noncomputable def Q6 : ModularForm 𝒮ℒ 24 :=
  ModularForm.mcast (by decide) (E₄.pow 6)

/-- `Q^3 R^2 = E₄^3 E₆^2` as a level-1 modular form of weight 24. -/
noncomputable def Q3R2 : ModularForm 𝒮ℒ 24 :=
  ModularForm.mcast (by decide) ((E₄.pow 3).mul (E₆.pow 2))

/-- `R^4 = E₆^4` as a level-1 modular form of weight 24. -/
noncomputable def R4 : ModularForm 𝒮ℒ 24 :=
  ModularForm.mcast (by decide) (E₆.pow 4)

/-- First basis element `(1 / 131040) (Q^6 - 1440 Q^3 Δ + 125280 Δ^2)` in terms of `Q` and `R`. -/
noncomputable def b1 : ModularForm 𝒮ℒ 24 :=
  (103 / 64696320 : ℂ) • Q6 + (37 / 6469632 : ℂ) • Q3R2 + (29 / 90574848 : ℂ) • R4

/-- Second basis element `Q^3 Δ = (Q^6 - Q^3 R^2) / 1728` in terms of `Q` and `R`. -/
noncomputable def b2 : ModularForm 𝒮ℒ 24 :=
  (1 / 1728 : ℂ) • (Q6 - Q3R2)

/-- Third basis element `Δ^2 = (Q^6 - 2 Q^3 R^2 + R^4) / 1728^2` in terms of `Q` and `R`. -/
noncomputable def b3 : ModularForm 𝒮ℒ 24 :=
  (1 / 2985984 : ℂ) • (Q6 - (2 : ℂ) • Q3R2 + R4)

/-- Membership in the lattice of weight-24 level-1 modular forms whose positive-index
q-expansion coefficients are all integers. -/
def InLattice (f : ModularForm 𝒮ℒ 24) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, (qExpansion 1 f).coeff n = (k : ℂ)

/-- The forms `b1, b2, b3` (expressed explicitly in terms of Ramanujan's `Q = E₄` and `R = E₆`)
form a `ℤ`-basis of the lattice of weight-24 level-1 modular forms with integer `q^n` coefficients
for all `n ≥ 1`. -/
theorem main :
    (InLattice b1 ∧ InLattice b2 ∧ InLattice b3) ∧
    (∀ f : ModularForm 𝒮ℒ 24, InLattice f →
      ∃! c : Fin 3 → ℤ, f = (c 0 : ℂ) • b1 + (c 1 : ℂ) • b2 + (c 2 : ℂ) • b3) := by
  sorry

end OMA.S_mo_491434
