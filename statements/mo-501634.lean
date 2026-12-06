import Mathlib

/-!
# Non-solvable closed subgroups of the first congruence subgroup of SL_2(F_p[[T]])

Source: https://mathoverflow.net/questions/501634

Let `p` be an odd prime and let `SL¹₂(𝔽_p[[T]])` be the kernel of the reduction homomorphism
`SL₂(𝔽_p[[T]]) → SL₂(𝔽_p)` given by evaluating formal power series at `T = 0`.
Question: If `G` is a closed (in the `T`-adic profinite topology) non-solvable subgroup of
`SL¹₂(𝔽_p[[T]])`, must `G` have finite index in `SL¹₂(𝔽_p[[T]])`?

Conventions:
* `SL1 p` is the kernel of `Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff`.
* Every closed subgroup of the pro-`p` group `SL1 p` is automatically pro-`p`, so the closedness
  condition is formalized via the `T`-adic congruence topology `IsTAdicClosed`.
* `main` states the affirmative answer to the question; a disproof refutes it.
-/

namespace OMA.S_mo_501634

/-- The first congruence subgroup `SL¹₂(𝔽_p[[T]]) = ker(SL₂(𝔽_p[[T]]) → SL₂(𝔽_p))`. -/
noncomputable abbrev SL1 (p : ℕ) :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (PowerSeries.constantCoeff (R := ZMod p))).ker

/-- Closedness in the `T`-adic (profinite congruence) topology on `SL¹₂(𝔽_p[[T]])`:
every element outside `S` is separated from `S` modulo some power `T^N`. -/
def IsTAdicClosed {p : ℕ} (S : Set (SL1 p)) : Prop :=
  ∀ M : SL1 p, M ∉ S → ∃ N : ℕ, ∀ A ∈ S, ∃ (i j : Fin 2) (k : ℕ), k < N ∧
    PowerSeries.coeff k (A.1.1 i j) ≠ PowerSeries.coeff k (M.1.1 i j)

/-- Affirmative answer to MathOverflow 501634: for every odd prime `p`, every closed non-solvable
subgroup of `SL¹₂(𝔽_p[[T]])` has finite index. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ G : Subgroup (SL1 p),
        IsTAdicClosed (G : Set (SL1 p)) →
        ¬ Group.IsSolvable G →
        G.index ≠ 0 := by
  sorry

end OMA.S_mo_501634
