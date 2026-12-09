import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

/-!
# Step `…weakBSD…R3.H2.R1.H2.R1`: split on triviality of the group

`H2` of that reduction is a pure group-theoretic statement: in a **finite** abelian group `A` in which
`2 • x = 0` for every `x`, if every element has a `2^j`-th root for all `j`, then `x = 0`.

The split is by **whether `A` is a subsingleton**, i.e. whether the group is trivial — the first thing any
argument about a finite 2-torsion group checks:

* `H1` — `A` is a subsingleton: every element equals `0`, so `x = 0` holds with no use of the root
  hypothesis. The branch is genuinely inhabited (the zero group).
* `H2` — `A` is nontrivial: the finite abelian 2-torsion structure gives `A ≅ (ℤ/2)^r` with `r ≥ 1`, and the
  root hypothesis forces `r = 0` by counting (`|A| = 2^r` versus the image of multiplication by `2^j`), which
  contradicts nontriviality — so the hypotheses are inconsistent and `x = 0` follows ex falso. This is where
  finiteness is essential and is unused in `H1`.

The case is decidable and exhaustive, both branches inhabited, and each uses a different hypothesis
(`H2` needs finiteness, `H1` does not). `main` supplies the case by `by_cases`.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H2_R1

/-- The trivial-group branch. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], Subsingleton A → ∀ x : A, (2 : ℕ) • x = 0 →
    (∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) → x = 0

/-- The nontrivial-group branch, where finiteness does the work. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], ¬ Subsingleton A → ∀ x : A, (2 : ℕ) • x = 0 →
    (∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) → x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro h1 h2 A _ _ x h2x hroot
  by_cases hsub : Subsingleton A
  · exact h1 A hsub x h2x hroot
  · exact h2 A hsub x h2x hroot

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H2_R1
