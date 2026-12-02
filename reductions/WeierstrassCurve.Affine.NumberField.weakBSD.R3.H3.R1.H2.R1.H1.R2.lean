import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Reduces the triviality of the `p`-torsion in the `p`-divisible part of `Sha(E/K)` for some
prime `p` into two standard finiteness steps:
- `H1`: existence of a prime `p` with finite `p`-torsion `Sha(E/K)[p]`.
- `H2`: upgrading finiteness of `Sha(E/K)[p]` to finiteness of the full `p`-primary subgroup
  `Sha(E/K)[p^∞]`.

Any nonzero `p`-divisible `p`-torsion element generates an infinite sequence of distinct
elements in `Sha(E/K)[p^∞]`, contradicting finiteness.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R2

private lemma subsingleton_divisible_of_finite_primary
    {A : Type*} [AddCommGroup A] {p : ℕ}
    (hfin : Finite {z : A // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}) :
    Subsingleton {x : A // p • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (p ^ j : ℕ) • y = x} := by
  haveI : Finite {z : A // ∃ k : ℕ, (p ^ k : ℕ) • z = 0} := hfin
  have hzero : ∀ x : A, p • x = 0 → (∀ j : ℕ, ∃ y : A, (p ^ j : ℕ) • y = x) → x = 0 := by
    intro x hx hdiv
    by_contra hne
    choose y hy using hdiv
    let f : ℕ → {z : A // ∃ k : ℕ, (p ^ k : ℕ) • z = 0} := fun j =>
      ⟨y j, j + 1, by rw [pow_succ', mul_smul, hy j, hx]⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hyij : y i = y j := congrArg Subtype.val hij
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hsub : (j - i - 1) + 1 + i = j := by omega
        have h0 : (p ^ j : ℕ) • y i = 0 := by
          rw [← hsub, pow_add, pow_succ, mul_smul, mul_smul, hy i, hx, smul_zero]
        rw [hyij, hy j] at h0
        exact hne h0
      · have hsub : (i - j - 1) + 1 + j = i := by omega
        have h0 : (p ^ i : ℕ) • y j = 0 := by
          rw [← hsub, pow_add, pow_succ, mul_smul, mul_smul, hy j, hx, smul_zero]
        rw [← hyij, hy i] at h0
        exact hne h0
    exact not_injective_infinite_finite f hinj
  refine ⟨fun a b => Subtype.ext ?_⟩
  rw [hzero a.1 a.2.1 a.2.2, hzero b.1 b.2.1 b.2.2]

/-- For every elliptic curve over a number field, there exists a prime `p` such that the
`p`-torsion subgroup `Sha(E/K)[p]` is finite. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ p : ℕ, p.«Prime» ∧ Finite {z : E.tateShafarevich // p • z = 0}

/-- Whenever `Sha(E/K)[p]` is finite for a prime `p`, the full `p`-primary component
`Sha(E/K)[p^∞]` is finite. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p : ℕ),
    p.«Prime» → Finite {z : E.tateShafarevich // p • z = 0} →
    Finite {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨p, hp, hfin1⟩ := h1 K E
  exact ⟨p, hp, subsingleton_divisible_of_finite_primary (h2 K E p hp hfin1)⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R2
