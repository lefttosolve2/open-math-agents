import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1.R1 of step R1.H2.R3.H1

/-!
# Exact 2-Torsion Discriminant Factorization, Even Field Degree, and `j`-Invariant Split for Weak BSD (`R1.H2.R3.H1`)

Reduces `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1` (triviality of infinitely
2-divisible 2-torsion elements of `Ш(E/K)` for elliptic curves with full `K`-rational 2-torsion
over number fields containing `√(-1)`) cleanly to two `j`-invariant regimes, each enriched with
unconditionally proved arithmetic invariants:
- `H1`: Special CM `j`-invariants (`E.j = 0 ∨ E.j = 1728`).
- `H2`: Generic `j`-invariants (`E.j ≠ 0 ∧ E.j ≠ 1728`).

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. **Exact Weierstrass Coefficient Recovery (`b2_b4_b6_of_split`)**: evaluating the 2-torsion
   polynomial identity at `x = 0, 1, -1` over `CharZero K` recovers
   `E.b₂ = -4 * (e₁ + e₂ + e₃)`, `E.b₄ = 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)`, and
   `E.b₆ = -4 * e₁ * e₂ * e₃`.
2. **Exact Discriminant Factorization (`discriminant_eq_sixteen_mul_sq`)**: using the Weierstrass
   `b₈` identity `4 * E.b₈ = E.b₂ * E.b₆ - E.b₄ ^ 2` and `E.Δ`, proves
   `E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2`.
3. **Pairwise-Distinct 2-Torsion Roots (`roots_pairwise_distinct`)**: from `[E.IsElliptic]`
   (`E.Δ ≠ 0`), proves `e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃`.
4. **Even Number-Field Degree (`even_finrank_of_sqrt_neg_one`)**: from `∃ i : K, i ^ 2 = -1`,
   constructs the quadratic subfield `ℚ(i) ⊆ K` of degree 2 over `ℚ` and applies the tower law
   to prove `Even (Module.finrank ℚ K)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

/-- H1: Special CM `j`-invariant regime (`E.j = 0 ∨ E.j = 1728`) of `weakBSD.R1.H2.R3.H1`,
enriched with pairwise-distinct 2-torsion roots, exact discriminant factorization, and
`Even (Module.finrank ℚ K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Even (Module.finrank ℚ K) →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 ∧
      ∀ x : K,
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    (E.j = 0 ∨ E.j = 1728) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

/-- H2: Generic `j`-invariant regime (`E.j ≠ 0 ∧ E.j ≠ 1728`) of `weakBSD.R1.H2.R3.H1`,
enriched with pairwise-distinct 2-torsion roots, exact discriminant factorization, and
`Even (Module.finrank ℚ K)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Even (Module.finrank ℚ K) →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 ∧
      ∀ x : K,
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    (E.j ≠ 0 ∧ E.j ≠ 1728) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

section Helpers

private lemma b2_b4_b6_of_split {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) {e₁ e₂ e₃ : K}
    (hsplit : ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    E.b₂ = -4 * (e₁ + e₂ + e₃) ∧
    E.b₄ = 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) ∧
    E.b₆ = -4 * e₁ * e₂ * e₃ := by
  have h0 := hsplit 0
  have h1 := hsplit 1
  have hm1 := hsplit (-1)
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h4ne : (4 : K) ≠ 0 := by norm_num
  have hb6 : E.b₆ = -4 * e₁ * e₂ * e₃ := by
    linear_combination h0
  have hb2 : E.b₂ = -4 * (e₁ + e₂ + e₃) := by
    have hsum : 2 * E.b₂ + 2 * E.b₆ = -8 * (e₁ + e₂ + e₃) - 8 * e₁ * e₂ * e₃ := by
      linear_combination h1 + hm1
    have hmul : 2 * (E.b₂ - -4 * (e₁ + e₂ + e₃)) = 0 := by
      linear_combination hsum - 2 * hb6
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2ne)
  have hb4 : E.b₄ = 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
    have hdiff : 4 * E.b₄ = 8 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
      linear_combination h1 - hm1
    have hmul : 4 * (E.b₄ - 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) = 0 := by
      linear_combination hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4ne)
  exact ⟨hb2, hb4, hb6⟩

private lemma discriminant_eq_sixteen_mul_sq {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) {e₁ e₂ e₃ : K}
    (hsplit : ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 := by
  obtain ⟨hb2, hb4, hb6⟩ := b2_b4_b6_of_split E hsplit
  have h4b8 : 4 * E.b₈ = E.b₂ * E.b₆ - E.b₄ ^ 2 := by
    simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hΔ : E.Δ = -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 + 9 * E.b₂ * E.b₄ * E.b₆ := by
    simp only [WeierstrassCurve.Δ]
  have h4ne : (4 : K) ≠ 0 := by norm_num
  have h4Δ : 4 * E.Δ = 4 * (16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2) := by
    calc 4 * E.Δ
        = -E.b₂ ^ 2 * (4 * E.b₈) - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 + 36 * E.b₂ * E.b₄ * E.b₆ := by
          rw [hΔ]; ring
      _ = -E.b₂ ^ 2 * (E.b₂ * E.b₆ - E.b₄ ^ 2) - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 +
            36 * E.b₂ * E.b₄ * E.b₆ := by rw [h4b8]
      _ = 4 * (16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2) := by
          rw [hb2, hb4, hb6]; ring
  exact mul_left_cancel₀ h4ne h4Δ

private lemma roots_pairwise_distinct {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] {e₁ e₂ e₃ : K}
    (hΔ : E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  have hΔne : E.Δ ≠ 0 := E.Δ'.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; simp at hΔ; exact hΔne hΔ
  · intro h; subst h; simp at hΔ; exact hΔne hΔ
  · intro h; subst h; simp at hΔ; exact hΔne hΔ

private lemma even_finrank_of_sqrt_neg_one {K : Type} [Field K] [NumberField K]
    {i : K} (hi : i ^ 2 = -1) :
    Even (Module.finrank ℚ K) := by
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ {i}
  have hmin : minpoly ℚ i = Polynomial.X ^ 2 + 1 := by
    have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
        compute_degree!
      refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro q hq
      have heval : q ^ 2 + 1 = 0 := by
        have := Polynomial.mem_roots (by intro h; have := congrArg Polynomial.natDegree h; simp [hdeg] at this) |>.mp hq
        simpa [Polynomial.IsRoot] using this
      nlinarith [sq_nonneg q]
    have hmon : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).Monic := by
      monicity!
    have haeval : Polynomial.aeval i (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = 0 := by
      simp [hi]
    exact (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  have hfinL : Module.finrank ℚ L = 2 := by
    have hint : IsIntegral ℚ i := ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [hi]⟩
    rw [IntermediateField.adjoin.finrank hint, hmin]
    compute_degree!
  have hmul : Module.finrank ℚ L * Module.finrank L K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ L K
  rw [hfinL] at hmul
  exact ⟨Module.finrank L K, by omega⟩

end Helpers

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1 := by
  intro h1 h2 K _ _ _ E _ hi hsplit x hx2 hdiv
  obtain ⟨i, hi_sq⟩ := hi
  have heven : Even (Module.finrank ℚ K) := even_finrank_of_sqrt_neg_one hi_sq
  obtain ⟨e₁, e₂, e₃, he⟩ := hsplit
  have hΔ := discriminant_eq_sixteen_mul_sq E he
  obtain ⟨h12, h13, h23⟩ := roots_pairwise_distinct E hΔ
  have hrich : ∃ e₁ e₂ e₃ : K, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 ∧
      ∀ x : K,
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃) :=
    ⟨e₁, e₂, e₃, h12, h13, h23, hΔ, he⟩
  by_cases hj : E.j = 0 ∨ E.j = 1728
  · exact h1 K E heven ⟨i, hi_sq⟩ hrich hj x hx2 hdiv
  · push Not at hj
    exact h2 K E heven ⟨i, hi_sq⟩ hrich hj x hx2 hdiv

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1
