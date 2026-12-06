import OMAStatements.S_mo_251068
import Mathlib

/-!
# Proof of mo-251068

Proves the partition multiplicity expansion for all `n, d : ℕ` by expanding
the finite product of truncated binomial factors via `Fintype.prod_sum`,
multiplying monomials via `MvPolynomial.monomial_mul`, and extracting the
`degree n d` coefficient.
-/

namespace OMA.P_mo_251068

open OMA.S_mo_251068

private lemma degree_zero : degree 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [degree]

private lemma degree_add (a₁ b₁ a₂ b₂ : ℕ) :
    degree a₁ b₁ + degree a₂ b₂ = degree (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp [degree]

private lemma sum_degree {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    ∑ j ∈ s, degree (a j) (b j) = degree (∑ j ∈ s, a j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degree_zero]
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, ih, degree_add, Finset.sum_insert hx, Finset.sum_insert hx]

private lemma degree_eq_iff {a₁ b₁ a₂ b₂ : ℕ} :
    degree a₁ b₁ = degree a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [degree] using DFunLike.congr_fun h 0
    · simpa [degree] using DFunLike.congr_fun h 1
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma prod_monomial_fin {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (e : ι → (σ →₀ ℕ)) (c : ι → R) :
    ∏ j ∈ s, MvPolynomial.monomial (e j) (c j) =
      MvPolynomial.monomial (∑ j ∈ s, e j) (∏ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, ih, MvPolynomial.monomial_mul,
        Finset.sum_insert hx, Finset.prod_insert hx]

theorem main_proof : ∀ n d : ℕ,
    MvPolynomial.coeff (degree n d) (∏ j : Fin (d + 1), factor n j) =
      ∑ multiplicity ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (n + 1))).filter
        (fun m => (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
          (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d),
        ∏ j, weight (multiplicity j) := by
  intro n d
  simp only [factor]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_monomial_fin, sum_degree, MvPolynomial.coeff_monomial]
  by_cases h : (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
      (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d
  · rw [if_pos h, if_pos (degree_eq_iff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (degree_eq_iff.mp h'))]

end OMA.P_mo_251068

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := OMA.P_mo_251068.main_proof
