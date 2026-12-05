import OMAStatements.S_mo_165165

/-!
# Proof of OMA.S_mo_165165.main

For `d = 2`, `k = 1`, and `a = ![0, 1]`:
- `h 0` is homogeneous of degree `0` and vanishes at `(1, 0)`, so `h 0 = 0`.
- `h 1` is homogeneous of degree `2`, so `h 1 = α X₀² + β X₀ X₁ + γ X₁²`.
  Vanishing of its Laplacian forces `2 α + 2 γ = 0`, and `h 1 (1, 0) = 1` forces `α = 1`, hence `γ = -1`.
- Evaluating `(X₀² + X₁²) * h 0 + h 1 = ∑ p ∈ q, p²` at `(0, 1)` yields `-1 ≥ 0`, contradiction.
-/

namespace OMA.P_mo_165165

open MvPolynomial

private lemma finsupp_fin2_eq {d : Fin 2 →₀ ℕ} :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private lemma weight_fin2 (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) d = d 0 + d 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private lemma hom0_eq_C {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  ext d
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdeg : Finsupp.weight (1 : Fin 2 → ℕ) d ≠ 0 := by
      rw [weight_fin2]
      intro h0
      apply hd
      ext i
      fin_cases i <;> simp <;> omega
    have hcoeff : p.coeff d = 0 := by
      by_contra hne
      exact hdeg (hp hne)
    rw [hcoeff, coeff_C, if_neg (Ne.symm hd)]

private lemma hom2_decomp {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2) :
    ∃ α β γ : ℝ,
      p = C α * X 0 ^ 2 + C β * X 0 * X 1 + C γ * X 1 ^ 2 := by
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨p.coeff d20, p.coeff d11, p.coeff d02, ?_⟩
  ext d
  have h20 : C (p.coeff d20) * X 0 ^ 2 = monomial d20 (p.coeff d20) := by
    simp [d20, X, pow_two, monomial_mul, C_mul_monomial, ← Finsupp.single_add]
  have h11 : C (p.coeff d11) * X 0 * X 1 = monomial d11 (p.coeff d11) := by
    rw [mul_assoc]
    simp [d11, X, monomial_mul, C_mul_monomial]
  have h02 : C (p.coeff d02) * X 1 ^ 2 = monomial d02 (p.coeff d02) := by
    simp [d02, X, pow_two, monomial_mul, C_mul_monomial, ← Finsupp.single_add]
  rw [h20, h11, h02, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
  by_cases hsum : d 0 + d 1 = 2
  · have hd_cases : d = d20 ∨ d = d11 ∨ d = d02 := by
      have h0 : d 0 ≤ 2 := by omega
      interval_cases h : d 0
      · right; right; rw [finsupp_fin2_eq (d := d), h]; simp [d02, show d 1 = 2 by omega]
      · right; left; rw [finsupp_fin2_eq (d := d), h]; simp [d11, show d 1 = 1 by omega]
      · left; rw [finsupp_fin2_eq (d := d), h]; simp [d20, show d 1 = 0 by omega]
    rcases hd_cases with rfl | rfl | rfl <;>
      simp [d20, d11, d02, Finsupp.ext_iff, Fin.forall_fin_two]
  · have hcoeff : p.coeff d = 0 := by
      by_contra hne
      apply hsum
      rw [← weight_fin2 d]
      exact hp hne
    have hne20 : d20 ≠ d := by
      intro h; subst h; simp [d20] at hsum
    have hne11 : d11 ≠ d := by
      intro h; subst h; simp [d11] at hsum
    have hne02 : d02 ≠ d := by
      intro h; subst h; simp [d02] at hsum
    simp [hcoeff, hne20, hne11, hne02]

end OMA.P_mo_165165

theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  let a : Fin 2 → ℝ := ![0, 1]
  have ha : ∀ i : Fin 2, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  rcases H 2 1 (by norm_num) a ha with ⟨h, q, hhom, hlap, heval, hsos⟩
  have hh0_hom : (h 0).IsHomogeneous 0 := by simpa using hhom 0
  have hh1_hom : (h 1).IsHomogeneous 2 := by simpa using hhom 1
  have hh0 : h 0 = 0 := by
    rw [OMA.P_mo_165165.hom0_eq_C hh0_hom]
    have he0 : MvPolynomial.eval (Pi.single ⟨0, by norm_num⟩ (1 : ℝ)) (h 0) = 0 := by
      simpa [a] using heval 0
    rw [OMA.P_mo_165165.hom0_eq_C hh0_hom, MvPolynomial.eval_C] at he0
    rw [he0, map_zero]
  rcases OMA.P_mo_165165.hom2_decomp hh1_hom with ⟨α, β, γ, hh1⟩
  have he1 : α = 1 := by
    have h1 := heval 1
    simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [hh1] at h1
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
    exact h1
  have hlap1 : 2 * α + 2 * γ = 0 := by
    have hl := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) (hlap 1)
    rw [hh1] at hl
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_zero, Derivation.leibniz] at hl
    simp at hl
    have htwo : (2 : MvPolynomial (Fin 2) ℝ) = 1 + 1 := by norm_num
    have h2 : MvPolynomial.constantCoeff (2 : MvPolynomial (Fin 2) ℝ) = 2 := by
      rw [htwo, map_add, map_one]
      norm_num
    rw [h2] at hl
    linarith
  have hγ : γ = -1 := by linarith
  have hsos_eval := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)) hsos
  have hlhs :
      MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
          (∑ i : Fin 2, (∑ j : Fin 2, MvPolynomial.X j ^ 2) ^ (1 - i.val) * h i) =
        -1 := by
    simp only [Fin.sum_univ_two, Fin.isValue, hh0, mul_zero, zero_add, hh1]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X, hγ]
  have hrhs :
      0 ≤ MvPolynomial.eval (![0, 1] : Fin 2 → ℝ) (q.map fun p => p ^ 2).sum := by
    rw [map_list_sum, List.map_map]
    refine List.sum_nonneg ?_
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨p, _, rfl⟩
    simp [sq_nonneg]
  linarith
