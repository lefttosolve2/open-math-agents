import OMAStatements.S_mo_507083
import Mathlib

/-!
# Proof for `mo-507083`

Proves `OMA.S_mo_507083.main` by taking `F = ∏ j, (L j + t) + ∏ j, (L j - t)`.
On `t = 0` this doubles `∏ j, L j`, and on any hyperplane `L i ± t = 0` the corresponding
product vanishes, leaving the opposite product. Specializing via `eval₂Hom C ![1, 0, X]` into
`ℝ[X]` gives `2 * X^4 + 32 * X^2 = 2 * X^2 * (X^2 + 16)`, which cannot factor into four real
linear forms since degree `4` forces all `t`-coefficients nonzero and the only real root is `0`.
-/

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  dsimp only
  let x : MvPolynomial (Fin 3) ℝ := X 0
  let y : MvPolynomial (Fin 3) ℝ := X 1
  let t : MvPolynomial (Fin 3) ℝ := X 2
  let L : Fin 4 → MvPolynomial (Fin 3) ℝ := ![3 * x, 3 * y, 2 * (x + y), 2 * (x - y)]
  let F : MvPolynomial (Fin 3) ℝ := (∏ j : Fin 4, (L j + t)) + (∏ j : Fin 4, (L j - t))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a b
    have ht0 : eval ![a, b, 0] t = 0 := by simp [t]
    simp only [F, map_add, map_prod, map_sub, ht0, add_zero, sub_zero]
    rw [← two_mul]
  · intro z i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hp : eval z (∏ j : Fin 4, (L j + t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [L, x, y, t] using h)
      simp only [F, map_add, hp, zero_add, map_prod, L, x, y, t]
    · have hp : eval z (∏ j : Fin 4, (L j - t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [L, x, y, t] using h)
      simp only [F, map_add, hp, add_zero, map_prod, L, x, y, t]
  · rintro ⟨c, a, b, d, hF⟩
    let φ : MvPolynomial (Fin 3) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C ![1, 0, Polynomial.X]
    have hφx : φ x = 1 := by simp [φ, x]
    have hφy : φ y = 0 := by simp [φ, y]
    have hφt : φ t = Polynomial.X := by simp [φ, t]
    have hφC : ∀ r : ℝ, φ (C r) = Polynomial.C r := fun r => by simp [φ]
    have hφF : φ F = 2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 := by
      dsimp [F, L, x, y, t]
      rw [map_add, Fin.prod_univ_four, Fin.prod_univ_four]
      simp [φ]
      ring
    let q : Fin 4 → Polynomial ℝ := fun i => Polynomial.C (a i) + Polynomial.C (d i) * Polynomial.X
    have hφRHS :
        φ (C c * ∏ i : Fin 4, (C (a i) * x + C (b i) * y + C (d i) * t)) =
          Polynomial.C c * ∏ i : Fin 4, q i := by
      simp only [map_mul, map_prod, map_add, hφC, hφx, hφy, hφt, mul_one, mul_zero,
        add_zero, q]
    have hEq : 2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 = Polynomial.C c * ∏ i : Fin 4, q i := by
      rw [← hφF, hF, hφRHS]
    have hcoeff4 : (2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 : Polynomial ℝ).coeff 4 = 2 := by
      simp [Polynomial.coeff_X_pow]
    have hc : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero, zero_mul] at hEq
      have := congrArg (fun p : Polynomial ℝ => p.coeff 4) hEq
      rw [hcoeff4] at this
      norm_num at this
    have hdeg_lhs : 4 ≤ (2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 : Polynomial ℝ).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff4]; norm_num)
    have hdeg_q : ∀ j : Fin 4, (q j).natDegree ≤ 1 := fun j => by
      have h1 : (Polynomial.C (a j)).natDegree ≤ 1 := by simp
      have h2 : (Polynomial.C (d j) * Polynomial.X).natDegree ≤ 1 := by
        calc
          (Polynomial.C (d j) * Polynomial.X).natDegree
              ≤ (Polynomial.C (d j)).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    have hd : ∀ i : Fin 4, d i ≠ 0 := by
      intro i hdi
      have hi0 : (q i).natDegree = 0 := by simp [q, hdi]
      have hsum : ∑ j : Fin 4, (q j).natDegree ≤ 3 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => (q j).natDegree) (Finset.mem_univ i), hi0,
          zero_add]
        calc
          ∑ j ∈ Finset.univ.erase i, (q j).natDegree
              ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hdeg_q j
          _ = 3 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hdeg_rhs : (Polynomial.C c * ∏ j : Fin 4, q j).natDegree ≤ 3 := by
        calc
          (Polynomial.C c * ∏ j : Fin 4, q j).natDegree
              ≤ (Polynomial.C c).natDegree + (∏ j : Fin 4, q j).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 0 + ∑ j : Fin 4, (q j).natDegree :=
                Nat.add_le_add (by simp) (Polynomial.natDegree_prod_le Finset.univ q)
          _ ≤ 3 := by omega
      rw [hEq] at hdeg_lhs
      omega
    have ha : ∀ i : Fin 4, a i = 0 := by
      intro i
      let r : ℝ := -(a i) / d i
      have hqi : (q i).eval r = 0 := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, r]
        field_simp [hd i]
        ring
      have hrhs : (Polynomial.C c * ∏ j : Fin 4, q j).eval r = 0 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hqi, mul_zero]
      have hlhs : (2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 : Polynomial ℝ).eval r = 0 := by
        rw [hEq, hrhs]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X] at hlhs
      have hr2 : r ^ 2 ≤ 0 := by nlinarith [sq_nonneg r]
      have hr0 : r = 0 := by nlinarith [sq_nonneg r]
      dsimp [r] at hr0
      rw [neg_div, neg_eq_zero, div_eq_zero_iff] at hr0
      exact hr0.resolve_right (hd i)
    have hEq0 :
        (2 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 2 : Polynomial ℝ) =
          Polynomial.C (c * ∏ i : Fin 4, d i) * Polynomial.X ^ 4 := by
      rw [hEq]
      simp only [q, ha, map_zero, zero_add, Fin.prod_univ_four, map_mul]
      ring
    have hcoeff2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hEq0
    simp [Polynomial.coeff_X_pow] at hcoeff2
    rw [← map_prod, ← map_mul, Polynomial.coeff_C_mul_X_pow] at hcoeff2
    norm_num at hcoeff2
