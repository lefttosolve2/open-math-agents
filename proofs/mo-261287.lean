import OMAStatements.S_mo_261287
open OMA.S_mo_261287
open MeasureTheory
namespace OMAAux_S_mo_261287
open MeasureTheory
theorem main_aux : ∀ (m : ℕ → ℝ) (d : ℕ) (_ : 0 < d)
    (c roots weights : Fin d → ℝ),
    Function.Injective roots → (∀ i, 0 ≤ weights i) →
    (∀ i, roots i ^ d = ∑ j : Fin d, c j * roots i ^ (j : ℕ)) →
    (∀ k : ℕ, m (k + d) = ∑ j : Fin d, c j * m (k + (j : ℕ))) →
    (∀ j : Fin d, m (j : ℕ) = ∑ i : Fin d, weights i * roots i ^ (j : ℕ)) →
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ ∧
        (∫ x : ℝ, x ^ k ∂μ) = m k  := by
  intro m d hd c roots w _ hw hroot hrec hinit
  have hmom : ∀ k : ℕ, m k = ∑ i : Fin d, w i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < d
      · exact hinit ⟨k, hk⟩
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + d := ⟨k - d, by omega⟩
        rw [hrec n]
        have h1 : ∀ j : Fin d, m (n + (j : ℕ)) = ∑ i : Fin d, w i * roots i ^ (n + (j : ℕ)) :=
          fun j => ih _ (by have := j.2; omega)
        simp only [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, hroot i, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  set μ : Measure ℝ := ∑ i : Fin d, ENNReal.ofReal (w i) • Measure.dirac (roots i) with hμ
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    simp
  refine ⟨μ, hfin, fun k => ?_⟩
  have hint : ∀ i : Fin d, Integrable (fun x : ℝ => x ^ k) (ENNReal.ofReal (w i) • Measure.dirac (roots i)) :=
    fun i => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.2 fun i _ => hint i, ?_⟩
  rw [hμ, integral_finsetSum_measure (fun i _ => hint i), hmom k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
end OMAAux_S_mo_261287

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by exact @OMAAux_S_mo_261287.main_aux
