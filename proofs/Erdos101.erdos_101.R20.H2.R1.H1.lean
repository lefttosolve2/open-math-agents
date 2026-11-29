import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1

namespace OMA.S101sq

open EuclideanGeometry
open scoped Classical Finset

/-- Each of the six monomials `1, x, y, x², x y, y²` has total degree at most `2`. -/
lemma mono_deg (j : Fin 6) :
    ((![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
      Fin 6 → MvPolynomial (Fin 2) ℝ) j).totalDegree ≤ 2 := by
  fin_cases j
  · simp
  · simp
  · simp
  · change (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  · change (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · change (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

/-- Evaluation of a linear combination of the six monomials. -/
lemma eval_comb (a : Fin 6 → ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (∑ j : Fin 6, MvPolynomial.C (a j) *
      (![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
        Fin 6 → MvPolynomial (Fin 2) ℝ) j) =
      a 0 + a 1 * x 0 + a 2 * x 1 + a 3 * x 0 ^ 2 + a 4 * (x 0 * x 1) + a 5 * x 1 ^ 2 := by
  simp [Fin.sum_univ_six]

/-- The combination has total degree at most `2`. -/
lemma comb_deg (a : Fin 6 → ℝ) :
    (∑ j : Fin 6, MvPolynomial.C (a j) *
      (![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
        Fin 6 → MvPolynomial (Fin 2) ℝ) j).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact mono_deg j

/-- A quadratic function vanishing identically has all six coefficients zero. -/
lemma coeffs_zero (a : Fin 6 → ℝ)
    (h : ∀ x y : ℝ,
      a 0 + a 1 * x + a 2 * y + a 3 * x ^ 2 + a 4 * (x * y) + a 5 * y ^ 2 = 0) : a = 0 := by
  have h00 := h 0 0
  have h10 := h 1 0
  have hm10 := h (-1) 0
  have h01 := h 0 1
  have h0m1 := h 0 (-1)
  have h11 := h 1 1
  norm_num at h00 h10 hm10 h01 h0m1 h11
  have e0 : a 0 = 0 := by linarith
  have e1 : a 1 = 0 := by linarith
  have e2 : a 2 = 0 := by linarith
  have e3 : a 3 = 0 := by linarith
  have e4 : a 4 = 0 := by linarith
  have e5 : a 5 = 0 := by linarith
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

/-- Bezout conic exclusion: a nonzero polynomial of total degree at most `2` vanishing on `T`
leaves room for at most two four-point lines of `T`. -/
lemma card_le_two {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hlines : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 2)
    (hvan : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) P = 0) : A.card ≤ 2 := by
  have hcard := OMA.R_Erdos101_erdos_101_R20_H2_R1.four_lines_le_deg_of_deg_le_three
    hlines hP (by norm_num : 2 ≤ 3) hd
  rwa [Finset.filter_true_of_mem (fun L _ p hp _ => hvan p hp)] at hcard

end OMA.S101sq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R1.H1 := by
  refine ⟨fun j p => MvPolynomial.eval (fun i => p i)
    ((![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
      Fin 6 → MvPolynomial (Fin 2) ℝ) j), ?_, ?_⟩
  · intro T j L _
    exact ⟨_, OMA.S101sq.mono_deg j, fun p _ _ => rfl⟩
  · intro T A hA hlines a ha
    by_contra hne
    have hvan : ∀ p ∈ T, MvPolynomial.eval (fun i => p i)
        (∑ j : Fin 6, MvPolynomial.C (a j) *
          (![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
            MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
            Fin 6 → MvPolynomial (Fin 2) ℝ) j) = 0 := by
      intro p hp
      rw [map_sum]
      simpa only [map_mul, MvPolynomial.eval_C] using ha p hp
    have hPne : (∑ j : Fin 6, MvPolynomial.C (a j) *
          (![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
            MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] :
            Fin 6 → MvPolynomial (Fin 2) ℝ) j) ≠ 0 := by
      intro h0
      apply hne
      apply OMA.S101sq.coeffs_zero
      intro x y
      have he := OMA.S101sq.eval_comb a ![x, y]
      rw [h0, map_zero] at he
      simpa using he.symm
    have hcard := OMA.S101sq.card_le_two hlines hPne (OMA.S101sq.comb_deg a) hvan
    omega
