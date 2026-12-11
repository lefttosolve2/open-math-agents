import OMAStatements.S_mo_332336

-- Reduction mo-332336.R1 of Padé Approximants of Power Series with Natural Boundaries
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_332336_R1

open Filter Polynomial OMA.S_mo_332336

/-- A binary series with a natural boundary satisfies no eventual normalized linear recurrence. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, HasNaturalBoundary c →
    ∀ Q : ℂ[X], Q.coeff 0 = 1 → ∀ m : ℕ, ∃ k > m,
      (∑ j ∈ Finset.range (k + 1), Q.coeff j * coefficient c (k - j)) ≠ 0

/-- The finite denominator problem for binary sequences without a linear recurrence. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ Q : ℂ[X], Q.coeff 0 = 1 → ∀ m : ℕ, ∃ k > m,
      (∑ j ∈ Finset.range (k + 1), Q.coeff j * coefficient c (k - j)) ≠ 0) →
    ∀ N : ℕ, ∃ (m n : ℕ) (Q : ℂ[X]),
      N ≤ m ∧ N ≤ Q.natDegree ∧ Q.natDegree ≤ n ∧ Q.coeff 0 = 1 ∧
      IsCoprime (∑ k ∈ Finset.range (m + 1),
        monomial k (∑ j ∈ Finset.range (k + 1), Q.coeff j * coefficient c (k - j))) Q ∧
      (∀ k, m < k → k ≤ m + n →
        (∑ j ∈ Finset.range (k + 1), Q.coeff j * coefficient c (k - j)) = 0) ∧
      ∀ s : ℂ, ‖s‖ ≤ (N : ℝ) → Q.eval s = 0 → Q.derivative.eval s ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_332336.main := by
  classical
  intro h1 h2 c hc
  choose m n Q hQ using h2 c (h1 c hc)
  let a (i k : ℕ) := ∑ j ∈ Finset.range (k + 1), (Q i).coeff j * coefficient c (k - j)
  let P (i : ℕ) : ℂ[X] := ∑ k ∈ Finset.range (m i + 1), monomial k (a i k)
  have hm (i : ℕ) : i ≤ m i := (hQ i).1
  have hd (i : ℕ) : i ≤ (Q i).natDegree := (hQ i).2.1
  have hdn (i : ℕ) : (Q i).natDegree ≤ n i := (hQ i).2.2.1
  refine ⟨m, n, P, Q, tendsto_atTop.2 ?_, tendsto_atTop.2 ?_, tendsto_atTop.2 ?_, ?_, ?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (hm i)
  · intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans ((hd i).trans (hdn i))
  · intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (hd i)
  · intro i
    obtain ⟨_, _, hdeg, hconst, hcop, hrec, _⟩ := hQ i
    refine ⟨?_, hdeg, hconst, hcop, ?_⟩
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro k hk
      simpa [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range, not_lt.mpr (Nat.succ_le_of_lt hk)]
    · intro k hk
      change (P i).coeff k = a i k
      by_cases hkm : k ≤ m i
      · simp [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
          Finset.mem_range, Nat.lt_succ_of_le hkm]
      · have hlt : m i < k := Nat.lt_of_not_ge hkm
        have hz : a i k = 0 := hrec k hlt hk
        simpa [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
          Finset.mem_range, not_lt.mpr (Nat.succ_le_of_lt hlt)] using hz.symm
  · intro ξ ε hξ _
    obtain ⟨N, hN⟩ := exists_nat_ge (ε + 1)
    filter_upwards [eventually_ge_atTop N] with i hi s hs hs0
    have hnorm : ‖s‖ < ε + 1 := by
      have hdist : ‖s - ξ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      calc
        ‖s‖ = ‖s - ξ + ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖s - ξ‖ + ‖ξ‖ := norm_add_le _ _
        _ < ε + 1 := by rw [hξ]; linarith
    exact (hQ i).2.2.2.2.2.2 s (hnorm.le.trans (hN.trans (by exact_mod_cast hi))) hs0

end OMA.R_mo_332336_R1
