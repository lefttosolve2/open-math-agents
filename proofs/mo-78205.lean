import OMAStatements.S_mo_78205

/-!
# Proof for MathOverflow 78205

Proves `OMA.S_mo_78205.main` by completing the square (`b j = -a j * c j`,
`r = s + ∑ j, a j * c j ^ 2`), showing `0 < r` in the backward direction from
the unit normal constraint `∑ j, u 0 j ^ 2 = 1` and `0 < t 0`.
-/

open scoped BigOperators

private lemma sum_axis_sub_sq {n : ℕ} (x a c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
      a i * x i ^ 2 - 2 * a i * c i * x i + ∑ j : Fin (n + 1), a j * c j ^ 2 := by
  have hterm : ∀ j : Fin (n + 1),
      a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
        (if j = i then a i * x i ^ 2 - 2 * a i * c i * x i else 0) + a j * c j ^ 2 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [OMA.S_mo_78205.axis]
      ring
    · simp [OMA.S_mo_78205.axis, hji]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

/-- Equivalence between centered and uncentered diagonal ellipsoid conditions at axis points. -/
theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u _ hu
  constructor
  · rintro ⟨a, c, t, r, _, ha, hcond⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j : Fin (n + 1), a j * c j ^ 2, ha, fun i => ?_⟩
    refine ⟨(hcond i).1, ?_, fun j => ?_⟩
    · have hsum := sum_axis_sub_sq x a c i
      have hi := (hcond i).2.1
      linarith
    · rw [← (hcond i).2.2 j]
      ring
  · rintro ⟨a, b, t, s, ha, hcond⟩
    let c : Fin (n + 1) → ℝ := fun j => -(b j) / a j
    let r : ℝ := s + ∑ j : Fin (n + 1), a j * c j ^ 2
    have hc : ∀ j : Fin (n + 1), a j * c j = -b j := fun j => by
      dsimp [c]
      exact mul_div_cancel₀ _ (ha j).ne'
    have hquad : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1), a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2) = r := by
      intro i
      rw [sum_axis_sub_sq]
      have hbi : 2 * a i * c i * x i = -2 * b i * x i := by
        rw [mul_assoc 2 (a i) (c i), hc i]
        ring
      have hi := (hcond i).2.1
      dsimp [r]
      linarith
    have hnorm_eq : ∀ i j : Fin (n + 1),
        a j * (OMA.S_mo_78205.axis x i j - c j) = t i * u i j := by
      intro i j
      calc
        a j * (OMA.S_mo_78205.axis x i j - c j) = a j * OMA.S_mo_78205.axis x i j - a j * c j := by
          ring
        _ = a j * OMA.S_mo_78205.axis x i j + b j := by rw [hc j]; ring
        _ = t i * u i j := (hcond i).2.2 j
    have hr_nonneg : 0 ≤ r := by
      rw [← hquad 0]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (sq_nonneg _)
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [← hquad 0] at hr0
      have hterm0 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
          a j * (OMA.S_mo_78205.axis x 0 j - c j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (ha j).le (sq_nonneg _)).mp hr0
      have hu0 : ∀ j : Fin (n + 1), u 0 j = 0 := by
        intro j
        have hj := hterm0 j (Finset.mem_univ j)
        have hdiff0 : OMA.S_mo_78205.axis x 0 j - c j = 0 := by
          have hsq0 : (OMA.S_mo_78205.axis x 0 j - c j) ^ 2 = 0 :=
            (mul_eq_zero.mp hj).resolve_left (ha j).ne'
          exact sq_eq_zero_iff.mp hsq0
        have htu : t 0 * u 0 j = 0 := by
          rw [← hnorm_eq 0 j, hdiff0, mul_zero]
        exact (mul_eq_zero.mp htu).resolve_left (hcond 0).1.ne'
      have hsum1 := hu 0
      simp [hu0] at hsum1
    exact ⟨a, c, t, r, lt_of_le_of_ne hr_nonneg hr_ne.symm, ha,
      fun i => ⟨(hcond i).1, hquad i, hnorm_eq i⟩⟩
