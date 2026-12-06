import OMAStatements.S_mo_505910

/-!
Proof of `OMA.S_mo_505910.main`:
1. `x * y^2 ∈ Ideal.span {x^2, y^2}` gives `Ideal.span {x^2, y^2} = Ideal.span {x^2, y^2, x*y^2}`.
2. Computing `MvPowerSeries.pderiv` for `x = X 0`, `y = X 1` evaluates the 2×2 Jacobian minors
   `minor (x^2) (y^2) = 4*x*y`, `minor (x^2) (x*y^2) = 4*x^2*y`, `minor (y^2) (x*y^2) = -2*y^3`.
3. Strictness `Jac ![x^2, y^2] < Jac ![x^2, y^2, x*y^2]` follows because `-2*y^3 ∉ Ideal.span {4*x*y}`:
   comparing the coefficient of `y^3` (`Finsupp.single 1 3`) gives `-2 = 0` since `x * y` has
   positive `x`-degree in every term.
-/

namespace OMA.Proof_mo_505910

open OMA.S_mo_505910

private theorem pderiv_x_0 : MvPowerSeries.pderiv ℂ (0 : Fin 2) x = 1 := by
  simp [x]

private theorem pderiv_x_1 : MvPowerSeries.pderiv ℂ (1 : Fin 2) x = 0 := by
  simp [x]

private theorem pderiv_y_0 : MvPowerSeries.pderiv ℂ (0 : Fin 2) y = 0 := by
  simp [y]

private theorem pderiv_y_1 : MvPowerSeries.pderiv ℂ (1 : Fin 2) y = 1 := by
  simp [y]

private theorem pderiv_x_sq_0 : MvPowerSeries.pderiv ℂ (0 : Fin 2) (x ^ 2) = 2 * x := by
  rw [pow_two, Derivation.leibniz, pderiv_x_0]
  simp only [smul_eq_mul]
  ring

private theorem pderiv_x_sq_1 : MvPowerSeries.pderiv ℂ (1 : Fin 2) (x ^ 2) = 0 := by
  rw [pow_two, Derivation.leibniz, pderiv_x_1]
  simp only [smul_eq_mul]
  ring

private theorem pderiv_y_sq_0 : MvPowerSeries.pderiv ℂ (0 : Fin 2) (y ^ 2) = 0 := by
  rw [pow_two, Derivation.leibniz, pderiv_y_0]
  simp only [smul_eq_mul]
  ring

private theorem pderiv_y_sq_1 : MvPowerSeries.pderiv ℂ (1 : Fin 2) (y ^ 2) = 2 * y := by
  rw [pow_two, Derivation.leibniz, pderiv_y_1]
  simp only [smul_eq_mul]
  ring

private theorem pderiv_xy2_0 : MvPowerSeries.pderiv ℂ (0 : Fin 2) (x * y ^ 2) = y ^ 2 := by
  rw [Derivation.leibniz, pderiv_x_0, pderiv_y_sq_0]
  simp only [smul_eq_mul]
  ring

private theorem pderiv_xy2_1 : MvPowerSeries.pderiv ℂ (1 : Fin 2) (x * y ^ 2) = 2 * x * y := by
  rw [Derivation.leibniz, pderiv_x_1, pderiv_y_sq_1]
  simp only [smul_eq_mul]
  ring

private theorem minor_x2_y2 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  rw [minor, pderiv_x_sq_0, pderiv_y_sq_1, pderiv_x_sq_1, pderiv_y_sq_0]
  ring

private theorem minor_x2_xy2 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  rw [minor, pderiv_x_sq_0, pderiv_xy2_1, pderiv_x_sq_1, pderiv_xy2_0]
  ring

private theorem minor_y2_xy2 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  rw [minor, pderiv_y_sq_0, pderiv_xy2_1, pderiv_y_sq_1, pderiv_xy2_0]
  ring

theorem main :
    Ideal.span {x ^ 2, y ^ 2} = Ideal.span {x ^ 2, y ^ 2, x * y ^ 2} ∧
      Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} ∧
      Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} ∧
      Jac ![x ^ 2, y ^ 2] < Jac ![x ^ 2, y ^ 2, x * y ^ 2] := by
  have h1 : Ideal.span {x ^ 2, y ^ 2} = Ideal.span {x ^ 2, y ^ 2, x * y ^ 2} := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro p (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    · refine Ideal.span_le.mpr ?_
      rintro p (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ x (Ideal.subset_span (by simp))
  have h2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
    dsimp only [Jac]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      exact minor_x2_y2
    · rintro rfl
      exact ⟨0, 1, by decide, minor_x2_y2.symm⟩
  have h3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
      Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
    dsimp only [Jac]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> try (simp at hij; done)
      · exact Or.inl minor_x2_y2
      · exact Or.inr (Or.inl minor_x2_xy2)
      · exact Or.inr (Or.inr minor_y2_xy2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, minor_x2_y2.symm⟩
      · exact ⟨0, 2, by decide, minor_x2_xy2.symm⟩
      · exact ⟨1, 2, by decide, minor_y2_xy2.symm⟩
  have h4 : Jac ![x ^ 2, y ^ 2] < Jac ![x ^ 2, y ^ 2, x * y ^ 2] := by
    rw [h2, h3]
    refine lt_of_le_not_ge ?_ ?_
    · refine Ideal.span_mono ?_
      simp
    · intro hle
      have hmem : (-2 * y ^ 3 : R) ∈ Ideal.span ({4 * x * y} : Set R) :=
        hle (Ideal.subset_span (by simp))
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨g, hg⟩ := hmem
      have hcoeff := congr_arg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3)) hg
      have hy_coeff : ∀ a : Fin 2 →₀ ℕ,
          MvPowerSeries.coeff a y = if a = Finsupp.single (1 : Fin 2) 1 then 1 else 0 := by
        intro a
        change MvPowerSeries.coeff a (MvPowerSeries.X 1) = _
        rw [MvPowerSeries.coeff_X]
      have hy2 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 2) (y * y) = 1 := by
        rw [MvPowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1)]
        · simp [hy_coeff]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have ha : a ≠ Finsupp.single (1 : Fin 2) 1 := by
            intro h
            apply hne
            have hb : b = Finsupp.single (1 : Fin 2) 1 := by
              have h12 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 =
                  Finsupp.single (1 : Fin 2) 2 := by
                rw [← Finsupp.single_add]
              rw [h, ← h12] at hab
              exact add_left_cancel hab
            exact Prod.ext h hb
          simp [hy_coeff, ha]
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
      have hy3 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (y * (y * y)) = 1 := by
        rw [MvPowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) 1, Finsupp.single (1 : Fin 2) 2)]
        · simp [hy_coeff, hy2]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have ha : a ≠ Finsupp.single (1 : Fin 2) 1 := by
            intro h
            apply hne
            have hb : b = Finsupp.single (1 : Fin 2) 2 := by
              have h13 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2 =
                  Finsupp.single (1 : Fin 2) 3 := by
                rw [← Finsupp.single_add]
              rw [h, ← h13] at hab
              exact add_left_cancel hab
            exact Prod.ext h hb
          simp [hy_coeff, ha]
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
      have hlhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (-2 * y ^ 3) = -2 := by
        have hsmul : (-2 * y ^ 3 : R) = (-2 : ℂ) • (y * (y * y)) := by
          rw [Algebra.smul_def, map_neg, map_ofNat]
          ring
        rw [hsmul, MvPowerSeries.coeff_smul, hy3]
        simp
      have hrhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (4 * x * y * g) = 0 := by
        rw [show 4 * x * y * g = x * (4 * y * g) by ring, MvPowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        have ha0 : a 0 = 0 := by
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hab
          simp at h0
          exact h0.1
        have hax : MvPowerSeries.coeff a x = 0 := by
          change MvPowerSeries.coeff a (MvPowerSeries.X 0) = 0
          rw [MvPowerSeries.coeff_X]
          split_ifs with h
          · have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
            simp [ha0] at h0
          · rfl
        simp [hax]
      rw [hlhs, hrhs] at hcoeff
      norm_num at hcoeff
  exact ⟨h1, h2, h3, h4⟩

end OMA.Proof_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := OMA.Proof_mo_505910.main
