import OMAStatements.S_mo_157673
import Mathlib

namespace OMA.P_mo_157673

open OMA.S_mo_157673

/-- Counterexample: take `n = 1`, `F = MvPolynomial.X 0` (`totalDegree = 1`), and `B = 1 / 4`.
No integer `k : ℤ` satisfies `1 / 4 < |(k : ℝ)| ≤ 1 / 2`, so `count F X (1 / 4) = 0` for all `X`.
However, for `X = max X₀ 1`, `c * X ^ (1 / 1) = c * X > 0`, contradicting `c * X ≤ 0`. -/
theorem disproof :
    ¬ (∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
        0 < n → 0 < F.totalDegree → 0 < B →
        ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
          ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
            (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ))) := by
  intro h
  let F : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  have hdeg : F.totalDegree = 1 := MvPolynomial.totalDegree_X (0 : Fin 1)
  obtain ⟨c, C, X₀, hc, _, hbound⟩ :=
    h 1 F (1 / 4) one_pos (by rw [hdeg]; exact one_pos) (by norm_num)
  let X : ℝ := max X₀ 1
  have hX_ge : X ≥ X₀ := le_max_left _ _
  have hX_pos : 0 < X := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlow := (hbound X hX_ge).1
  have hcount : count F X (1 / 4) = 0 := by
    unfold count
    have hempty : {x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x F : ℤ) ∧
        (MvPolynomial.eval x F : ℤ) ≤ X ∧
        (∃ i, (1 / 4 : ℝ) < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * (1 / 4 : ℝ))} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, ⟨i, hi1⟩, hi2⟩
      have h2 := hi2 i
      have hzero : x i = 0 := by
        have hlt : |(x i : ℝ)| < 1 := by linarith
        have habs : (|x i| : ℝ) < (1 : ℤ) := by simpa using hlt
        have hint : |x i| < 1 := by exact_mod_cast habs
        rw [abs_lt] at hint
        omega
      rw [hzero] at hi1
      norm_num at hi1
    rw [hempty, Set.ncard_empty]
  rw [hcount, hdeg] at hlow
  simp only [Nat.cast_zero, Nat.cast_one, div_one, Real.rpow_one] at hlow
  nlinarith

end OMA.P_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) :=
  OMA.P_mo_157673.disproof
