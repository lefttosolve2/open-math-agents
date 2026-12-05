import OMAStatements.S_mo_358978
open OMA.S_mo_358978
namespace OMAAux_S_mo_358978
-- qualify: Rel
theorem main_aux :
    (∀ (M : Type) [MetricSpace M], OMA.S_mo_358978.Rel M M) ∧
      (∀ (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂], OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₁) ∧
      ∀ (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃],
        OMA.S_mo_358978.Rel M₁ M₂ → OMA.S_mo_358978.Rel M₂ M₃ → OMA.S_mo_358978.Rel M₁ M₃  := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun x y => ?_, fun z => ⟨z, by simp⟩⟩
    simp
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hd, hs⟩
    choose ψ hψ using hs
    have A0 : (0 : ℝ) < A := by linarith
    refine ⟨ψ, A, A * (B + 2 * C), A * (C + B), hA, by positivity, by positivity, fun x y => ?_, fun z => ⟨φ z, ?_⟩⟩
    · have t1 := dist_triangle4 x (φ (ψ x)) (φ (ψ y)) y
      have t2 := dist_triangle4 (φ (ψ x)) x y (φ (ψ y))
      have c1 := hψ x
      have c2 := hψ y
      rw [dist_comm (φ (ψ y)) y] at t1
      rw [dist_comm (φ (ψ x)) x] at t2
      have u := (hd (ψ x) (ψ y)).2
      have l := (hd (ψ x) (ψ y)).1
      rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ A0] at l
      constructor
      · have k : dist x y ≤ A * dist (ψ x) (ψ y) + (B + 2 * C) := by linarith
        rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ A0]
        have e : (B + 2 * C) ≤ A * (B + 2 * C) * A := by
          have h0 : (0 : ℝ) ≤ B + 2 * C := by linarith
          have h1 : B + 2 * C ≤ A * (B + 2 * C) := le_mul_of_one_le_left h0 hA
          exact h1.trans (le_mul_of_one_le_right (le_trans h0 h1) hA)
        linarith
      · have k : dist (φ (ψ x)) (φ (ψ y)) ≤ dist x y + 2 * C := by linarith
        calc dist (ψ x) (ψ y) ≤ (dist (φ (ψ x)) (φ (ψ y)) + B) * A := l
          _ ≤ (dist x y + 2 * C + B) * A := by gcongr
          _ = A * dist x y + A * (B + 2 * C) := by ring
    · have l := (hd z (ψ (φ z))).1
      rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ A0] at l
      have c := hψ (φ z)
      have k : dist (φ z) (φ (ψ (φ z))) ≤ C := c
      have : dist z (ψ (φ z)) ≤ (C + B) * A := l.trans (by gcongr)
      exact this.trans_eq (by ring)
  · intro M₁ M₂ M₃ _ _ _ ⟨φ, A, B, C, hA, hB, hC, hd, hs⟩ ⟨ψ, A', B', C', hA', hB', hC', hd', hs'⟩
    have A0 : (0 : ℝ) < A := by linarith
    have A0' : (0 : ℝ) < A' := by linarith
    refine ⟨ψ ∘ φ, A * A', A' * B + B' + B, A' * C + B' + C', by nlinarith, by positivity, by positivity, fun x y => ?_, fun z => ?_⟩
    · have l := (hd x y).1
      have u := (hd x y).2
      have l' := (hd' (φ x) (φ y)).1
      have u' := (hd' (φ x) (φ y)).2
      rw [one_div, inv_mul_eq_div] at l l' ⊢
      rw [sub_le_iff_le_add, div_le_iff₀ A0] at l
      rw [sub_le_iff_le_add, div_le_iff₀ A0'] at l'
      constructor
      · show dist x y / (A * A') - (A' * B + B' + B) ≤ dist (ψ (φ x)) (ψ (φ y))
        rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos A0 A0')]
        have k : dist x y ≤ ((dist (ψ (φ x)) (ψ (φ y)) + B') * A' + B) * A := l.trans (by gcongr)
        have e : B ≤ B * A' := le_mul_of_one_le_right hB hA'
        have n : 0 ≤ A' * B := mul_nonneg A0'.le hB
        have m : B * A ≤ (A' * B) * (A * A') := by
          have h1 : A' * B ≤ (A' * B) * A' := le_mul_of_one_le_right n hA'
          have h2 : B ≤ A' * B := le_mul_of_one_le_left hB hA'
          have := mul_le_mul_of_nonneg_right (h2.trans h1) A0.le
          linarith
        have m2 : 0 ≤ B * (A * A') := mul_nonneg hB (mul_nonneg A0.le A0'.le)
        linarith
      · show dist (ψ (φ x)) (ψ (φ y)) ≤ A * A' * dist x y + (A' * B + B' + B)
        have k : A' * dist (φ x) (φ y) ≤ A' * (A * dist x y + B) := by gcongr
        linarith
    · obtain ⟨y, hy⟩ := hs' z
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x, ?_⟩
      have t := dist_triangle z (ψ y) (ψ (φ x))
      have u := (hd' y (φ x)).2
      have : A' * dist y (φ x) ≤ A' * C := by gcongr
      show dist z (ψ (φ x)) ≤ _
      linarith
end OMAAux_S_mo_358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by exact @OMAAux_S_mo_358978.main_aux
