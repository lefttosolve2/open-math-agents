import OMAStatements.S_mo_491527
import Mathlib

namespace OMA.Aux_mo_491527
open OMA.S_mo_491527

lemma part2 : ∃ f g h φ : Polynomial ℝ,
      (∃ x : ℝ, 0 < h.eval x ∧ g.eval x ≠ 0 ∧
        f.eval x / (g.eval x * Real.sqrt (h.eval x)) ≠ φ.eval x) ∧
      ∀ P : Polynomial ℝ,
        (∀ x : ℝ, 0 < h.eval x → g.eval x ≠ 0 →
          f.eval x / (g.eval x * Real.sqrt (h.eval x)) = φ.eval x → P.eval x = 0) →
        P = 0 := by
  refine ⟨Polynomial.X, 1, Polynomial.X ^ 2, 1, ⟨-1, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
    norm_num
  · intro P hP
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have hmem : (max B 0 + 1) ∈ {x : ℝ | P.IsRoot x} := by
      have hpos : 0 < max B 0 + 1 := by positivity
      have := hP (max B 0 + 1) (by simp; positivity) (by simp)
      simp only [Polynomial.IsRoot.def, Set.mem_setOf_eq]
      apply this
      simp [Real.sqrt_sq hpos.le, hpos.ne']
    have := hB hmem
    have := le_max_left B 0
    linarith

lemma part1 (n : ℕ) (cube : Fin n → Bool)
      (f g h : Fin n → MvPolynomial (Fin n) ℝ) (φ : MvPolynomial (Fin n) ℝ)
      (x : Fin n → ℝ) :
      (∃ r : Fin n → ℝ,
        (∀ i, IsRadical (cube i) ((h i).eval x) (r i) ∧ (g i).eval x * r i ≠ 0) ∧
        ∑ i, (f i).eval x / ((g i).eval x * r i) = φ.eval x) ↔
      (∃ r v z : Fin n → ℝ,
        (∀ i, if cube i then r i ^ 3 = (h i).eval x
          else r i ^ 2 = (h i).eval x ∧ r i = z i ^ 2) ∧
        (∀ i, (g i).eval x * r i * v i = 1) ∧
        ∑ i, (f i).eval x * v i = φ.eval x) := by
  constructor
  · rintro ⟨r, hr, hs⟩
    refine ⟨r, fun i => ((g i).eval x * r i)⁻¹, fun i => Real.sqrt (r i), ?_, ?_, ?_⟩
    · intro i
      have := (hr i).1
      unfold OMA.S_mo_491527.IsRadical at this
      cases hc : cube i
      · rw [hc] at this
        simp only [Bool.false_eq_true, if_false] at this ⊢
        exact ⟨this.2, by rw [Real.sq_sqrt this.1]⟩
      · rw [hc] at this
        simpa using this
    · intro i
      exact mul_inv_cancel₀ (hr i).2
    · rw [← hs]
      simp [div_eq_mul_inv]
  · rintro ⟨r, v, z, hr, hv, hs⟩
    refine ⟨r, fun i => ?_, ?_⟩
    · have hne : (g i).eval x * r i ≠ 0 := left_ne_zero_of_mul_eq_one (hv i)
      refine ⟨?_, hne⟩
      have := hr i
      unfold OMA.S_mo_491527.IsRadical
      cases hc : cube i
      · rw [hc] at this
        simp only [Bool.false_eq_true, if_false] at this ⊢
        exact ⟨by rw [this.2]; positivity, this.1⟩
      · rw [hc] at this
        simpa using this
    · rw [← hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_right (hv i)]

end OMA.Aux_mo_491527

theorem OMA.solution : type_of% @OMA.S_mo_491527.main :=
  ⟨fun n cube f g h φ x => OMA.Aux_mo_491527.part1 n cube f g h φ x, OMA.Aux_mo_491527.part2⟩
