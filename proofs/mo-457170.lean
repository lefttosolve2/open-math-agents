import OMAStatements.S_mo_457170
import Mathlib

open Polynomial

lemma padic_square_ne (p : ℕ) [Fact p.Prime] (a b : ℚ_[p])
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖a‖ ^ 2 ≠ ‖(p : ℚ_[p])‖ * ‖b‖ ^ 2 := by
  intro h
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      exact hab.elim (fun h => h ha) (fun h => h hb)
    have hzero : ‖a‖ ^ 2 = 0 := by simpa [hb] using h
    exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    let r : ℚ_[p] := a / b
    have hr : ‖r‖ ^ 2 = ‖(p : ℚ_[p])‖ := by
      dsimp [r]
      rw [norm_div]
      field_simp [hbn]
      simpa [mul_comm] using h
    have hp' : Nat.Prime p := (inferInstance : Fact p.Prime).out
    have hpone : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hppos : (0 : ℝ) < p := lt_trans zero_lt_one hpone
    have hpinvpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hppos
    have hpinvone : (p : ℝ)⁻¹ < 1 := by
      have hi : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hppos)
      nlinarith
    have hr' : ‖r‖ ^ 2 = (p : ℝ)⁻¹ := by
      rw [Padic.norm_p] at hr
      exact hr
    have hrlt : ‖r‖ < 1 := by
      have hn := norm_nonneg r
      nlinarith
    have hrgt : (p : ℝ)⁻¹ < ‖r‖ := by
      have hn := norm_nonneg r
      nlinarith
    have hd := Padic.norm_le_pow_iff_norm_lt_pow_add_one r (-1)
    have hle' : ‖r‖ ≤ (p : ℝ) ^ (-1 : ℤ) := hd.mpr (by simpa using hrlt)
    have hle : ‖r‖ ≤ (p : ℝ)⁻¹ := by simpa using hle'
    exact (not_lt_of_ge hle) hrgt

theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p hp
  letI := hp
  have hp' : Nat.Prime p := hp.out
  constructor
  · infer_instance
  constructor
  · infer_instance
  · intro x y hxy
    let f : Polynomial ℚ_[p] := (X - C x) ^ 2
    let g : Polynomial ℚ_[p] := C (p : ℚ_[p]) * (X - C y) ^ 2
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
    · have ha : IsCoprime (X - C x : Polynomial ℚ_[p]) (X - C y) := by
        let a : Polynomial ℚ_[p] := X - C x
        let b : Polynomial ℚ_[p] := X - C y
        have hu : IsUnit (C (x - y) : Polynomial ℚ_[p]) :=
          isUnit_C.2 (isUnit_iff_ne_zero.2 (sub_ne_zero.mpr hxy))
        have hd : IsCoprime a (C (x - y)) := by
          simpa using (isCoprime_mul_unit_left_right hu a 1).2 isCoprime_one_left.symm
        have hleft : IsCoprime a (b - a * 1) := by
          simpa [a, b, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hd
        exact (IsCoprime.sub_mul_left_right_iff (x := a) (y := b) (z := 1)).mp hleft
      dsimp [f, g]
      have hpbase : IsCoprime ((X - C x : Polynomial ℚ_[p]) ^ 2) ((X - C y) ^ 2) :=
        (ha.pow_left (m := 2)).pow_right (n := 2)
      have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp'.ne_zero
      have hu : IsUnit (C (p : ℚ_[p]) : Polynomial ℚ_[p]) :=
        isUnit_C.2 (isUnit_iff_ne_zero.2 hp0)
      exact (isCoprime_mul_unit_left_right hu _ _).2 hpbase
    · ext z
      change (‖f.eval z‖ ≤ ‖g.eval z‖ ∨ ‖g.eval z‖ ≤ ‖f.eval z‖) ↔ True
      constructor
      · intro
        trivial
      · intro
        exact le_total _ _
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      change ‖f.eval z‖ ≤ ‖g.eval z‖ at hz1
      change ‖g.eval z‖ ≤ ‖f.eval z‖ at hz2
      have heq : ‖f.eval z‖ = ‖g.eval z‖ := le_antisymm hz1 hz2
      dsimp [f, g] at heq
      simp only [eval_pow, eval_sub, eval_X, eval_C, eval_mul, norm_mul, norm_pow] at heq
      apply padic_square_ne p (z - x) (z - y)
      · by_cases ha0 : z - x = 0
        · right
          intro hb0
          apply hxy
          exact (sub_eq_zero.mp ha0).symm.trans (sub_eq_zero.mp hb0)
        · left
          exact ha0
      · exact heq
    · change ‖f.eval x‖ ≤ ‖g.eval x‖
      simp [f]
    · change ‖g.eval y‖ ≤ ‖f.eval y‖
      simp [g]
