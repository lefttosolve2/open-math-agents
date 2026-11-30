import OMAStatements.S_mo_194409

open Complex
open scoped ComplexConjugate

private theorem conj_power {w : ℂ} {k j : ℕ} (hk : k ≠ 0) (hw : w ^ k = 1)
    (hj : j ≤ k) : conj (w ^ j) = w ^ (k - j) := by
  have hn : normSq w = 1 := by
    apply (pow_eq_one_iff_of_nonneg (normSq_nonneg w) hk).mp
    rw [← map_pow, hw, map_one]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow hk] at hw
    exact zero_ne_one hw
  apply mul_left_cancel₀ (pow_ne_zero j hw0)
  calc
    w ^ j * conj (w ^ j) = (normSq (w ^ j) : ℂ) := mul_conj _
    _ = 1 := by rw [map_pow, hn, one_pow, ofReal_one]
    _ = w ^ j * w ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj, hw]

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    by_cases h : w = 1
    · subst w
      refine ⟨9, ?_⟩
      rw [← normSq_eq_norm_sq]
      norm_num [normSq_apply, pow_two]
    let P := w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1
    have hP : P = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
      dsimp [P]
      linear_combination hw
    refine ⟨2, ?_⟩
    rw [← normSq_eq_norm_sq]
    apply ofReal_injective
    have hconj : conj w = w ^ (7 - 1 : ℕ) := by
      simpa only [pow_one] using conj_power (by decide : 7 ≠ 0) hw (by decide : 1 ≤ 7)
    rw [← mul_conj, map_add, map_add, map_one,
      conj_power (by decide : 7 ≠ 0) hw (by decide : 3 ≤ 7),
      hconj]
    norm_num only [Nat.reduceSub, pow_one, ofReal_natCast, Nat.cast_ofNat, ofReal_ofNat]
    dsimp [P] at hP
    linear_combination hP + (2 + w ^ 2) * hw
  · intro w hw
    by_cases h : w = 1
    · subst w
      refine ⟨16, ?_⟩
      rw [← normSq_eq_norm_sq]
      norm_num [normSq_apply, pow_two]
    let P := w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 + w ^ 6 +
      w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1
    have hP : P = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
      dsimp [P]
      linear_combination hw
    refine ⟨3, ?_⟩
    rw [← normSq_eq_norm_sq]
    apply ofReal_injective
    rw [← mul_conj, map_add, map_add, map_add, map_one,
      conj_power (by decide : 13 ≠ 0) hw (by decide : 6 ≤ 13),
      conj_power (by decide : 13 ≠ 0) hw (by decide : 5 ≤ 13),
      conj_power (by decide : 13 ≠ 0) hw (by decide : 2 ≤ 13)]
    norm_num only [Nat.reduceSub, ofReal_natCast, Nat.cast_ofNat, ofReal_ofNat]
    dsimp [P] at hP
    linear_combination hP + (3 + w + w ^ 3 + w ^ 4) * hw
