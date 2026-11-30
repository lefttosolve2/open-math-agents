import FormalConjectures.ErdosProblems.«282»

/-! For a positive remainder `p / q`, the greedy denominator `n` satisfies
`q ≤ n * p < q + p`. The next numerator `n * p - q` is strictly smaller than `p`. -/

open Erdos282 Filter

/-- A missing denominator is too small to be used if its product with the
current remainder is less than one. This inequality persists at the next step. -/
lemma numerator_descent (p : ℕ) : ∀ (q : ℕ) (A : Set ℕ) (x : ℚ), x = p / q →
    x < 1 → (∀ m ∉ A, (m : ℚ) * x < 1) →
    ∀ t ≥ p, greedyUnitFractionRem A x t = 0 := by
  induction p using Nat.strong_induction_on with | _ p ih => ?_
  intro q A x hx hx1 small t ht
  rcases le_or_gt x 0 with h | pos
  · cases t <;> simp [greedyUnitFractionRem, h]
  have hq : (q : ℚ) ≠ 0 := by rintro h; simp_all
  have lo := Nat.le_ceil (1 / x)
  have hi := Nat.ceil_lt_add_one (one_div_pos.2 pos).le
  have least : sInf {m | m ∈ A ∧ 1 / x ≤ m} = ⌈1 / x⌉₊ :=
    IsLeast.csInf_eq ⟨⟨by_contra fun h => (small _ h).not_ge ((div_le_iff₀ pos).1 lo), lo⟩,
      fun _ h => Nat.ceil_le.2 h.2⟩
  generalize ⌈1 / x⌉₊ = n at *
  have hn := (one_div_pos.2 pos).trans_le lo
  rw [div_le_iff₀ pos] at lo
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ pos] at hi
  have bounds : q ≤ n * p ∧ n * p < q + p := by
    have upper : (n : ℚ) * x < 1 + x := by linarith
    rw [hx] at lo upper
    field_simp at lo upper
    exact_mod_cast And.intro lo upper
  cases t with
  | zero =>
    have : p = 0 := by omega
    simp_all
  | succ t =>
    rw [greedyUnitFractionRem, if_neg pos.not_ge]
    simp only [least]
    refine ih (n * p - q) (by omega) (q * n) _ _ ?_ (by linarith [one_div_pos.2 hn]) ?_ t (by omega)
    · rw [hx, Nat.cast_sub bounds.1]
      push_cast
      field_simp
    · intro m hm
      rcases eq_or_ne m n with rfl | h
      · rw [mul_sub, mul_one_div, div_self hn.ne']
        linarith
      · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.2 hn).le) m.cast_nonneg).trans_lt
          (small m fun ha => hm ⟨ha, h⟩)

theorem OMA.solution : type_of% @Erdos282.erdos_282.variants.fibonacci := by
  intro x hx
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hx.1).le
  exact eventually_atTop.2 ⟨p, numerator_descent p x.den _ x
    (by simpa [hp] using (Rat.num_div_den x).symm) hx.2 (by simp)⟩
