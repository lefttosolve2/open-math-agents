import OMAStatements.S_oeis_a284404

namespace OMA.S_oeis_a284404
open PowerSeries Finset

private def f1 (p : ℤ × ℤ) : Bool := !decide (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ (p.1 = 0 ∨ p.2 = 0))
private def f2 (p : ℤ × ℤ) : Bool := !decide (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ p ≠ (0, 0))
private def f3 (p : ℤ × ℤ) : Bool := !decide (p = (0, 0))

private lemma h1 : ∀ p, state 1 p = f1 p := fun ⟨x, y⟩ => by
  show rule (state 0 (x, y)) ((nbrs (x, y)).countP (state 0)) = f1 (x, y)
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := h; interval_cases x <;> interval_cases y <;> decide
  · have h0 : ∀ a b : ℤ, -1 ≤ a - x ∧ a - x ≤ 1 ∧ -1 ≤ b - y ∧ b - y ≤ 1 → state 0 (a, b) = false := fun a b hab => by
      simp only [state, decide_eq_false_iff_not, Prod.mk.injEq]; omega
    have hf : f1 (x, y) = true := by simp only [f1, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [nbrs, List.countP_cons, List.countP_nil, h0 x y (by omega), h0 (x + 1) y (by omega),
      h0 (x - 1) y (by omega), h0 x (y + 1) (by omega), h0 x (y - 1) (by omega), hf]
    decide

private lemma h2 : ∀ p, state 2 p = f2 p := fun ⟨x, y⟩ => by
  show rule (state 1 (x, y)) ((nbrs (x, y)).countP (state 1)) = f2 (x, y)
  simp only [show state 1 = f1 from funext h1]
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := h; interval_cases x <;> interval_cases y <;> decide
  · have h0 : ∀ a b : ℤ, -1 ≤ a - x ∧ a - x ≤ 1 ∧ -1 ≤ b - y ∧ b - y ≤ 1 → f1 (a, b) = true := fun a b hab => by
      simp only [f1, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hf : f2 (x, y) = true := by simp only [f2, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [nbrs, List.countP_cons, List.countP_nil, h0 x y (by omega), h0 (x + 1) y (by omega),
      h0 (x - 1) y (by omega), h0 x (y + 1) (by omega), h0 x (y - 1) (by omega), hf]
    decide

private lemma h3 : ∀ p, state 3 p = f3 p := fun ⟨x, y⟩ => by
  show rule (state 2 (x, y)) ((nbrs (x, y)).countP (state 2)) = f3 (x, y)
  simp only [show state 2 = f2 from funext h2]
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := h; interval_cases x <;> interval_cases y <;> decide
  · have h0 : ∀ a b : ℤ, -1 ≤ a - x ∧ a - x ≤ 1 ∧ -1 ≤ b - y ∧ b - y ≤ 1 → f2 (a, b) = true := fun a b hab => by
      simp only [f2, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hf : f3 (x, y) = true := by simp only [f3, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]; omega
    simp only [nbrs, List.countP_cons, List.countP_nil, h0 x y (by omega), h0 (x + 1) y (by omega),
      h0 (x - 1) y (by omega), h0 x (y + 1) (by omega), h0 x (y - 1) (by omega), hf]
    decide

private lemma h4 : ∀ p, state 4 p = true := fun ⟨x, y⟩ => by
  show rule (state 3 (x, y)) ((nbrs (x, y)).countP (state 3)) = true
  simp only [show state 3 = f3 from funext h3]
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := h; interval_cases x <;> interval_cases y <;> decide
  · have h0 : ∀ a b : ℤ, -1 ≤ a - x ∧ a - x ≤ 1 ∧ -1 ≤ b - y ∧ b - y ≤ 1 → f3 (a, b) = true := fun a b hab => by
      simp only [f3, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]; omega
    simp only [nbrs, List.countP_cons, List.countP_nil, h0 x y (by omega), h0 (x + 1) y (by omega),
      h0 (x - 1) y (by omega), h0 x (y + 1) (by omega), h0 x (y - 1) (by omega)]
    decide

private lemma hge4 (t : ℕ) (ht : 4 ≤ t) : ∀ p, state t p = true := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 4 := ⟨t - 4, by omega⟩
  clear ht
  induction m with
  | zero => exact h4
  | succ m ih =>
    intro p; show rule (state (m + 4) p) ((nbrs p).countP (state (m + 4))) = true
    simp only [show state (m + 4) = fun _ => true from funext ih, nbrs, List.countP_cons, List.countP_nil]; decide

private lemma a_ge4 (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = (10 ^ (1 + n) - 1) / 9 := by
  have hs : a n = ∑ k ∈ range (n + 1), 10 ^ k := by
    unfold a
    simp only [hge4 n hn, ↓reduceIte]
    simpa [Nat.add_sub_cancel] using sum_range_reflect (fun k => 10 ^ k) (n + 1)
  have hg := geom_sum_mul (10 : ℚ) (n + 1)
  have hq : (a n : ℚ) = ∑ k ∈ range (n + 1), (10 : ℚ) ^ k := by rw [hs]; push_cast; rfl
  rw [hq, add_comm 1 n]; linarith

theorem conj : type_of% @OMA.S_oeis_a284404.main := by
  have v0 : a 0 = 1 := by unfold a; simp [state]
  have v1 : a 1 = 0 := by unfold a; simp [h1, f1, sum_range_succ]
  have v2 : a 2 = 101 := by unfold a; simp [h2, f2, sum_range_succ]
  have v3 : a 3 = 111 := by unfold a; simp [h3, f3, sum_range_succ]
  have hrec : ∀ n : ℕ, 5 < n → (a n : ℚ) = 11 * a (n - 1) - 10 * a (n - 2) := fun n hn => by
    rw [a_ge4 n (by omega), a_ge4 (n - 1) (by omega), a_ge4 (n - 2) (by omega),
      show 1 + n = (1 + (n - 2)) + 2 by omega, show 1 + (n - 1) = (1 + (n - 2)) + 1 by omega]
    ring
  refine ⟨?_, fun n hn => a_ge4 n (by omega), fun n hn => by exact_mod_cast hrec n hn⟩
  change PowerSeries.mk (fun n => (a n : ℚ)) = _
  set G : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)
  have key : G * ((1 - X) * (1 - 10 * X)) = 1 - 11 * X + 111 * X ^ 2 - 1000 * X ^ 3 + 10900 * X ^ 4 - 10000 * X ^ 5 := by
    rw [show G * ((1 - X) * (1 - 10 * X)) = G - C 11 * (G * X ^ 1) + C 10 * (G * X ^ 2) by simp only [map_ofNat]; ring,
      show (1 - 11 * X + 111 * X ^ 2 - 1000 * X ^ 3 + 10900 * X ^ 4 - 10000 * X ^ 5 : ℚ⟦X⟧) =
        C 1 - C 11 * X ^ 1 + C 111 * X ^ 2 - C 1000 * X ^ 3 + C 10900 * X ^ 4 - C 10000 * X ^ 5 by simp only [map_ofNat, map_one]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, G, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · have v4 : (a 4 : ℚ) = 11111 := by rw [a_ge4 4 le_rfl]; norm_num
      have v5 : (a 5 : ℚ) = 111111 := by rw [a_ge4 5 (by decide)]; norm_num
      interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5]
    · simp (disch := omega) only [if_pos, if_neg]
      have := hrec n (by omega); linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

end OMA.S_oeis_a284404

theorem OMA.solution : type_of% @OMA.S_oeis_a284404.main := OMA.S_oeis_a284404.conj
