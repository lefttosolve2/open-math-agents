import OMAStatements.S_oeis_a001278

open OMA.S_oeis_a001278

private def v (m b : ℕ) : ℤ := avoid (m + b) b

private lemma vs (m b : ℕ) : v m (b + 1) = v (m + 1) b - v m b := by
  simp [v, show m + (b + 1) = m + b + 1 by omega, show m + 1 + b = m + b + 1 by omega, avoid]

private lemma vQ : ∀ b m, v (m + 1) (b + 1) = (m + b + 2 : ℤ) * v m (b + 1) + (b + 1) * v m b
  | 0, m => by
    rw [vs, vs]
    simp [v, avoid, Nat.factorial_succ]; ring
  | b + 1, m => by
    have e1 := vs m (b + 1); have e2 := vs (m + 1) (b + 1); have e3 := vs m b
    have i1 := vQ b m; have i2 := vQ b (m + 1)
    push_cast at *; linear_combination e2 - (↑m + ↑b + 3) * e1 + i2 - (↑b + 1) * e3 - i1

private lemma hu : ∀ r, avoid (r + 2) (r + 1) = (r + 1 : ℤ) * avoid (r + 1) r + r * avoid r (r - 1)
  | 0 => by simp [avoid]
  | b + 1 => by
    have h1 := vs 1 (b + 1); have h2 := vQ b 1
    simp only [v, Nat.add_comm 1] at h1 h2
    push_cast at *; linear_combination h1 + h2

private lemma tc : ∀ r : ℕ, 2 * (r.choose 2 : ℤ) = r * (r - 1)
  | 0 => rfl
  | r + 1 => by rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linear_combination tc r

private lemma d2 (n : ℕ) : a (n + 2) - 2 * a (n + 1) + a n = f n := by
  simp [a, pre, Finset.sum_range_succ]; ring

private lemma hf (r : ℕ) : 2 * f r = (r : ℤ) * (r - 1) * avoid r (r - 1) := by
  unfold f; linear_combination avoid r (r - 1) * tc r

theorem OMA.solution : type_of% @OMA.S_oeis_a001278.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have d0 := d2 m; have d1 := d2 (m + 1); have d2' := d2 (m + 2)
  have d3 := d2 (m + 3); have d4 := d2 (m + 4)
  have f0 := hf m; have f1 := hf (m + 1); have f2 := hf (m + 2)
  have f3 := hf (m + 3); have f4 := hf (m + 4)
  have u0 := hu m; have u1 := hu (m + 1); have u2 := hu (m + 2)
  simp only [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl,
    show m + 6 - 3 = m + 3 from rfl, show m + 6 - 4 = m + 2 from rfl,
    show m + 6 - 5 = m + 1 from rfl, show m + 6 - 6 = m from rfl]
  push_cast at *
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  linear_combination 2 * (d4 - (↑m + 7) * d3 + (↑m - 3) * d2' + (5 * ↑m + 11) * d1 + (3 * ↑m + 6) * d0)
    + (f4 - (↑m + 7) * f3 + (↑m - 3) * f2 + (5 * ↑m + 11) * f1 + (3 * ↑m + 6) * f0)
    + (-3 * (m : ℤ) ^ 2 - 3 * m + 6) * u0 + (-2 * (m : ℤ) ^ 2 - 8 * m - 6) * u1
    + ((m : ℤ) ^ 2 + 7 * m + 12) * u2
