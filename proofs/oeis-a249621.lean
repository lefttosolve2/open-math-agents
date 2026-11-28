import OMAStatements.S_oeis_a249621

lemma pm (j : ℕ) : (j * j + j) % 100 ∈ [0, 2, 6, 10, 12, 20, 22, 30, 32, 40, 42, 50, 52, 56, 60, 62, 70, 72, 80, 82, 90, 92] := by
  rw [Nat.add_mod, Nat.mul_mod]
  have := Nat.mod_lt j (show 100 > 0 by norm_num)
  generalize j % 100 = x at *
  revert x
  decide

lemma sm (t : ℕ) : t * t % 100 ∈ [0, 1, 4, 9, 16, 21, 24, 25, 29, 36, 41, 44, 49, 56, 61, 64, 69, 76, 81, 84, 89, 96] := by
  rw [Nat.mul_mod]
  have := Nat.mod_lt t (show 100 > 0 by norm_num)
  generalize t % 100 = x at *
  revert x
  decide

lemma mm (m : ℕ) : m * m % 10 = 5 → m % 10 = 5 := by
  rw [Nat.mul_mod]
  have := Nat.mod_lt m (show 10 > 0 by norm_num)
  generalize m % 10 = x at *
  revert x
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a249621.main := by
  rintro s ⟨-, ⟨t, rfl⟩, m, hm⟩
  have : OMA.S_oeis_a249621.extend (t * t) = 25 + 100 * (t * t + 10 ^ (Nat.digits 10 (t * t)).length) := by
    rw [OMA.S_oeis_a249621.extend, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_digits]
    simp [Nat.ofDigits, pow_succ]
    ring
  have hlt : t * t < 10 ^ (Nat.digits 10 (t * t)).length := Nat.lt_base_pow_length_digits (by norm_num)
  rw [this] at hm
  obtain ⟨j, rfl⟩ : ∃ j, m = 10 * j + 5 := ⟨m / 10, by have := mm m (by omega); omega⟩
  have hX : t * t + 10 ^ (Nat.digits 10 (t * t)).length = j * j + j := by nlinarith
  rcases h : (Nat.digits 10 (t * t)).length with _ | _ | e
  · rw [h, pow_zero] at hlt
    omega
  · rw [h] at hX hlt
    norm_num at hX hlt
    have : t < 4 := by nlinarith
    have : j < 4 := by nlinarith
    interval_cases t <;> interval_cases j <;> omega
  · rw [h, pow_succ, pow_succ] at hX
    have := pm j
    have := sm t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    omega
