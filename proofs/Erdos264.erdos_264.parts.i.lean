import FormalConjectures.ErdosProblems.«264»

open Filter Finset

theorem h8 (n : ℕ) : (2 : ℝ) ^ 8 ≤ 2 ^ (n + 8) := pow_le_pow_right₀ one_le_two (by omega)

noncomputable def s : ℕ → {t : ℝ // 1 ≤ t ∧ t ≤ 9}
  | 0 => ⟨1, by simp⟩
  | n + 1 =>
    let t := (s n).1
    let k : ℝ := ⌊t⌋₊
    let e := k ^ 2 / (2 ^ (n + 8) + k)
    ⟨4 * (t - k + e) + 3, by
      have := (s n).2
      have : k ≤ t := Nat.floor_le (by linarith)
      have := Nat.lt_floor_add_one t
      have := h8 n
      have : e ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
      have : 0 ≤ e := by positivity
      constructor <;> linarith⟩

theorem OMA.solution : type_of% @Erdos264.erdos_264.parts.i := by
  intro h
  let a (n : ℕ) : ℤ := ⌊(s (n - 8)).1⌋₊
  let f (n : ℕ) : ℝ := 1 / (2 ^ n + a n)
  let r (n : ℕ) : ℝ := 2 / 2 ^ (n + 8) - ((s n).1 + 1) / (2 ^ (n + 8)) ^ 2
  have hstep (n : ℕ) : r n - r (n + 1) = f (n + 8) := by
    simp [a, f, r, s, pow_succ]
    field_simp; ring
  refine h a ⟨9, ?_⟩ ⟨1, ?_⟩ ?_ ?_ ⟨194908645903 / 154140180480, ?_⟩
  iterate 4 (simp [upperBounds, lowerBounds, a, (s _).2.1, Nat.floor_le_of_le (s _).2.2] <;> intro n <;> positivity)
  push_cast
  rw [(?_ : HasSum (fun n => f (n + 8)) (r 0)).sum_range_add.tsum_eq]
  · norm_num [a, f, sum_range_succ, r, s]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  simp_rw [← hstep, sum_range_sub']
  simpa using (squeeze_zero (f := r) (fun n => by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [(s n).2, h8 n])
      (fun n => sub_le_self _ (by positivity [(s n).2.1]))
      (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 8)).const_div_atTop _)).const_sub (r 0)
