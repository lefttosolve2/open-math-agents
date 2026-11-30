import OMAStatements.S_mo_78205

open OMA.S_mo_78205

private theorem expand_level {d : ℕ} (x a c : Fin d → ℝ) (i : Fin d) :
    (∑ j, a j * (axis x i j - c j) ^ 2) =
      (a i * x i ^ 2 + 2 * (-a i * c i) * x i) + ∑ j, a j * c j ^ 2 := by
  calc
    _ = ∑ j, ((if j = i then a i * x i ^ 2 + 2 * (-a i * c i) * x i else 0) +
        a j * c j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [axis]
        <;> ring
      · simp [axis, h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u _ hu
  constructor
  · rintro ⟨a, c, t, r, _, ha, h⟩
    refine ⟨a, fun j => -a j * c j, t, r - ∑ j, a j * c j ^ 2, ha, fun i => ?_⟩
    obtain ⟨hti, hr, hg⟩ := h i
    rw [expand_level] at hr
    refine ⟨hti, by linarith, fun j => ?_⟩
    linear_combination hg j
  · rintro ⟨a, b, t, s, ha, h⟩
    let c := fun j => -(b j) / a j
    have hb (j : Fin (n + 1)) : -a j * c j = b j := by
      dsimp [c]
      field_simp [(ha j).ne']
    have hg (i j : Fin (n + 1)) : a j * (axis x i j - c j) = t i * u i j := by
      rw [mul_sub, sub_eq_add_neg, ← neg_mul, hb]
      exact (h i).2.2 j
    have hr (i : Fin (n + 1)) :
        (∑ j, a j * (axis x i j - c j) ^ 2) = s + ∑ j, a j * c j ^ 2 := by
      rw [expand_level, hb, (h i).2.1]
    refine ⟨a, c, t, _, ?_, ha, fun i => ⟨(h i).1, hr i, hg i⟩⟩
    rw [← hr 0]
    have hn : ∃ j, u 0 j ≠ 0 := by
      by_contra! hz
      simpa [hz] using hu 0
    obtain ⟨j, hj⟩ := hn
    have hn' : axis x 0 j - c j ≠ 0 := by
      intro hz
      have he := hg 0 j
      rw [hz, mul_zero] at he
      exact (mul_ne_zero (h 0).1.ne' hj) he.symm
    exact Finset.sum_pos' (fun k _ => mul_nonneg (ha k).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (ha j) (sq_pos_of_ne_zero hn')⟩
