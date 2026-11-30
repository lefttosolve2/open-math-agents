import OMAStatements.S_mo_346454

/-! Counterexample to Marty's updated conjecture (MathOverflow 346454).
The polynomial `(1-x)(1-3x)` stacks to a third of itself. Bogdanov's
comment suggested testing zero integrals with an irrational constant; here
all coefficients are integers, as the updated conjecture requires. -/

open OMA.S_mo_346454 hiding main

private noncomputable def g (n : ℕ) (x : ℝ) : ℝ := (1/3 : ℝ)^n * ((1-x)*(1-3*x))

private theorem g_step (n : ℕ) : Step (g n) (g (n+1)) := by
  right
  refine ⟨[1/3], ?_, ?_, ?_⟩
  · norm_num [List.pairwise_cons]
  · intro x
    simp only [List.mem_singleton, Set.mem_Ioo, g]
    constructor
    · rintro rfl
      norm_num
    · rintro ⟨⟨hx, h1⟩, he⟩
      have hn : (1/3 : ℝ)^n ≠ 0 := by positivity
      rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn) with h | h <;> linarith
  · intro x _
    simp [stack, g, pow_succ]
    <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346454.main) := by
  rintro ⟨B, h⟩
  let p : Polynomial ℤ := (1 - Polynomial.X)*(1-3*Polynomial.X)
  have H := h p 1 (by simp) g (by intro x _; simp [p,g]) g_step
  let n := B (max p.natDegree (1 : Polynomial ℤ).natDegree) (max (height p) (height 1))
  have hk : 0 < (1/3 : ℝ)^n := by positivity
  rcases H n le_rfl with neg | pos
  · have hh := neg (1/2) (by norm_num [Set.mem_Icc])
    norm_num [g] at hh
    nlinarith
  · have hh := pos 0 (by norm_num [Set.mem_Icc])
    exact (not_le_of_gt hk) (by simpa only [g, sub_zero, mul_zero, mul_one, one_mul] using hh)
