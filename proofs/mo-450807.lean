import OMAStatements.S_mo_450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  refine ⟨?_, ?_⟩
  · intro f hf x
    have hq : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
      intro q
      have : (q : ℝ) = q • (1 : ℝ) := by simp [Rat.smul_def]
      rw [show f (q:ℝ) = f (q • (1:ℝ)) by rw [← this], f.map_smul, Rat.smul_def]
    have h1 : 0 ≤ f 1 := by
      have := hf (show (0:ℝ) ≤ 1 by norm_num)
      simpa using this
    rcases lt_trichotomy (f x) (x * f 1) with h | h | h
    · exfalso
      have hpos : 0 < f 1 := by
        rcases h1.lt_or_eq with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
          have := hf hr2.le
          rw [hq, ← h1] at this
          rw [← h1] at h
          simp at this h
          linarith
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show f x / f 1 < x by
        rw [div_lt_iff₀ hpos]; exact h)
      have := hf hr2.le
      rw [hq] at this
      rw [div_lt_iff₀ hpos] at hr1
      linarith
    · exact h
    · exfalso
      have hpos : 0 < f 1 := by
        rcases h1.lt_or_eq with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + 1 by linarith)
          have := hf hr1.le
          rw [hq, ← h1] at this
          rw [← h1] at h
          simp at this h
          linarith
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < f x / f 1 by
        rw [lt_div_iff₀ hpos]; exact h)
      have := hf hr1.le
      rw [hq] at this
      rw [lt_div_iff₀ hpos] at hr2
      linarith
  · have hx : Real.sqrt 2 ∉ (Submodule.span ℚ {(1:ℝ)}) := by
      intro hm
      rw [Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      apply irrational_sqrt_two
      exact ⟨a, by rw [← ha, Rat.smul_def, mul_one]⟩
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    refine ⟨(Algebra.linearMap ℚ ℝ).comp f, 0, ?_, ?_⟩
    · intro q
      have hm : (q : ℝ) ∈ Submodule.span ℚ {(1:ℝ)} := by
        rw [Submodule.mem_span_singleton]
        exact ⟨q, by rw [Rat.smul_def, mul_one]⟩
      have : f (q : ℝ) ∈ (Submodule.span ℚ {(1:ℝ)}).map f := Submodule.mem_map_of_mem hm
      rw [hf2, Submodule.mem_bot] at this
      simp [this]
    · simpa using hf1
