import OMAStatements.S_arxiv_2611_29397

/- kernel k t = ⌈t / k⌉. Then ⌈x + 1⌉ = ⌈x⌉ + 1, ⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉, and for 0 ≤ t ≤ k: ⌈x⌉ ≤ ⌈x + t/k⌉ ≤ ⌈x⌉ + ⌈t/k⌉ ≤ ⌈x⌉ + 1. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29397.main := by
  intro k hk s t ht
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold OMA.S_arxiv_2611_29397.kernel
  have e : ∀ u v : ℤ, ((u + v : ℤ) : ℝ) / k = (u : ℝ) / k + (v : ℝ) / k := by
    intro u v; push_cast; ring
  refine ⟨?_, ?_, fun htk => ?_⟩
  · rw [e, show ((k : ℤ) : ℝ) / k = 1 by push_cast; field_simp]
    exact Int.ceil_add_one _
  · rw [e]
    have := Int.ceil_add_le ((s : ℝ) / k) ((t : ℝ) / k)
    linarith
  · rw [e]
    have h1 := Int.ceil_add_le ((s : ℝ) / k) ((t : ℝ) / k)
    have h2 : ⌈(t : ℝ) / k⌉ ≤ 1 := by
      rw [Int.ceil_le]; push_cast
      rw [div_le_one hkR]; exact_mod_cast htk
    have h3 : ⌈(s : ℝ) / k⌉ ≤ ⌈(s : ℝ) / k + (t : ℝ) / k⌉ := by
      apply Int.ceil_mono
      have : (0 : ℝ) ≤ (t : ℝ) / k := div_nonneg (by exact_mod_cast ht) hkR.le
      linarith
    omega
