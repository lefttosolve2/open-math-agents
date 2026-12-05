import OMAStatements.S_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

lemma OMA.aux_le (A B : ℝ) (hA : 0 ≤ A) (h : A ^ 2 + B ^ 2 = 1) : A ≤ 1 := by
  nlinarith [sq_nonneg B, sq_nonneg (A - 1)]

lemma OMA.mem_bound {k : ℤ} {p : ℝ × ℝ × ℝ × ℝ} (h : p ∈ starSphere k) :
    (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 := by
  obtain ⟨hv, he⟩ := h
  exact OMA.aux_le _ _ (by positivity) he

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro p h0 hk'
    have b0 := OMA.mem_bound h0
    have bk := OMA.mem_bound hk'
    have hv := h0.1
    simp only [Int.cast_zero, mul_zero, add_zero] at b0
    have q0 : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2.1]
    have qk : (p.1 + 2 * (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2.1]
    have r0 : -1 ≤ p.1 ∧ p.1 ≤ 1 := by constructor <;> nlinarith
    have rk : -1 ≤ p.1 + 2 * (k : ℝ) ∧ p.1 + 2 * (k : ℝ) ≤ 1 := by constructor <;> nlinarith
    rcases le_abs'.mp hk with h | h
    · have : (k : ℝ) ≤ -2 := by exact_mod_cast h
      linarith
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h
      linarith
  · ext ⟨x, y, s, v⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1⟩
      have b0 := OMA.mem_bound h0
      have b1 := OMA.mem_bound h1
      have hv : 0 ≤ v := h0.1
      simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at b0 b1
      have q0 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      have qk : (x + 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      have r0 : -1 ≤ x := by nlinarith
      have rk : x + 2 ≤ 1 := by nlinarith
      have hx : x = -1 := by linarith
      subst hx
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      have hv0 : v = 0 := by nlinarith [sq_nonneg y]
      subst hy hv0
      have e := h0.2
      simp at e
      refine ⟨rfl, rfl, ?_, rfl⟩
      nlinarith [sq_nonneg s]
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩⟩
