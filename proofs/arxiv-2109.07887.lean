import OMAStatements.S_arxiv_2109_07887

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi k₁ k₂
  have identity (x y : V) : R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    have h₁ := k₁ x (J y) x (J y)
    rw [complex] at h₁
    simp only [map_neg, LinearMap.neg_apply] at h₁
    have h₂ := k₂ y x x y
    have h₃ := skew₁ y x x y
    linarith [bianchi x (J x) y (J y)]
  have dep (x : V) (c : ℝ) : R x (c • x) x (c • x) = 0 := by
    have hx : R x x x x = 0 := by linarith [skew₁ x x x x]
    simp [map_smul, LinearMap.smul_apply, hx]
  have weak (h : ∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0)
      (x y : V) (hx : x ≠ 0) : R x y x y ≤ 0 := by
    by_cases hd : ∃ a : ℝ, y = a • x
    · obtain ⟨a,rfl⟩ := hd
      exact (dep x a).le
    · exact h x y hx hd
  constructor
  · intro h x y hx hy
    rw [identity]
    exact add_nonpos (weak h _ _ hx) (weak h _ _ hx)
  · intro h x y hx hy
    have nonpos := weak (fun x y hx hxy => (h x y hx hxy).le)
    rw [identity]
    by_cases hd : ∃ a : ℝ, y = a • x
    · obtain ⟨a,ha⟩ := hd
      have ha0 : a ≠ 0 := by intro hz; simp [ha,hz] at hy
      have independent : ¬ ∃ c : ℝ, J y = c • x := by
        rintro ⟨c,hc⟩
        have he : J y = (c/a) • y := by rw [hc,ha,smul_smul,div_mul_cancel₀ _ ha0]
        have hh := complex y
        rw [he,map_smul,he,smul_smul] at hh
        have zz : ((c/a)*(c/a)+1) • y = 0 := by rw [add_smul,one_smul,hh,neg_add_cancel]
        rcases smul_eq_zero.mp zz with hh|hh
        · nlinarith [sq_nonneg (c/a)]
        · exact hy hh
      exact add_neg_of_nonpos_of_neg (nonpos _ _ hx) (h _ _ hx independent)
    · exact add_neg_of_neg_of_nonpos (h _ _ hx hd) (nonpos _ _ hx)
