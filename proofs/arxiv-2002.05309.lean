import OMAStatements.S_arxiv_2002_05309

-- Problem: arxiv-2002.05309
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309.main := by
  intro E F _ _ _ _ X Y f μ lam hμ hlam hconv hconc xs x₀ x₁ u₀ u₁ ys y₀ y₁ v₀ v₁ hxs hys
    hx₀ hx₁ hy₀ hy₁ hu₀ hu₁ hv₀ hv₁ hsx hsy hmin₀ hmin₁ hmax₀ hmax₁
  have aux : ∀ gu gx c : ℝ, gu ≤ gx →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → gu ≤ t * gx + (1 - t) * gu - t * (1 - t) * c) →
      gu + c ≤ gx := by
    intro gu gx c hle h
    by_contra hcon
    push Not at hcon
    have hcpos : 0 < c := by linarith
    have hεpos : 0 < gu + c - gx := by linarith
    have ht0 : 0 < (gu + c - gx) / (2 * c) := by positivity
    have ht1 : (gu + c - gx) / (2 * c) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have key := h _ ht0 ht1
    obtain ⟨t, ht⟩ : ∃ t, t = (gu + c - gx) / (2 * c) := ⟨_, rfl⟩
    rw [← ht] at key ht0 ht1
    have htc : t * (2 * c) = gu + c - gx := by
      rw [ht]
      field_simp
    have h2 : t * (t * (2 * c)) = t * (gu + c - gx) := by rw [htc]
    nlinarith [mul_pos ht0 hεpos, h2]
  have hB : f u₁ y₁ + μ / 2 * ‖x₀ - u₁‖ ^ 2 ≤ f x₀ y₁ := by
    obtain ⟨hcX, hin⟩ := hconv y₁ hy₁
    refine aux _ _ _ (hmin₁ x₀ hx₀) (fun t ht0 ht1 => ?_)
    have h1t : (0 : ℝ) ≤ 1 - t := by linarith
    have hmem := hcX hx₀ hu₁ ht0.le h1t (by ring)
    have k := hin hx₀ hu₁ ht0.le h1t (by ring)
    have hm := hmin₁ _ hmem
    simp only [smul_eq_mul] at k
    linarith
  have hA : f x₁ y₀ + lam / 2 * ‖y₀ - v₁‖ ^ 2 ≤ f x₁ v₁ := by
    obtain ⟨hcY, hin⟩ := hconc x₁ hx₁
    have h := aux (-f x₁ v₁) (-f x₁ y₀) (lam / 2 * ‖y₀ - v₁‖ ^ 2)
      (by linarith [hmax₁ y₀ hy₀]) (fun t ht0 ht1 => ?_)
    · linarith
    · have h1t : (0 : ℝ) ≤ 1 - t := by linarith
      have hmem := hcY hy₀ hv₁ ht0.le h1t (by ring)
      have k := hin hy₀ hv₁ ht0.le h1t (by ring)
      have hm := hmax₁ _ hmem
      simp only [smul_eq_mul] at k
      linarith
  have h0a := hmax₀ y₁ hy₁
  have h0b := hmin₀ x₁ hx₁
  have e1 : ‖u₁ - x₀‖ = ‖x₀ - u₁‖ := norm_sub_rev _ _
  have e2 : ‖v₁ - y₀‖ = ‖y₀ - v₁‖ := norm_sub_rev _ _
  rw [e1, e2]
  have p1 : 0 ≤ μ / 4 * ‖x₀ - u₁‖ ^ 2 := by positivity
  have p2 : 0 ≤ lam / 4 * ‖y₀ - v₁‖ ^ 2 := by positivity
  linarith
