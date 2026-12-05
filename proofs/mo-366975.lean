import OMAStatements.S_mo_366975

theorem OMA.solution : type_of% @OMA.S_mo_366975.main := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have mem : ∀ a b c : ℝ, |a| < ε → |b| < ε → |c| < ε →
      ((a, b, c) : OMA.S_mo_366975.Minkowski) ∈ U := by
    intro a b c ha hb hc
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_lt ha (max_lt hb hc)
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  have hε' : ε = 10 * η := by rw [hη]; ring
  have ab : ∀ x : ℝ, 0 ≤ x → x ≤ 5 * η → |x| < ε := by
    intro x h0 h1; rw [abs_of_nonneg h0]; linarith
  have ab' : ∀ x : ℝ, x ≤ 0 → -(5 * η) ≤ x → |x| < ε := by
    intro x h0 h1; rw [abs_of_nonpos h0]; linarith
  have m0 : |(0:ℝ)| < ε := by simpa using hε
  have hp := mem 0 (-(3 * η)) 0 m0 (ab' _ (by linarith) (by linarith)) m0
  have hq := mem 0 (3 * η) 0 m0 (ab _ (by linarith) (by linarith)) m0
  have hr1 := mem (3 * η) 0 0 (ab _ (by linarith) (by linarith)) m0 m0
  have hr2 := mem (5 * η) 0 (4 * η) (ab _ (by linarith) (by linarith)) m0
    (ab _ (by linarith) (by linarith))
  refine ⟨_, hp, _, hq, ⟨_, hr1, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
  · refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
  · rintro ⟨⟨t, x, y⟩, -, ⟨h1, h2⟩, ⟨-, h4⟩, hj⟩
    have c1 : OMA.S_mo_366975.causal (0, -(3 * η), 0) (3 * η, 0, 0) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
    have c2 : OMA.S_mo_366975.causal (0, 3 * η, 0) (3 * η, 0, 0) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
    have c3 : OMA.S_mo_366975.causal (0, -(3 * η), 0) (5 * η, 0, 4 * η) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
    have c4 : OMA.S_mo_366975.causal (0, 3 * η, 0) (5 * η, 0, 4 * η) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> nlinarith
    obtain ⟨a1, a2⟩ := hj _ hr1 c1 c2
    obtain ⟨b1, b2⟩ := hj _ hr2 c3 c4
    simp only at h1 h2 h4 a1 a2 b1 b2
    have ht : t = 3 * η := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst ht
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy
    nlinarith
