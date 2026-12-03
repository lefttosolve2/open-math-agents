import OMAStatements.S_arxiv_2404_07013

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨hs0, hsT⟩ := hs
  have hp0 : 0 < 2 * H := by linarith
  -- a symmetric reduction
  have wlog1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → H ≤ 1 / 2 →
      |b ^ (2 * H) - a ^ (2 * H)| ≤ |b - a| ^ (2 * H) := by
    intro a b ha hab hH2
    have hb : 0 ≤ b := le_trans ha hab
    have h1 : b ^ (2 * H) ≤ a ^ (2 * H) + (b - a) ^ (2 * H) := by
      have := Real.rpow_add_le_add_rpow ha (by linarith : 0 ≤ b - a) hp0.le (by linarith)
      rwa [add_sub_cancel] at this
    have h2 : a ^ (2 * H) ≤ b ^ (2 * H) := Real.rpow_le_rpow ha hab hp0.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have wlog2 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → 1 / 2 < H →
      |b ^ (2 * H) - a ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |b - a| := by
    intro a b ha hab hbT hH2
    have h2 : a ^ (2 * H) ≤ b ^ (2 * H) := Real.rpow_le_rpow ha hab hp0.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun x : ℝ => x ^ (2 * H)) (2 * H * x ^ (2 * H - 1)) x := by
      intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
    have key := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := fun x : ℝ => x ^ (2 * H))
      (C := 2 * H * T ^ (2 * H - 1))
      ((Real.continuous_rpow_const hp0.le).continuousOn)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x hx).deriv]
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have : x ^ (2 * H - 1) ≤ T ^ (2 * H - 1) :=
          Real.rpow_le_rpow hx0 (by linarith [hx.2]) (by linarith)
        nlinarith)
      a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    simpa using key
  constructor
  · intro hH2
    rcases le_total s t with h | h
    · exact wlog1 s t hs0 h hH2
    · rw [abs_sub_comm, abs_sub_comm t s]; exact wlog1 t s ht0 h hH2
  · intro hH2
    rcases le_total s t with h | h
    · exact wlog2 s t hs0 h htT hH2
    · rw [abs_sub_comm, abs_sub_comm t s]; exact wlog2 t s ht0 h hsT hH2
