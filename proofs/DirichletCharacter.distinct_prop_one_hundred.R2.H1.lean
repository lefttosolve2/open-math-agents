import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2

open ZetaZeros Filter Asymptotics Topology

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  set f : ℂ → ℂ := DirichletCharacter.LFunction χ with hf
  let o : ℝ → ℝ := fun T =>
    if N f T (2 * T) = 0 then 0 else 1 - min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro ε hε
    set j : ℕ := ⌈1 / ε⌉₊ + 1 with hjdef
    have hj1 : 1 ≤ j := by omega
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hjε : 1 / (j : ℝ) < ε := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (j : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
      rw [div_lt_iff₀ hjpos]
      have h3 : 1 / ε * ε = 1 := by field_simp
      nlinarith
    obtain ⟨T₀, hT₀⟩ := h j hj1
    refine ⟨T₀, fun T hT => ?_⟩
    have hjT := hT₀ T hT
    rw [Real.dist_eq, sub_zero]
    show |(if N f T (2 * T) = 0 then 0 else
      1 - min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1)| < ε
    split_ifs with hN
    · simpa using hε
    · have hNpos : (0 : ℝ) < (N f T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hjr : ((j : ℝ) - 1) * (N f T (2 * T) : ℝ) ≤ (j : ℝ) * (Nd f T (2 * T) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 hjT
        push_cast [Nat.cast_sub hj1] at this
        exact this
      have hlow : 1 - 1 / (j : ℝ) ≤ (Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ) := by
        rw [le_div_iff₀ hNpos]
        have : (1 - 1 / (j : ℝ)) * (N f T (2 * T) : ℝ)
            = ((j : ℝ) - 1) * (N f T (2 * T) : ℝ) / j := by field_simp
        rw [this, div_le_iff₀ hjpos]
        linarith
      have hmin1 : min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1 ≤ 1 := min_le_right _ _
      have hmin2 : 1 - 1 / (j : ℝ) ≤ min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1 :=
        le_min hlow (by have : (0 : ℝ) ≤ 1 / j := by positivity
                        linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro T _
    show (1 - (if N f T (2 * T) = 0 then 0 else
      1 - min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1)) * (N f T (2 * T) : ℝ)
        ≤ (Nd f T (2 * T) : ℝ)
    split_ifs with hN
    · rw [hN]; simp
    · have hNpos : (0 : ℝ) < (N f T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      rw [sub_sub_cancel]
      calc min ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) 1 * (N f T (2 * T) : ℝ)
          ≤ ((Nd f T (2 * T) : ℝ) / (N f T (2 * T) : ℝ)) * (N f T (2 * T) : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hNpos.le
        _ = (Nd f T (2 * T) : ℝ) := by field_simp
