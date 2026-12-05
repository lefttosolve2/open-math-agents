import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

/-!
Proof of `DirichletCharacter.simple_prop_one_hundred.R2.H1`: integer ratio bounds
`(j - 1) * N(T, 2T) ≤ j * Ns(T, 2T)` for every `j ≥ 1` imply `(1 - o(T)) * N(T, 2T) ≤ Ns(T, 2T)`
with `o = o(1)` via `o(T) = max (1 - Ns(T, 2T) / N(T, 2T)) 0` (and `0` when `N(T, 2T) = 0`).
-/

open ZetaZeros Filter Asymptotics

theorem OMA.solution :
    OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  let a : ℝ → ℕ := fun T => N (DirichletCharacter.LFunction χ) T (2 * T)
  let b : ℝ → ℕ := fun T => Ns (DirichletCharacter.LFunction χ) T (2 * T)
  let o : ℝ → ℝ := fun T => if a T = 0 then 0 else max (1 - (b T : ℝ) / (a T : ℝ)) 0
  have ho_nonneg : ∀ T, 0 ≤ o T := by
    intro T
    dsimp only [o]
    split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set j : ℕ := Nat.ceil (1 / c) + 1
    have hj1 : 1 ≤ j := Nat.le_add_left 1 _
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjc : 1 / (j : ℝ) ≤ c := by
      have h1 : 1 / c ≤ (j : ℝ) := by
        calc (1 / c : ℝ) ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
          _ ≤ (Nat.ceil (1 / c) : ℝ) + 1 := by linarith
          _ = (j : ℝ) := by push_cast [j]; rfl
      rw [div_le_iff₀ hjpos]
      have h2 := (div_le_iff₀ hc).mp h1
      linarith
    obtain ⟨T₀, hT₀⟩ := h j hj1
    refine Filter.eventually_atTop.mpr ⟨T₀, fun T hT => ?_⟩
    rw [Real.norm_of_nonneg (ho_nonneg T), Pi.one_apply, norm_one, mul_one]
    dsimp only [o]
    split_ifs with ha0
    · exact hc.le
    · have hapos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
      have hnat : (j - 1) * a T ≤ j * b T := hT₀ T hT
      have hreal : ((j : ℝ) - 1) * (a T : ℝ) ≤ (j : ℝ) * (b T : ℝ) := by
        have hcast : (((j - 1) * a T : ℕ) : ℝ) ≤ ((j * b T : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Nat.cast_mul, Nat.cast_sub hj1] using hcast
      have hsub : 1 - (b T : ℝ) / (a T : ℝ) ≤ 1 / (j : ℝ) := by
        have h1 : (1 - 1 / (j : ℝ)) * (a T : ℝ) ≤ (b T : ℝ) := by
          have h2 : ((j : ℝ) - 1) * (a T : ℝ) / (j : ℝ) ≤ (b T : ℝ) :=
            (div_le_iff₀ hjpos).mpr (by linarith)
          have h3 : (1 - 1 / (j : ℝ)) * (a T : ℝ) = ((j : ℝ) - 1) * (a T : ℝ) / (j : ℝ) := by
            field_simp
          linarith
        have hba : 1 - 1 / (j : ℝ) ≤ (b T : ℝ) / (a T : ℝ) :=
          (le_div_iff₀ hapos).mpr h1
        linarith
      exact max_le (hsub.trans hjc) hc.le
  · intro T _
    change (1 - o T) * (a T : ℝ) ≤ (b T : ℝ)
    dsimp only [o]
    split_ifs with ha0
    · rw [ha0, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hapos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
      have hle : 1 - (b T : ℝ) / (a T : ℝ) ≤ max (1 - (b T : ℝ) / (a T : ℝ)) 0 :=
        le_max_left _ _
      have h1 : 1 - max (1 - (b T : ℝ) / (a T : ℝ)) 0 ≤ (b T : ℝ) / (a T : ℝ) := by linarith
      calc (1 - max (1 - (b T : ℝ) / (a T : ℝ)) 0) * (a T : ℝ)
          ≤ ((b T : ℝ) / (a T : ℝ)) * (a T : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hapos.le
        _ = (b T : ℝ) := div_mul_cancel₀ _ hapos.ne'
