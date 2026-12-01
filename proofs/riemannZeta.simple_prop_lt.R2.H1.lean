import OMAReductions.R_riemannZeta_simple_prop_lt_R2

/-!
Proof of `riemannZeta.simple_prop_lt.R2.H1`:
bridge from rational sequence bounds on `Ns(T, 2T) / N(T, 2T)` to an `o(1)` error term.
-/

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  rintro ⟨a, b, hb, hc, hj⟩
  let c : ℝ := (a : ℝ) / (b : ℝ)
  let o : ℝ → ℝ := fun T =>
    if ZetaZeros.N riemannZeta T (2 * T) = 0 then 0
    else max 0 (c - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ) / (ZetaZeros.N riemannZeta T (2 * T) : ℝ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ho_nonneg : ∀ T : ℝ, 0 ≤ o T := by
    intro T
    dsimp only [o]
    split_ifs
    · exact le_refl 0
    · exact le_max_left _ _
  refine ⟨c, hc, o, ?_, ?_⟩
  · refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    let j : ℕ := ⌈ε⁻¹⌉₊ + 1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hj_inv : (1 : ℝ) / (j : ℝ) ≤ ε := by
      rw [div_le_iff₀ hj_pos]
      have h1 : ε⁻¹ ≤ (j : ℝ) :=
        (Nat.le_ceil ε⁻¹).trans (by exact_mod_cast Nat.le_succ ⌈ε⁻¹⌉₊)
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ ≤ (j : ℝ) * ε := mul_le_mul_of_nonneg_right h1 hε.le
        _ = ε * (j : ℝ) := mul_comm _ _
    rcases hj j (Nat.le_add_left 1 _) with ⟨T₀, hT₀⟩
    refine Filter.eventually_atTop.mpr ⟨T₀, fun T hT => ?_⟩
    have ho_le : o T ≤ (1 : ℝ) / (j : ℝ) := by
      dsimp only [o]
      split_ifs with hN0
      · positivity
      · refine max_le (by positivity) ?_
        set Nv : ℕ := ZetaZeros.N riemannZeta T (2 * T)
        set Nsv : ℕ := ZetaZeros.Ns riemannZeta T (2 * T)
        have hNv_pos : (0 : ℝ) < (Nv : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hnat : j * a * Nv ≤ j * b * Nsv + b * Nv := hT₀ T hT
        have hr : (j : ℝ) * (a : ℝ) * (Nv : ℝ) ≤
            (j : ℝ) * (b : ℝ) * (Nsv : ℝ) + (b : ℝ) * (Nv : ℝ) := by
          exact_mod_cast hnat
        have hpos_prod : (0 : ℝ) < (j : ℝ) * (b : ℝ) * (Nv : ℝ) := by positivity
        refine le_of_mul_le_mul_right ?_ hpos_prod
        have lhs_eq : (c - (Nsv : ℝ) / (Nv : ℝ)) * ((j : ℝ) * (b : ℝ) * (Nv : ℝ)) =
            (j : ℝ) * (a : ℝ) * (Nv : ℝ) - (j : ℝ) * (b : ℝ) * (Nsv : ℝ) := by
          dsimp only [c]
          field_simp
        have rhs_eq : ((1 : ℝ) / (j : ℝ)) * ((j : ℝ) * (b : ℝ) * (Nv : ℝ)) =
            (b : ℝ) * (Nv : ℝ) := by
          field_simp
        rw [lhs_eq, rhs_eq]
        linarith
    rw [Real.norm_of_nonneg (ho_nonneg T)]
    simpa using ho_le.trans hj_inv
  · intro T _
    dsimp only [o]
    split_ifs with hN0
    · rw [hN0]
      simp
    · set Nv : ℕ := ZetaZeros.N riemannZeta T (2 * T)
      set Nsv : ℕ := ZetaZeros.Ns riemannZeta T (2 * T)
      have hNv_pos : (0 : ℝ) < (Nv : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hdiff_le : c - max 0 (c - (Nsv : ℝ) / (Nv : ℝ)) ≤ (Nsv : ℝ) / (Nv : ℝ) := by
        linarith [le_max_right (0 : ℝ) (c - (Nsv : ℝ) / (Nv : ℝ))]
      calc (c - max 0 (c - (Nsv : ℝ) / (Nv : ℝ))) * (Nv : ℝ)
          ≤ ((Nsv : ℝ) / (Nv : ℝ)) * (Nv : ℝ) := mul_le_mul_of_nonneg_right hdiff_le hNv_pos.le
        _ = (Nsv : ℝ) := div_mul_cancel₀ _ hNv_pos.ne'
