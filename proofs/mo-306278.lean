import OMAStatements.S_mo_306278

open Filter Topology

namespace OMA.S_mo_306278_Proof

private lemma two_pi_gt_two : (2 : ℝ) < 2 * Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h : (2 : ℝ) < 2 ^ 2 := by norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr h

private theorem main_proof : ¬ OMA.S_mo_306278.PalaisSmale OMA.S_mo_306278.F OMA.S_mo_306278.gradF := by
  intro hps
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_gt2 : (2 : ℝ) < 2 * Real.pi := two_pi_gt_two
  let a : ℝ := -(1 / (2 * Real.pi))
  let b : ℝ := -(Real.sqrt 2 / (2 * Real.pi))
  have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : 1 / (2 * Real.pi) ≤ 1 := (div_le_one h2pi_pos).mpr (by linarith)
    have h0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : Real.sqrt 2 / (2 * Real.pi) ≤ 1 :=
      (div_le_one h2pi_pos).mpr (le_of_lt (sqrt_two_lt_two.trans h2pi_gt2))
    have h0 : 0 ≤ Real.sqrt 2 / (2 * Real.pi) := by positivity
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let x₀ : ℝ := Real.arccos a / (2 * Real.pi)
  let y₀ : ℝ := Real.arccos b / (2 * Real.pi)
  have hcos_x₀ : Real.cos (2 * Real.pi * x₀) = a := by
    dsimp [x₀]
    rw [mul_div_cancel₀ _ (ne_of_gt h2pi_pos), Real.cos_arccos ha_mem.1 ha_mem.2]
  have hcos_y₀ : Real.cos (2 * Real.pi * y₀) = b := by
    dsimp [y₀]
    rw [mul_div_cancel₀ _ (ne_of_gt h2pi_pos), Real.cos_arccos hb_mem.1 hb_mem.2]
  let seq : ℕ → ℝ × ℝ := fun n => (x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ), y₀ + (n : ℝ))
  have hgrad : ∀ n : ℕ, OMA.S_mo_306278.gradF (seq n) = 0 := by
    intro n
    dsimp only [OMA.S_mo_306278.gradF, seq]
    apply Prod.ext
    · have h1 : 2 * Real.pi * (x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) =
          2 * Real.pi * x₀ + ((-⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, Real.cos_add_int_mul_two_pi, hcos_x₀]
      dsimp [a]
      field_simp [ne_of_gt h2pi_pos]
      ring
    · have h2 : 2 * Real.pi * (y₀ + (n : ℝ)) =
          2 * Real.pi * y₀ + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h2, Real.cos_add_int_mul_two_pi, hcos_y₀]
      dsimp [b]
      field_simp [ne_of_gt h2pi_pos]
      ring
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, |OMA.S_mo_306278.F (seq n)| ≤ C := by
    refine ⟨|x₀| + Real.sqrt 2 * |y₀| + 3, fun n => ?_⟩
    dsimp only [OMA.S_mo_306278.F, seq]
    have hfl1 : (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) ≤ Real.sqrt 2 * (n : ℝ) := Int.floor_le _
    have hfl2 : Real.sqrt 2 * (n : ℝ) < (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hsin1 : |Real.sin (2 * Real.pi * (x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)))| ≤ 1 :=
      Real.abs_sin_le_one _
    have hsin2 : |Real.sin (2 * Real.pi * (y₀ + (n : ℝ)))| ≤ 1 := Real.abs_sin_le_one _
    have hrew : x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) + Real.sqrt 2 * (y₀ + (n : ℝ)) =
        x₀ + Real.sqrt 2 * y₀ + (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) := by ring
    rw [hrew]
    have habs_frac : |Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h1 := abs_add_le (x₀ + Real.sqrt 2 * y₀ + (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) +
      Real.sin (2 * Real.pi * (x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))))
      (Real.sin (2 * Real.pi * (y₀ + (n : ℝ))))
    have h2 := abs_add_le (x₀ + Real.sqrt 2 * y₀ + (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)))
      (Real.sin (2 * Real.pi * (x₀ - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))))
    have h3 := abs_add_le (x₀ + Real.sqrt 2 * y₀)
      (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))
    have h4 := abs_add_le x₀ (Real.sqrt 2 * y₀)
    have h5 : |Real.sqrt 2 * y₀| = Real.sqrt 2 * |y₀| := by
      rw [abs_mul, abs_of_nonneg hsq0]
    linarith
  have htend : Tendsto (fun n : ℕ => OMA.S_mo_306278.gradF (seq n)) atTop (𝓝 0) := by
    simp_rw [hgrad]
    exact tendsto_const_nhds
  obtain ⟨φ, hφ_mono, y, hy⟩ := hps seq hbdd htend
  have hy2 : Tendsto (fun n : ℕ => y₀ + (φ n : ℝ)) atTop (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp hy
  have hlt : ∀ᶠ n in atTop, y₀ + (φ n : ℝ) < y.2 + 1 :=
    hy2.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  let M : ℕ := max N (Nat.ceil (max 0 (y.2 + 1 - y₀)) + 1)
  have hMN : N ≤ M := le_max_left _ _
  have hM_bound := hN M hMN
  have hφ_ge : M ≤ φ M := hφ_mono.id_le M
  have hM_ge : y.2 + 1 - y₀ < (M : ℝ) := by
    have h1 : (Nat.ceil (max 0 (y.2 + 1 - y₀)) + 1 : ℕ) ≤ M := le_max_right _ _
    have h2 : max 0 (y.2 + 1 - y₀) ≤ (Nat.ceil (max 0 (y.2 + 1 - y₀)) : ℝ) := Nat.le_ceil _
    have h3 : y.2 + 1 - y₀ ≤ max 0 (y.2 + 1 - y₀) := le_max_right _ _
    have h4 : ((Nat.ceil (max 0 (y.2 + 1 - y₀)) : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hφ_real : (M : ℝ) ≤ (φ M : ℝ) := by exact_mod_cast hφ_ge
  linarith

end OMA.S_mo_306278_Proof

theorem OMA.solution : type_of% @OMA.S_mo_306278.main :=
  OMA.S_mo_306278_Proof.main_proof
