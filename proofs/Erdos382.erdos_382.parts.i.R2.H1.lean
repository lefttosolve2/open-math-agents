import OMAReductions.R_Erdos382_erdos_382_parts_i_R2

-- Step Erdos382.erdos_382.parts.i.R2.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.i.R2
-- Credit: @MBimrose

/-!
# Bridge: integer exponent bounds give `v - u ≤ v ^ ε`

`H2` of the reduction says that for every integer `m ≥ 1` the repeated-largest-prime condition forces
`(v - u) ^ m ≤ v` for all large `v`. `H1` — proved here — turns that into the analytic statement
asked for by the problem: for every real `ε > 0`, eventually `v - u ≤ v ^ ε`.

The only input is that `v ≥ 1`, where `x ↦ x ^ (1/m)` and `x ↦ x ^ ε` are both monotone and
`1/m ≤ ε`. No structure of the condition `LargestPrimeRepeated` is used, which is why the reduction
can state the bridge as a separate hypothesis.
-/

namespace OMA.R382I

/-- For every `ε > 0` there is `m ≥ 1` with `1 / m ≤ ε`. -/
lemma exists_one_div_le (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ (1 : ℝ) / (m : ℝ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / ε)
  have hm1 : 0 < m := by
    have : 0 < 1 / ε := by positivity
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le this hm
    exact_mod_cast this
  refine ⟨m, hm1, ?_⟩
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h1 : (1 : ℝ) ≤ ε * (m : ℝ) := by
    have h := (div_le_iff₀ hε).1 hm
    linarith
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
  rw [div_le_iff₀ hmR]
  linarith

end OMA.R382I

/-- The bridge statement `H1` of the reduction `Erdos382.erdos_382.parts.i.R2`. -/
theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R2.H1 := by
  intro H ε hε
  obtain ⟨m, hm1, hmε⟩ := OMA.R382I.exists_one_div_le ε hε
  obtain ⟨N, hN⟩ := H m hm1
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, ?_⟩
  intro v hv u hu
  have hvN : N ≤ v := le_trans (le_max_left N 1) hv
  have hv1 : 1 ≤ v := le_trans (le_max_right N 1) hv
  have hg : (v - u) ^ m ≤ v := hN v hvN u hu
  have hgm : ((v - u : ℕ) : ℝ) ^ (m : ℝ) ≤ (v : ℝ) := by
    have h1 : (((v - u) ^ m : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hg
    simpa [Nat.cast_pow, Real.rpow_natCast] using h1
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hv1)
    exact this
  have hgpos : (0 : ℝ) ≤ ((v - u : ℕ) : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  -- `v - u = ((v - u) ^ m) ^ (1 / m)`
  have hroot : ((v - u : ℕ) : ℝ) = (((v - u : ℕ) : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
    rw [← Real.rpow_mul hgpos]
    have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
      rw [mul_one_div, div_self hmne]
    rw [hmul, Real.rpow_one]
  rw [hroot]
  calc (((v - u : ℕ) : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ))
      ≤ (v : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (by positivity) hgm (by positivity)
    _ ≤ (v : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv1) hmε

