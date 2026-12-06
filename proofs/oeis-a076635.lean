import OMAStatements.S_oeis_a076635

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨⟨A, hA⟩, L, hL⟩ := h 1 one_pos
  have hstep : ∀ k : ℕ, OMA.S_oeis_a076635.b 1 (k + 3)
      = |OMA.S_oeis_a076635.b 1 (k + 2)| - OMA.S_oeis_a076635.b 1 (k + 1) ^ 2 := by
    intro k
    rw [OMA.S_oeis_a076635.b] <;> simp
  have hmono : ∀ k : ℕ, A + 3 ≤ k →
      OMA.S_oeis_a076635.b 1 k ≤ OMA.S_oeis_a076635.b 1 (A + 3) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      rw [hstep j]
      have hpos := hA (j + 2) (by omega)
      rw [abs_of_pos hpos]
      nlinarith [sq_nonneg (OMA.S_oeis_a076635.b 1 (j + 1))]
  set M := OMA.S_oeis_a076635.b 1 (A + 3) with hM
  have hc : (0 : ℝ) < 1 / (2 * (|L| + 1)) := by positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hc)
  have hgt : ∀ᶠ k : ℕ in atTop,
      L - 1 < (OMA.S_oeis_a076635.b 1 k - k) / Real.log k :=
    hL.eventually (lt_mem_nhds (by linarith))
  have hbig : ∀ᶠ k : ℕ in atTop, 2 * M ≤ (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
    (((eventually_ge_atTop (A + 3)).and (hlog.and (hgt.and hbig)))).exists
  have hk3' : (3 : ℝ) ≤ (k : ℝ) := by
    have : 3 ≤ k := by omega
    exact_mod_cast this
  have hlpos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hb := hmono k hk1
  rw [lt_div_iff₀ hlpos] at hk3
  simp only [Real.norm_eq_abs, id] at hk2
  rw [abs_of_pos hlpos, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ))] at hk2
  have hLp : 0 < |L| + 1 := by positivity
  have hcc : (|L| + 1) * (1 / (2 * (|L| + 1))) = 1 / 2 := by field_simp
  have h1 : (|L| + 1) * Real.log (k : ℝ) ≤ (k : ℝ) / 2 := by
    calc (|L| + 1) * Real.log (k : ℝ)
        ≤ (|L| + 1) * (1 / (2 * (|L| + 1)) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hk2 hLp.le
      _ = ((|L| + 1) * (1 / (2 * (|L| + 1)))) * (k : ℝ) := by ring
      _ = (k : ℝ) / 2 := by rw [hcc]; ring
  have h2 : (1 - L) * Real.log (k : ℝ) ≤ (|L| + 1) * Real.log (k : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [neg_abs_le L]) hlpos.le
  linarith
