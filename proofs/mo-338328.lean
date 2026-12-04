import OMAStatements.S_mo_338328
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-338328`: with `a = 5 / 4` and `f = g = 1_ℚ`, the fractional linear
maps `x ↦ (5 / 4) x`, `x ↦ (5 / 4) x / (1 - x)`, and `x ↦ (5 / 4) x / (1 + x)` preserve
rationality on `(0, 1 / 2)`, so `f` solves the recurrence yet oscillates between `1` and `0`
along rational and irrational sequences tending to `0⁺`. -/

open Filter Set OMA.S_mo_338328
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let f : ℝ → ℝ := fun x => if x ∈ Q then 1 else 0
  refine ⟨5 / 4, f, f, by norm_num, by norm_num, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    have h1 : (5 / 4 : ℝ) * x ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q * (4 / 5), ?_⟩
        push_cast
        linarith
      · rintro ⟨q, rfl⟩
        exact ⟨(5 / 4) * q, by push_cast; ring⟩
    have h2 : (5 / 4 : ℝ) * x / (1 - x) ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        have h1mx : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
        have hmul : (q : ℝ) * (1 - x) = (5 / 4 : ℝ) * x := (eq_div_iff h1mx).mp hq
        have hden : (5 / 4 : ℝ) + (q : ℝ) ≠ 0 := by
          intro h0
          have hq' : (q : ℝ) = -(5 / 4) := by linarith
          rw [hq'] at hmul
          linarith
        refine ⟨q / (5 / 4 + q), ?_⟩
        push_cast
        rw [div_eq_iff hden]
        linear_combination hmul
      · rintro ⟨q, rfl⟩
        exact ⟨(5 / 4) * q / (1 - q), by push_cast; ring⟩
    have h3 : (5 / 4 : ℝ) * x / (1 + x) ∈ Q ↔ x ∈ Q := by
      constructor
      · rintro ⟨q, hq⟩
        have h1px : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
        have hmul : (q : ℝ) * (1 + x) = (5 / 4 : ℝ) * x := (eq_div_iff h1px).mp hq
        have hden : (5 / 4 : ℝ) - (q : ℝ) ≠ 0 := by
          intro h0
          have hq' : (q : ℝ) = 5 / 4 := by linarith
          rw [hq'] at hmul
          linarith
        refine ⟨q / (5 / 4 - q), ?_⟩
        push_cast
        rw [div_eq_iff hden]
        linear_combination hmul
      · rintro ⟨q, rfl⟩
        exact ⟨(5 / 4) * q / (1 + q), by push_cast; ring⟩
    by_cases hxQ : x ∈ Q
    · simp only [f, if_pos hxQ, if_pos (h1.mpr hxQ), if_pos (h2.mpr hxQ), if_pos (h3.mpr hxQ)]
      ring
    · simp only [f, if_neg hxQ, if_neg (mt h1.mp hxQ), if_neg (mt h2.mp hxQ), if_neg (mt h3.mp hxQ)]
      ring
  · rintro ⟨L, hL⟩
    let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let v : ℕ → ℝ := fun n => Real.sqrt 2 * (1 / ((n : ℝ) + 1))
    have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n => by simp only [u, Set.mem_Ioi]; positivity)
    have hv0 : Tendsto v atTop (𝓝 (0 : ℝ)) := by
      simpa [v] using (tendsto_const_nhds (x := Real.sqrt 2)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hv : Tendsto v atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv0
        (Eventually.of_forall fun n => by simp only [v, Set.mem_Ioi]; positivity)
    have hfu : ∀ n : ℕ, f (u n) = 1 := fun n =>
      if_pos ⟨1 / ((n : ℚ) + 1), by push_cast; rfl⟩
    have hfv : ∀ n : ℕ, f (v n) = 0 := fun n =>
      if_neg fun ⟨q, hq⟩ => by
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        have hsq : ((q * ((n : ℚ) + 1) : ℚ) : ℝ) = Real.sqrt 2 := by
          push_cast
          rw [hq]
          dsimp only [v]
          field_simp [hne]
        exact irrational_sqrt_two ⟨q * ((n : ℚ) + 1), hsq⟩
    have hL1 : L = 1 :=
      tendsto_nhds_unique (by simpa only [Function.comp_def, hfu] using hL.comp hu) tendsto_const_nhds
    have hL0 : L = 0 :=
      tendsto_nhds_unique (by simpa only [Function.comp_def, hfv] using hL.comp hv) tendsto_const_nhds
    linarith
