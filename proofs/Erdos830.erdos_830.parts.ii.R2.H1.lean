import OMAReductions.R_Erdos830_erdos_830_parts_ii_R2

open Filter Asymptotics Topology
open scoped ArithmeticFunction.sigma Classical

namespace A7E830

lemma A_eq (x : ℝ) : Erdos830.A x = (((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card : ℝ) := rfl

end A7E830

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_ii_R2.H1 := by
  intro h
  let o : ℝ → ℝ := fun x => max 0 (1 - Real.log (Erdos830.A x) / Real.log x) + 1 / x
  have hl2 := Real.log_two_gt_d9
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hmax : Tendsto (fun x : ℝ => max 0 (1 - Real.log (Erdos830.A x) / Real.log x))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set j : ℕ := ⌈2 / ε⌉₊ + 1 with hjdef
      have hj1 : 1 ≤ j := by omega
      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjε : 1 / (j : ℝ) < ε / 2 := by
        have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (j : ℝ) = (⌈2 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
        rw [div_lt_iff₀ hjpos]
        have h3 : 2 / ε * ε = 2 := by field_simp
        nlinarith
      obtain ⟨X, hX⟩ := h j hj1
      refine ⟨max (max ((X : ℝ) + 1) 2) (Real.exp (2 * Real.log 2 / ε) + 1), fun x hx => ?_⟩
      have hxX : (X : ℝ) + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
      have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
      have hxe : Real.exp (2 * Real.log 2 / ε) + 1 ≤ x := le_trans (le_max_right _ _) hx
      set m : ℕ := ⌊x⌋₊ with hm
      have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have hXm : X ≤ m := by
        have : (X : ℝ) < (m : ℝ) + 1 := by linarith
        have : X < m + 1 := by exact_mod_cast this
        omega
      have hm1 : (1 : ℝ) ≤ m := by
        have : (1 : ℝ) < (m : ℝ) + 1 := by linarith
        have : 1 < m + 1 := by exact_mod_cast this
        exact_mod_cast (show 1 ≤ m by omega)
      set c : ℕ := ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
        fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card with hc
      have hcore : m ^ (j - 1) ≤ c ^ j := hX m hXm
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | hpos
        · rw [h0, zero_pow (by omega)] at hcore
          have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
          have : 0 < m ^ (j - 1) := Nat.pow_pos hm0
          omega
        · exact hpos
      have hA : Erdos830.A x = (c : ℝ) := by rw [A7E830.A_eq]
      have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have hcorer : (m : ℝ) ^ (j - 1) ≤ (c : ℝ) ^ j := by exact_mod_cast hcore
      have hlogcore : ((j : ℝ) - 1) * Real.log m ≤ (j : ℝ) * Real.log c := by
        have := Real.log_le_log (by positivity) hcorer
        rw [Real.log_pow, Real.log_pow, Nat.cast_sub hj1] at this
        push_cast at this
        exact this
      have hlx : Real.log x ≤ Real.log 2 + Real.log m := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have hlxpos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlxbig : 2 * Real.log 2 / ε < Real.log x := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        linarith
      have hl2x : Real.log 2 / Real.log x < ε / 2 := by
        rw [div_lt_iff₀ hlxpos]
        rw [div_lt_iff₀ hε] at hlxbig
        linarith
      have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
      have hj1r : (0 : ℝ) ≤ (j : ℝ) - 1 := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      have key : (j : ℝ) * Real.log x - j * Real.log c ≤ Real.log x + j * Real.log 2 := by
        nlinarith [mul_nonneg hj1r (show 0 ≤ Real.log m - (Real.log x - Real.log 2) by linarith)]
      have hbound : 1 - Real.log c / Real.log x ≤ 1 / (j : ℝ) + Real.log 2 / Real.log x := by
        have hja : 0 < (j : ℝ) * Real.log x := mul_pos hjpos hlxpos
        have e1 : (1 - Real.log c / Real.log x) * ((j : ℝ) * Real.log x)
            = (j : ℝ) * Real.log x - j * Real.log c := by field_simp
        have e2 : (1 / (j : ℝ) + Real.log 2 / Real.log x) * ((j : ℝ) * Real.log x)
            = Real.log x + j * Real.log 2 := by field_simp
        apply le_of_mul_le_mul_right _ hja
        rw [e1, e2]
        exact key
      rw [Real.dist_eq, sub_zero, hA]
      rw [abs_of_nonneg (le_max_left _ _)]
      apply max_lt hε
      linarith
    have := hmax.add hinv
    rw [add_zero] at this
    exact this
  · obtain ⟨X, hX⟩ := h 2 (by norm_num)
    filter_upwards [eventually_ge_atTop (max ((X : ℝ) + 1) 2)] with x hx
    have hxX : (X : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    set m : ℕ := ⌊x⌋₊ with hm
    have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hXm : X ≤ m := by
      have : (X : ℝ) < (m : ℝ) + 1 := by linarith
      have : X < m + 1 := by exact_mod_cast this
      omega
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) + 1 := by linarith
      have : 1 < m + 1 := by exact_mod_cast this
      omega
    set c : ℕ := ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card with hc
    have hcore : m ^ (2 - 1) ≤ c ^ 2 := hX m hXm
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0] at hcore; simp at hcore; omega
      · exact hpos
    have hA : Erdos830.A x = (c : ℝ) := by rw [A7E830.A_eq]
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
    have hlxpos : 0 < Real.log x := Real.log_pos (by linarith)
    show x ^ (1 - (max 0 (1 - Real.log (Erdos830.A x) / Real.log x) + 1 / x)) < Erdos830.A x
    rw [hA]
    have hlt : 1 - (max 0 (1 - Real.log c / Real.log x) + 1 / x) < Real.log c / Real.log x := by
      have h1 : 1 - Real.log c / Real.log x ≤ max 0 (1 - Real.log c / Real.log x) := le_max_right _ _
      have h2 : 0 < 1 / x := by positivity
      linarith
    calc x ^ (1 - (max 0 (1 - Real.log c / Real.log x) + 1 / x))
        < x ^ (Real.log c / Real.log x) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlt
      _ = (c : ℝ) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlxpos.ne', Real.exp_log hcpos]
