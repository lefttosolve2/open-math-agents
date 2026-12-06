import OMAStatements.S_mo_311533

namespace OMA.X_mo_311533

open Real Filter Topology Stirling

/-- The difference of consecutive logarithms of the Stirling sequence at index `m + 1`. -/
noncomputable def dd (m : ℕ) : ℝ :=
  log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 2))

lemma dd_lt (m : ℕ) : dd m < 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  set x : ℝ := ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx]; push_cast
    rw [div_pow, one_pow, div_lt_one (by positivity)]
    have hm := (m.cast_nonneg : (0:ℝ) ≤ m)
    nlinarith
  have hS := log_stirlingSeq_sdiff_hasSum m
  have hG : HasSum (fun k : ℕ => x ^ (k + 1) / 3) (x / (1 - x) / 3) := by
    have h1 := ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left x).div_const 3
    have e1 : (fun i : ℕ => x * x ^ i / 3) = (fun k : ℕ => x ^ (k + 1) / 3) := by
      funext k; ring
    rw [e1, ← div_eq_mul_inv] at h1
    exact h1
  have hlt := hasSum_lt (f := fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1))
    (g := fun k : ℕ => x ^ (k + 1) / 3) (i := 1) ?_ ?_ hS hG
  · have e : x / (1 - x) / 3 = 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
      have hx' : x = 1 / (2 * (m : ℝ) + 3) ^ 2 := by
        rw [hx, div_pow, one_pow]; push_cast; ring
      have hm := (m.cast_nonneg : (0:ℝ) ≤ m)
      have hne : (1 : ℝ) - 1 / (2 * (m : ℝ) + 3) ^ 2 ≠ 0 := by
        rw [hx'] at hx1; linarith
      have hne2 : (2 * (m : ℝ) + 3) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [hx']
      rw [show (1 : ℝ) - 1 / (2 * (m : ℝ) + 3) ^ 2 =
        ((2 * (m : ℝ) + 3) ^ 2 - 1) / (2 * (m : ℝ) + 3) ^ 2 by field_simp]
      field_simp
      ring
    unfold dd
    rw [← e]
    simpa using hlt
  · intro k
    have hk : (0 : ℝ) < x ^ (k + 1) := by positivity
    have : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    show 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) ≤ x ^ (k + 1) / 3
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left hk.le (by norm_num) this
  · show 1 / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * x ^ (1 + 1) < x ^ (1 + 1) / 3
    have hk : (0 : ℝ) < x ^ (1 + 1) := by positivity
    norm_num
    nlinarith

lemma dd_gt (m : ℕ) : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) < dd m := by
  set x : ℝ := ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hS := log_stirlingSeq_sdiff_hasSum m
  have hF : HasSum (fun k : ℕ => if k = 0 then x / 3 else 0) (x / 3) := hasSum_ite_eq 0 _
  have hlt := hasSum_lt (g := fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1))
    (f := fun k : ℕ => if k = 0 then x / 3 else 0) (i := 1) ?_ ?_ hF hS
  · have e : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) ≤ x / 3 := by
      rw [hx]; push_cast
      rw [div_pow, one_pow]
      have h1 : (0 : ℝ) < 12 * ((m : ℝ) + 1) + 1 := by positivity
      have h2 : (0 : ℝ) < 12 * ((m : ℝ) + 2) + 1 := by positivity
      have h3 : (0 : ℝ) < (2 * ((m : ℝ) + 1) + 1) ^ 2 := by positivity
      rw [div_sub_div _ _ h1.ne' h2.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      nlinarith
    unfold dd
    exact lt_of_le_of_lt e hlt
  · intro k
    rcases k with _ | k
    · norm_num
      linarith
    · simp only [Nat.add_one_ne_zero, if_false]
      positivity
  · simp only [one_ne_zero, if_false]
    positivity

lemma tendsto_log : Tendsto (fun m : ℕ => log (stirlingSeq (m + 1))) atTop (𝓝 (log (√π))) := by
  have h := tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  exact (continuousAt_log (by positivity)).tendsto.comp h

lemma tendsto_inv (c : ℝ) :
    Tendsto (fun m : ℕ => 1 / (12 * ((m : ℝ) + 1) + c)) atTop (𝓝 0) := by
  have : Tendsto (fun m : ℕ => 12 * ((m : ℝ) + 1) + c) atTop atTop := by
    apply tendsto_atTop_add_const_right
    apply Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine this.inv_tendsto_atTop.congr (fun m => ?_)
  simp [one_div]

lemma upper (m : ℕ) : log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1) + 0) < log (√π) := by
  set G : ℕ → ℝ := fun m => log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1) + 0)
  have hstep : ∀ m, G m < G (m + 1) := by
    intro m
    have := dd_lt m
    simp only [G, dd] at this ⊢
    push_cast
    have e : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [e, add_zero, add_zero]
    have e2 : m + 1 + 1 = m + 2 := rfl
    rw [e2]
    linarith
  have hmono : Monotone G := monotone_nat_of_le_succ fun m => (hstep m).le
  have ht : Tendsto G atTop (𝓝 (log (√π))) := by
    have := tendsto_log.sub (tendsto_inv 0)
    rw [sub_zero] at this
    exact this
  exact lt_of_lt_of_le (hstep m) (hmono.ge_of_tendsto ht (m + 1))

lemma lower (m : ℕ) : log (√π) < log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1) + 1) := by
  set G : ℕ → ℝ := fun m => log (stirlingSeq (m + 1)) - 1 / (12 * ((m : ℝ) + 1) + 1)
  have hstep : ∀ m, G (m + 1) < G m := by
    intro m
    have := dd_gt m
    simp only [G, dd] at this ⊢
    push_cast
    have e : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [e]
    have e2 : m + 1 + 1 = m + 2 := rfl
    rw [e2]
    linarith
  have hanti : Antitone G := antitone_nat_of_succ_le fun m => (hstep m).le
  have ht : Tendsto G atTop (𝓝 (log (√π))) := by
    have := tendsto_log.sub (tendsto_inv 1)
    rw [sub_zero] at this
    exact this
  exact lt_of_le_of_lt (hanti.le_of_tendsto ht (m + 1)) (hstep m)

/-- The Stirling main term rewritten through the Stirling sequence. -/
lemma key (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + c) =
      √π * exp c * (√(2 * n) * (n / exp 1) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, exp_add, div_pow,
    ← exp_nat_mul, exp_neg]
  rw [show √(2 * π) = √2 * √π by rw [Real.sqrt_mul (by norm_num)],
    show √(2 * (n : ℝ)) = √2 * √n by rw [Real.sqrt_mul (by norm_num)]]
  rw [show (n : ℝ) * 1 = n by ring]
  field_simp

end OMA.X_mo_311533

open OMA.X_mo_311533 Real Stirling in
theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : 0 < stirlingSeq (m + 1) := stirlingSeq'_pos m
  have hden : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by positivity
  have hfac : ((m + 1).factorial : ℝ) =
      stirlingSeq (m + 1) * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by
    unfold stirlingSeq
    rw [div_mul_cancel₀ _ hden.ne']
  have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hU := upper m
  have hL := lower m
  rw [add_zero] at hU
  have hpi : 0 < √π := by positivity
  constructor
  · rw [key (m + 1) hn, hfac]
    apply mul_lt_mul_of_pos_right _ hden
    rw [← exp_log hpos, ← exp_log hpi, ← exp_add]
    apply exp_lt_exp.mpr
    rw [hc]
    linarith
  · rw [key (m + 1) hn, hfac]
    apply mul_lt_mul_of_pos_right _ hden
    rw [← exp_log hpos, ← exp_log hpi, ← exp_add]
    apply exp_lt_exp.mpr
    rw [hc]
    linarith
