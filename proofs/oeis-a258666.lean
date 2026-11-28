import OMAStatements.S_oeis_a258666

open Filter Finset Asymptotics
open scoped Topology

namespace OMA.S_oeis_a258666

private theorem cast_sub_atTop (r : ℕ) :
    Tendsto (fun n : ℕ => ((n - r : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat r)

private theorem factor_limit (k j i : ℕ) :
    Tendsto (fun n : ℕ => ((2 * n + j - (k + 8) - i : ℕ) : ℝ) /
      ((n - 1 - j - i : ℕ) : ℝ)) atTop (𝓝 2) := by
  have hd : Tendsto (fun n : ℕ => ((n - 1 - j - i : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.sub_sub] using cast_sub_atTop (1 + j + i)
  have h := (tendsto_const_nhds (x := ((3 : ℝ) * j + i - k - 6))).div_atTop hd
  refine (show Tendsto _ atTop (𝓝 (2 : ℝ)) by simpa using h.const_add 2).congr' ?_
  filter_upwards [eventually_ge_atTop (k + j + i + 10)] with n hn
  have h₁ : k + 8 ≤ 2 * n + j := by omega
  have h₂ : i ≤ 2 * n + j - (k + 8) := by omega
  have h₃ : 1 ≤ n := by omega
  have h₄ : j ≤ n - 1 := by omega
  have h₅ : i ≤ n - 1 - j := by omega
  have h₆ : ((n - 1 - j - i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show n - 1 - j - i ≠ 0 by omega)
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃, Nat.cast_sub h₄,
    Nat.cast_sub h₅] at h₆ ⊢
  field_simp
  ring

private noncomputable def ratios (n k j : ℕ) : ℝ :=
  ∏ i ∈ range (k - j), ((2 * n + j - (k + 8) - i : ℕ) : ℝ) /
    ((n - 1 - j - i : ℕ) : ℝ)

private theorem ratios_limit (k j : ℕ) :
    Tendsto (fun n => ratios n k j) atTop (𝓝 (2 ^ (k - j))) := by
  simpa [ratios] using
    (tendsto_finsetProd (range (k - j)) (fun i _ => factor_limit k j i))

-- Pair the descending factors in the binomial coefficient with the last k - j
-- factors of the normalizing descending factorial.
private theorem ratios_bound {n k j : ℕ} (hj : j ≤ 3) (hjk : j ≤ k)
    (hk : k < n) : ‖ratios n k j‖ ≤ 2 ^ (k - j) := by
  rw [ratios, Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => by positivity)]
  calc
    _ ≤ ∏ _i ∈ range (k - j), (2 : ℝ) := by
      apply prod_le_prod (fun i _ => by positivity)
      intro i hi
      have hi' := mem_range.mp hi
      have hd : (0 : ℝ) < ((n - 1 - j - i : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - 1 - j - i by omega)
      apply (div_le_iff₀ hd).2
      exact_mod_cast (show 2 * n + j - (k + 8) - i ≤ 2 * (n - 1 - j - i) by omega)
    _ = _ := by simp

private theorem inv_desc_limit {j : ℕ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((n - 1).descFactorial j : ℝ)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  refine tendsto_atTop_mono' _ ?_ (cast_sub_atTop 1)
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  have hs := Nat.descFactorial_mul_descFactorial (n := n - 1) (k := 1) (m := j)
    (show 1 ≤ j by omega)
  have hp' : 0 < (n - 1 - 1).descFactorial (j - 1) :=
    Nat.descFactorial_pos.mpr (by omega)
  exact_mod_cast (calc
    n - 1 = (n - 1).descFactorial 1 := by simp
    _ ≤ (n - 1 - 1).descFactorial (j - 1) * (n - 1).descFactorial 1 :=
      Nat.le_mul_of_pos_left _ hp'
    _ = _ := hs)

private noncomputable def term (n j k : ℕ) : ℝ :=
  if k < n ∧ k + 4 - n ≤ j ∧ j ≤ k then
    ((-1 : ℝ) ^ k * (Nat.choose (6 - j) j : ℝ) / ((k - j).factorial : ℝ)) *
      ratios n k j * ((n - 1).descFactorial j : ℝ)⁻¹
  else 0

private theorem term_eq {n j k : ℕ} (h : k < n ∧ k + 4 - n ≤ j ∧ j ≤ k) :
    term n j k = (-1 : ℝ) ^ k * (Nat.choose (6 - j) j : ℝ) *
      (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ) /
      ((n - 1).descFactorial k : ℝ) := by
  have hm := Nat.descFactorial_mul_descFactorial (n := n - 1) h.2.2
  have hc := Nat.descFactorial_eq_factorial_mul_choose (2 * n + j - (k + 8)) (k - j)
  have hm' := congrArg (fun x : ℕ => (x : ℝ)) hm
  have hc' := congrArg (fun x : ℕ => (x : ℝ)) hc
  push_cast at hm' hc'
  rw [term, if_pos h, ratios, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range, hc', ← hm']
  have hf : ((k - j).factorial : ℝ) ≠ 0 := by positivity
  have hd : ((n - 1 - j).descFactorial (k - j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k - j ≤ n - 1 - j)).ne'
  have hj : ((n - 1).descFactorial j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : j ≤ n - 1)).ne'
  field_simp

private theorem term_limit (j k : ℕ) :
    Tendsto (fun n => term n j k) atTop
      (𝓝 (if j = 0 then (-2 : ℝ) ^ k / (k.factorial : ℝ) else 0)) := by
  by_cases hj : j = 0
  · subst j
    have ht := (ratios_limit k 0).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))
    have he : (-1 : ℝ) ^ k / (k.factorial : ℝ) * 2 ^ (k - 0) =
        (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Nat.sub_zero, show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
      ring
    rw [← he]
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 4)] with n hn
    have h : k < n ∧ k + 4 - n ≤ 0 ∧ 0 ≤ k := by omega
    simp [term, h]
  · rw [if_neg hj]
    by_cases hjk : j ≤ k
    · have ht := ((ratios_limit k j).const_mul
          ((-1 : ℝ) ^ k * (Nat.choose (6 - j) j : ℝ) / ((k - j).factorial : ℝ))).mul
          (inv_desc_limit (Nat.pos_of_ne_zero hj))
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 4)] with n hn
      have h : k < n ∧ k + 4 - n ≤ j ∧ j ≤ k := by omega
      simp [term, h]
    · simp [term, hjk]

private theorem desc_one_le {m j : ℕ} (h : j ≤ m) :
    (1 : ℝ) ≤ (m.descFactorial j : ℝ) := by
  exact_mod_cast (Nat.descFactorial_pos.mpr h)

private theorem term_bound {j : ℕ} (hj : j ≤ 3) (n k : ℕ) :
    ‖term n j k‖ ≤ (Nat.choose (6 - j) j : ℝ) * (2 ^ (k - j) / ((k - j).factorial : ℝ)) := by
  unfold term
  split_ifs with h
  · have hi := desc_one_le (show j ≤ n - 1 by omega)
    have hinv : ‖((n - 1).descFactorial j : ℝ)⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity), inv_le_one_iff₀]
      exact Or.inr hi
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow]
    simp only [norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast]
    calc
      _ ≤ (Nat.choose (6 - j) j : ℝ) / ((k - j).factorial : ℝ) *
          2 ^ (k - j) * 1 := by
        gcongr
        exact ratios_bound hj h.2.2 h.1
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

-- The bound is a shifted exponential series, so the finite cutoffs can grow with n.
private theorem sum_term_limit {j : ℕ} (hj : j ≤ 3) :
    Tendsto (fun n => ∑' k, term n j k) atTop
      (𝓝 (if j = 0 then Real.exp (-2) else 0)) := by
  have hs : Summable (fun k : ℕ => (Nat.choose (6 - j) j : ℝ) *
      (2 ^ (k - j) / ((k - j).factorial : ℝ))) := by
    apply Summable.mul_left
    apply (summable_nat_add_iff j).mp
    simpa only [Nat.add_sub_cancel] using Real.summable_pow_div_factorial 2
  have ht := tendsto_tsum_of_dominated_convergence hs (term_limit j)
    (Eventually.of_forall fun n k => term_bound hj n k)
  convert ht using 1
  split_ifs with h
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · simp

private theorem normalized_a :
    Tendsto (fun n => (a n : ℝ) / ((n - 1).factorial : ℝ)) atTop (𝓝 (Real.exp (-2))) := by
  have ht := tendsto_finsetSum (range 4) (fun j hj =>
    sum_term_limit (show j ≤ 3 by have := mem_range.mp hj; omega))
  have hs : (∑ j ∈ range 4, if j = 0 then Real.exp (-2) else 0) = Real.exp (-2) := by
    simp
  rw [hs] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have ha : ¬ n ≤ 4 := by omega
  simp only [a, if_neg ha, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  have hsum (j : ℕ) : (∑' k, term n j k) = ∑ k ∈ range n, term n j k := by
    apply tsum_eq_sum
    intro k hk
    have hkn : ¬ k < n := fun h => hk (mem_range.mpr h)
    simp [term, hkn]
  simp_rw [hsum]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hsub : Icc (k + 4 - n) (min k 3) ⊆ range 4 := by
    intro j hj
    have := (mem_Icc.mp hj).2
    rw [le_min_iff] at this
    exact mem_range.mpr (by omega)
  have hzero : ∀ j ∈ range 4, j ∉ Icc (k + 4 - n) (min k 3) → term n j k = 0 := by
    intro j hj hnj
    have hj' := mem_range.mp hj
    have h : ¬ (k < n ∧ k + 4 - n ≤ j ∧ j ≤ k) := by
      intro hh
      exact hnj (mem_Icc.mpr ⟨hh.2.1, le_min hh.2.2 (by omega)⟩)
    exact if_neg h
  rw [← sum_subset hsub hzero]
  simp_rw [mul_sum, sum_div]
  apply sum_congr rfl
  · intro j hj
    have hj' := mem_Icc.mp hj
    have h : k < n ∧ k + 4 - n ≤ j ∧ j ≤ k := ⟨hk', hj'.1, le_trans hj'.2 (min_le_left _ _)⟩
    rw [term_eq h]
    have hf := congrArg (fun x : ℕ => (x : ℝ))
      (Nat.factorial_mul_descFactorial (n := n - 1) (k := k) (by omega))
    push_cast at hf
    rw [show n - 1 - k = n - k - 1 by omega] at hf
    rw [← hf]
    have hfac : ((n - k - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]

private noncomputable def correction (n k : ℕ) : ℝ :=
  if k ∈ Icc 1 (n - 1) then (-1 : ℝ) ^ k /
    ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)) else 0

private theorem correction_limit :
    Tendsto (fun n => ∑ k ∈ Icc 1 (n - 1), (-1 : ℝ) ^ k /
      ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))) atTop (𝓝 0) := by
  have hl (k : ℕ) : Tendsto (fun n => correction n k) atTop (𝓝 0) := by
    by_cases hk : 0 < k
    · have h := (inv_desc_limit hk).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hm : k ∈ Icc 1 (n - 1) := mem_Icc.mpr ⟨hk, by omega⟩
      simp [correction, hm, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    · have : k = 0 := by omega
      subst k
      simp [correction]
  have hb (n k : ℕ) : ‖correction n k‖ ≤ (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    unfold correction
    split_ifs with h
    · have hp := desc_one_le (mem_Icc.mp h).2
      simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Real.norm_natCast]
      gcongr
      simpa using mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ k.factorial)
    · simp
  have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial 1) hl
    (Eventually.of_forall fun n k => hb n k)
  rw [tsum_zero] at ht
  refine ht.congr fun n => ?_
  rw [tsum_eq_sum (s := Icc 1 (n - 1)) (fun k hk => by simp [correction, hk])]
  exact sum_congr rfl fun k hk => by simp [correction, hk]

private theorem normalized_asym :
    Tendsto (fun n => asym n / ((n - 1).factorial : ℝ)) atTop (𝓝 (Real.exp (-2))) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop :=
    (cast_sub_atTop 2).congr' <| (eventually_ge_atTop 2).mono fun n hn => by
      exact Nat.cast_sub hn
  have hr := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hd).const_add (1 : ℝ)
  rw [add_zero] at hr
  have ht := (hr.const_mul (Real.exp (-2))).mul (correction_limit.const_add 1)
  simp only [mul_one, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hp : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [asym, hf]
  field_simp
  ring

end OMA.S_oeis_a258666

open OMA.S_oeis_a258666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a258666.main := by
  apply isEquivalent_of_tendsto_one
  have h := normalized_a.div normalized_asym (Real.exp_ne_zero _)
  rw [div_self (Real.exp_ne_zero _)] at h
  refine h.congr fun n => ?_
  have hp : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hp _ _
