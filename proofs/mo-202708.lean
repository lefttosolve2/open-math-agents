import OMAStatements.S_mo_202708

open Filter Finset OMA.S_mo_202708
open scoped Topology BigOperators ENNReal

private theorem tsum_fin_product (v : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' a : Fin n → ℕ, ∏ i, v (a i)) = (∑' k, v k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun k (a : Fin n → ℕ) => v k * ∏ i, v (a i)), pow_succ', ← ih]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]

theorem OMA.solution : type_of% @OMA.S_mo_202708.main := by
  intro q hq hq'
  have h₁ : 0 < 1 - q := sub_pos.mpr hq'
  have h₂ : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hq' (by decide))
  let v : ℕ → ℝ := fun a => q ^ (a + 1) / (1 - q ^ 2)
  have hv : ∀ a, 0 ≤ v a := fun a => div_nonneg (pow_nonneg hq.le _) h₂.le
  have hs : Summable v := by
    unfold v
    simp_rw [pow_succ', div_eq_mul_inv, mul_assoc]
    exact ((summable_geometric_of_lt_one hq.le hq').mul_right _).mul_left _
  have hvs : ∑' a, v a = q / ((1 - q) * (1 - q ^ 2)) := by
    unfold v
    simp_rw [pow_succ', div_eq_mul_inv, mul_assoc, tsum_mul_left, tsum_mul_right]
    rw [tsum_geometric_of_lt_one hq.le hq', mul_inv_rev]
    ring
  have hbounds (n : ℕ) :
      Summable (summand (n := n) q) ∧
      (q / (1 - q ^ 2)) ^ (n+1) ≤ cyclicSum q n ∧
      cyclicSum q n ≤ (q / ((1 - q) * (1 - q ^ 2))) ^ (n+1) := by
    have hfactor (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
        0 ≤ q ^ (a i + 1) / (1 - q ^ (a i + a (i + 1) + 2)) ∧
        q ^ (a i + 1) / (1 - q ^ (a i + a (i + 1) + 2)) ≤ v (a i) := by
      have hb : q ^ (a i + a (i + 1) + 2) ≤ q ^ 2 :=
        pow_le_pow_of_le_one hq.le hq'.le (by omega)
      exact ⟨div_nonneg (pow_nonneg hq.le _) (by linarith),
        div_le_div_of_nonneg_left (pow_nonneg hq.le _) h₂ (by linarith)⟩
    have hnonneg (a : Fin (n + 1) → ℕ) : 0 ≤ summand q a :=
      prod_nonneg fun i _ => (hfactor a i).1
    have hdom (a : Fin (n + 1) → ℕ) : summand q a ≤ ∏ i, v (a i) :=
      prod_le_prod (fun i _ => (hfactor a i).1) (fun i _ => (hfactor a i).2)
    have hdomsum : (∑' a : Fin (n + 1) → ℕ, ∏ i, ENNReal.ofReal (v (a i))) =
        ENNReal.ofReal ((∑' a, v a) ^ (n + 1)) := by
      rw [tsum_fin_product (fun k => ENNReal.ofReal (v k)) (n + 1),
        ← ENNReal.ofReal_tsum_of_nonneg hv hs, ENNReal.ofReal_pow]
      exact tsum_nonneg hv
    have hdomsum' : (∑' a : Fin (n + 1) → ℕ, ENNReal.ofReal (∏ i, v (a i))) =
        ENNReal.ofReal ((∑' a, v a) ^ (n + 1)) := by
      simpa only [ENNReal.ofReal_prod_of_nonneg (fun i _ => hv _)] using hdomsum
    have hle := ENNReal.tsum_le_tsum (fun a => ENNReal.ofReal_le_ofReal (hdom a))
    rw [hdomsum'] at hle
    have hs' : Summable (summand (n := n) q) := by
      have ht := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ht
    refine ⟨hs', ?_, ?_⟩
    · have ha := hs'.le_tsum (fun _ : Fin (n + 1) => 0) (fun a _ => hnonneg a)
      simpa [summand, cyclicSum, Finset.prod_const, div_pow] using ha
    · rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs', hvs] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  refine ⟨hbounds, ?_, ?_⟩
  · intro hqsmall
    have hb : q / ((1 - q) * (1 - q ^ 2)) < 1 := (div_lt_one (mul_pos h₁ h₂)).mpr hqsmall
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.le (mul_pos h₁ h₂).le) hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp (tendsto_add_atTop_nat 1))
      (fun n => (pow_nonneg (div_nonneg hq.le h₂.le) _).trans (hbounds n).2.1)
      (fun n => (hbounds n).2.2)
  · intro hqbig
    have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h₂).mpr hqbig)
    exact tendsto_atTop_mono (fun n => (hbounds n).2.1) (hlim.comp (tendsto_add_atTop_nat 1))
