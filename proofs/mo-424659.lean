import OMAStatements.S_mo_424659

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ h1 h2 h3 h4 h5 r hr0 hr F D
  have hn : (2 : ℝ) < N := by exact_mod_cast hN
  have hS : S = 2 * (N : ℝ) / ((N : ℝ) - 2) := rfl
  have haS : a = S / 2 := rfl
  have hS2 : 2 < S := by
    rw [hS, lt_div_iff₀ (by linarith)]; linarith
  have ha1 : 1 < a := by rw [haS]; linarith
  have ha0 : 0 < a := by linarith
  have ha1' : a - 1 ≠ 0 := by linarith
  have hqS : q < S := lt_of_lt_of_le h5 (min_le_right _ _)
  have hF : F = a * (q - 2) / (a - 1) := rfl
  have hD : D = S - F := rfl
  have hDeq : D = a * (S - q) / (a - 1) := by
    rw [hD, hF]; field_simp; rw [haS]; ring
  have hDpos : 0 < D := by
    rw [hDeq]; apply div_pos (mul_pos ha0 (by linarith)) (by linarith)
  have hrk : ∀ k, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero => rw [hr0, hD]; ring
    | succ k ih =>
      rw [hr, ih, hF]
      field_simp
      ring
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    have := geom_sum_eq (ne_of_gt ha1) k
    simp only [pow_succ']
    rw [← Finset.mul_sum, this]
    ring
  refine ⟨hDpos, hgeom, ?_, ?_⟩
  · set t := 1 / a with ht
    have ht0 : Tendsto (fun k : ℕ => t ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [ht, div_lt_one ha0]; exact ha1)
    have hlim : Tendsto (fun k : ℕ => (a / (a - 1)) * (1 - t ^ k) / (F * t ^ k + D)) atTop
        (𝓝 ((a / (a - 1)) * (1 - 0) / (F * 0 + D))) := by
      apply Tendsto.div _ _ (by simp; exact ne_of_gt hDpos)
      · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub ht0)
      · exact (tendsto_const_nhds.mul ht0).add tendsto_const_nhds
    simp only [sub_zero, mul_one, mul_zero, zero_add] at hlim
    convert hlim using 1
    · funext k
      rw [hgeom, hrk]
      have hak : a ^ k * t ^ k = 1 := by rw [← mul_pow, ht, mul_one_div_cancel (ne_of_gt ha0), one_pow]
      have hak0 : a ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt ha0)
      have hden : F * t ^ k + D ≠ 0 := by
        intro h0
        have : F + a ^ k * D = a ^ k * (F * t ^ k + D) := by
          rw [mul_add, ← mul_assoc, mul_comm (a ^ k) F, mul_assoc, hak, mul_one]
        rw [h0, mul_zero] at this
        have hrpos : 0 < F + a ^ k * D := by
          rw [hF]
          have : 0 < a * (q - 2) / (a - 1) := div_pos (mul_pos ha0 (by linarith)) (by linarith)
          have : 0 < a ^ k * D := mul_pos (pow_pos ha0 k) hDpos
          linarith
        linarith
      have ht' : t ^ k = 1 / a ^ k := by rw [eq_div_iff hak0, mul_comm, hak]
      rw [ht'] at hden ⊢
      field_simp
    · field_simp
  · set t := 1 / a with ht
    have ht0 : Tendsto (fun k : ℕ => t ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [ht, div_lt_one ha0]; exact ha1)
    have hlim : Tendsto (fun k : ℕ => S / (F * t ^ k + D)) atTop (𝓝 (S / (F * 0 + D))) := by
      apply Tendsto.div tendsto_const_nhds _ (by simp; exact ne_of_gt hDpos)
      exact (tendsto_const_nhds.mul ht0).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at hlim
    convert hlim using 1
    funext k
    rw [hr0, hrk]
    have hak : a ^ k * t ^ k = 1 := by rw [← mul_pow, ht, mul_one_div_cancel (ne_of_gt ha0), one_pow]
    have hak0 : a ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt ha0)
    have ht' : t ^ k = 1 / a ^ k := by rw [eq_div_iff hak0, mul_comm, hak]
    have hFp : 0 < F := by rw [hF]; exact div_pos (mul_pos ha0 (by linarith)) (by linarith)
    have hden : F * (1 / a ^ k) + D ≠ 0 := by
      have : 0 < F * (1 / a ^ k) := mul_pos hFp (by positivity)
      linarith
    have hden2 : F + a ^ k * D ≠ 0 := by
      have : 0 < a ^ k * D := mul_pos (pow_pos ha0 k) hDpos
      linarith
    rw [ht']
    field_simp
