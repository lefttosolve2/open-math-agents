import OMAStatements.S_arxiv_2309_05473

open Real Filter Topology OMA.S_arxiv_2309_05473

lemma log_fact_eq (n : ℕ) (hn : n ≠ 0) :
    log (n.factorial : ℝ) = (log (Stirling.stirlingSeq n) - log √π) + 1 / 2 * log π
      + 1 / 2 * (log 2 + log n) + n * (log n - 1) := by
  have h := Stirling.log_stirlingSeq_formula n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [log_div hn' (exp_pos 1).ne', log_exp, log_mul two_ne_zero hn'] at h
  rw [log_sqrt pi_pos.le]
  linarith

lemma tendsto_mul_right' {m : ℕ} (hm : 0 < m) : Tendsto (fun k : ℕ => k * m) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id

lemma tendsto_mul_left' {m : ℕ} (hm : 0 < m) : Tendsto (fun k : ℕ => m * k) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05473.main := by
  intro N w hN hw
  refine ⟨fun d hd => by simp [c, hd], ?_⟩
  have hA : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set S : ℕ → ℝ := fun n => log (Stirling.stirlingSeq n) - log √π with hSdef
  have hS : Tendsto S atTop (𝓝 0) := by
    have := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
      (Real.sqrt_ne_zero'.2 pi_pos)).sub_const (log √π)
    simpa using this
  have hlim : Tendsto (fun k : ℕ => S (k * ∑ i, w i) - ∑ i, S (w i * k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => S (k * ∑ i, w i)) atTop (𝓝 0) :=
      hS.comp (tendsto_mul_right' hA)
    have h2 : Tendsto (fun k : ℕ => ∑ i, S (w i * k)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin N))
        (fun i _ => hS.comp (tendsto_mul_left' (hw i)))
      simpa using this
    simpa using h1.sub h2
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hAR : (0 : ℝ) < ∑ i, (w i : ℝ) := by exact_mod_cast hA
  have hdiv : k * (∑ i, w i) / ∑ i, w i = k := Nat.mul_div_cancel k hA
  have hc : c w (k * ∑ i, w i) =
      ((k * ∑ i, w i).factorial : ℝ) / ∏ i, ((w i * k).factorial : ℝ) := by
    simp only [c, if_pos (dvd_mul_left _ _), hdiv]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin N)), ((w i * k).factorial : ℝ) ≠ 0 :=
    fun i _ => by positivity
  rw [hc, log_div (by positivity) (Finset.prod_ne_zero_iff.2 hne), log_prod hne,
    log_fact_eq _ (Nat.mul_ne_zero hk0 hA.ne')]
  have hterm : ∀ i, log ((w i * k).factorial : ℝ) = S (w i * k) + 1 / 2 * log π
      + 1 / 2 * (log 2 + (log (w i) + log k)) + k * ((w i : ℝ) * log (w i))
      + (w i : ℝ) * (k * (log k - 1)) := by
    intro i
    have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
    rw [log_fact_eq _ (Nat.mul_ne_zero (hw i).ne' hk0)]
    push_cast
    rw [log_mul hwi hkR]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [rhs]
  push_cast
  rw [log_mul hkR hAR.ne', log_mul two_ne_zero pi_pos.ne']
  field_simp
  ring
