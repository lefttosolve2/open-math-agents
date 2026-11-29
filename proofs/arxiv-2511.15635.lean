import OMAStatements.S_arxiv_2511_15635
import Mathlib

open OMA.S_arxiv_2511_15635

namespace OMA.P_arxiv_2511_15635

open Filter Topology

/-- Positive regular density forces the divergence of the sum of reciprocals. -/
lemma not_summable_inv (p : ℕ → ℕ) (hp : Function.Injective p) (α : ℝ)
    (h : IsRegularOfDensity (Set.range p) α) :
    ¬ Summable (fun i => 1 / (p i : ℝ)) := by
  obtain ⟨hα, hprime, θ, U, hU, hsub, hθ, heq⟩ := h
  intro hs
  have hpos : ∀ i, (1 : ℝ) ≤ p i := fun i => by
    have := (hprime (p i) ⟨i, rfl⟩).one_lt
    exact_mod_cast this.le
  set S := ∑' i, 1 / (p i : ℝ)
  -- the real sums
  have hsumσ : ∀ σ : ℝ, 1 < σ → Summable (fun i => (p i : ℝ) ^ (-σ)) ∧
      ∑' i, (p i : ℝ) ^ (-σ) ≤ S := by
    intro σ hσ
    have hle : ∀ i, (p i : ℝ) ^ (-σ) ≤ 1 / (p i : ℝ) := by
      intro i
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (hpos i) (by linarith)
    have hnn : ∀ i, 0 ≤ (p i : ℝ) ^ (-σ) := fun i => Real.rpow_nonneg (by linarith [hpos i]) _
    have hsum := Summable.of_nonneg_of_le hnn hle hs
    exact ⟨hsum, hsum.tsum_le_tsum hle hs⟩
  have hreal : ∀ σ : ℝ, 1 < σ →
      ∑' i, (p i : ℝ) ^ (-σ) = α * Real.log (1 / (σ - 1)) + (θ σ).re := by
    intro σ hσ
    have h1 := heq σ (by simpa using hσ)
    rw [← Equiv.tsum_eq (Equiv.ofInjective p hp)] at h1
    simp only [Equiv.ofInjective_apply] at h1
    have h2 : ∀ i, ((p i : ℕ) : ℂ) ^ (-(σ : ℂ)) = (((p i : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      intro i
      rw [Complex.ofReal_cpow (by linarith [hpos i])]
      simp
    simp only [h2] at h1
    rw [← Complex.ofReal_tsum] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h3
    rw [h3]
    have h4 : (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← Complex.ofReal_log (le_of_lt (one_div_pos.2 (by linarith))), Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  -- continuity of θ at 1
  have hcont : ContinuousAt θ 1 :=
    (hθ.differentiableAt (hU.mem_nhds (hsub (by simp)))).continuousAt
  have hθlim : Tendsto (fun σ : ℝ => θ σ) (𝓝[>] 1) (𝓝 (θ 1)) := by
    have : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have := hcont.tendsto.comp (by simpa using this)
    exact this
  have hθre : Tendsto (fun σ : ℝ => (θ σ).re) (𝓝[>] 1) (𝓝 (θ 1).re) :=
    (Complex.continuous_re.tendsto _).comp hθlim
  have hsub1 : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun σ : ℝ => σ - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_sub_right (1 : ℝ)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x hx => by simpa using hx)
  have hlog : Tendsto (fun σ : ℝ => Real.log (1 / (σ - 1))) (𝓝[>] 1) atTop := by
    have := tendsto_inv_nhdsGT_zero.comp hsub1
    have := Real.tendsto_log_atTop.comp this
    simpa [Function.comp_def, one_div] using this
  have hev1 : ∀ᶠ σ : ℝ in 𝓝[>] 1, (θ 1).re - 1 < (θ (σ : ℂ)).re :=
    hθre.eventually (lt_mem_nhds (by linarith : (θ 1).re - 1 < (θ 1).re))
  have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] 1, Real.log (1 / (σ - 1)) > (S - (θ 1).re + 2) / α :=
    hlog.eventually (eventually_gt_atTop _)
  have hev3 : ∀ᶠ σ : ℝ in 𝓝[>] 1, 1 < σ := self_mem_nhdsWithin
  obtain ⟨σ, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have e := hreal σ h3
  have b := (hsumσ σ h3).2
  have : α * Real.log (1 / (σ - 1)) > S - (θ 1).re + 2 := by
    have := mul_lt_mul_of_pos_left h2 hα
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  linarith

lemma prod_tendsto_zero (a : ℕ → ℝ) (N : ℕ) (h0 : ∀ i, N ≤ i → 0 ≤ a i)
    (h1 : ∀ i, N ≤ i → a i ≤ 1) (hs : ¬ Summable (fun j => a (j + N))) :
    Tendsto (fun k => ∏ i ∈ Finset.range k, (1 - a i)) atTop (𝓝 0) := by
  have hc0 : ∀ j, 0 ≤ a (j + N) := fun j => h0 _ (by omega)
  have hsum : Tendsto (fun m => ∑ j ∈ Finset.range m, a (j + N)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hc0).1 hs
  have hQ : Tendsto (fun m => ∏ j ∈ Finset.range m, (1 - a (j + N))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
    · intro m
      exact Finset.prod_nonneg (fun j _ => sub_nonneg.2 (h1 _ (by omega)))
    · intro m
      simp only [Function.comp_apply]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro j _; exact sub_nonneg.2 (h1 _ (by omega))
      · intro j _; exact Real.one_sub_le_exp_neg _
  rw [← tendsto_add_atTop_iff_nat N]
  have e : (fun m => ∏ i ∈ Finset.range (m + N), (1 - a i)) =
      fun m => (∏ i ∈ Finset.range N, (1 - a i)) * ∏ j ∈ Finset.range m, (1 - a (j + N)) := by
    ext m
    rw [add_comm, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl (fun x _ => by rw [add_comm])
  rw [e]
  simpa using hQ.const_mul (∏ i ∈ Finset.range N, (1 - a i))

end OMA.P_arxiv_2511_15635

open OMA.P_arxiv_2511_15635 Filter Topology Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635.main := by
  intro p hp ⟨α, _, hreg⟩ f g hf hg hdeg hg0
  have hns := not_summable_inv p hp α hreg
  have hXf : (X * f).degree = g.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X.mul hf).ne_zero,
      Polynomial.degree_eq_natDegree hg.ne_zero, Polynomial.natDegree_X_mul hf.ne_zero, hdeg]
  have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X * f) g hXf
  rw [(Polynomial.monic_X.mul hf).leadingCoeff, hg.leadingCoeff, div_one] at hlim
  have hpinf : Tendsto (fun i => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp.nat_tendsto_atTop
  have hb : Tendsto (fun i => (p i : ℝ) * f.eval (p i : ℝ) / g.eval (p i : ℝ)) atTop (𝓝 1) := by
    have := hlim.comp hpinf
    simpa [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] using this
  have hev : ∀ᶠ i in atTop, (1 / 2 : ℝ) < (p i : ℝ) * f.eval (p i : ℝ) / g.eval (p i : ℝ) ∧
      (p i : ℝ) * f.eval (p i : ℝ) / g.eval (p i : ℝ) < 2 ∧ (4 : ℝ) ≤ p i :=
    (hb.eventually (lt_mem_nhds (by norm_num))).and
      ((hb.eventually (gt_mem_nhds (by norm_num))).and (hpinf.eventually (eventually_ge_atTop 4)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set a : ℕ → ℝ := fun i => f.eval (p i : ℝ) / g.eval (p i : ℝ) with ha
  have hab : ∀ i, N ≤ i → 1 / (2 * (p i : ℝ)) ≤ a i ∧ a i ≤ 2 / (p i : ℝ) ∧ (4 : ℝ) ≤ p i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hN i hi
    have hp0 : (0 : ℝ) < p i := by linarith
    have e : a i = ((p i : ℝ) * f.eval (p i : ℝ) / g.eval (p i : ℝ)) / (p i : ℝ) := by
      simp only [ha]; field_simp
    refine ⟨?_, ?_, h3⟩
    · rw [e, div_le_div_iff₀ (by positivity) hp0]; nlinarith
    · rw [e]; exact div_le_div_of_nonneg_right h2.le hp0.le
  apply prod_tendsto_zero a N
  · intro i hi
    obtain ⟨h1, -, h3⟩ := hab i hi
    exact le_trans (by positivity) h1
  · intro i hi
    obtain ⟨-, h2, h3⟩ := hab i hi
    refine le_trans h2 ?_
    rw [div_le_one (by linarith)]; linarith
  · intro hsa
    apply hns
    rw [← summable_nat_add_iff N]
    have hle : ∀ j, 1 / (p (j + N) : ℝ) ≤ 2 * a (j + N) := by
      intro j
      obtain ⟨h1, -, h3⟩ := hab (j + N) (by omega)
      have hp0 : (0 : ℝ) < p (j + N) := by linarith
      calc 1 / (p (j + N) : ℝ) = 2 * (1 / (2 * (p (j + N) : ℝ))) := by field_simp
        _ ≤ 2 * a (j + N) := by linarith
    refine Summable.of_nonneg_of_le (fun j => ?_) hle (hsa.mul_left 2)
    obtain ⟨-, -, h3⟩ := hab (j + N) (by omega)
    have hp0 : (0 : ℝ) < p (j + N) := by linarith
    positivity
