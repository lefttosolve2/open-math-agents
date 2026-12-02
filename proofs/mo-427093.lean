import OMAStatements.S_mo_427093

open MeasureTheory Set Filter Topology

private lemma laplace_one_ae_eq {f : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => (1 : ℝ)) {s : ℝ} (hs : 0 < s) :
    OMA.S_mo_427093.laplace f s = s⁻¹ := by
  unfold OMA.S_mo_427093.laplace
  have h1 : (fun t => Real.exp (-(s * t)) * f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => Real.exp (-s * t)) := by
    filter_upwards [hf] with t ht
    rw [ht, mul_one, neg_mul]
  rw [integral_congr_ae h1]
  have := integral_exp_mul_Ioi (a := -s) (by linarith) 0
  simpa using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  intro h
  classical
  let f : ℝ → ℝ := fun t => if t ∈ Set.range ((↑) : ℤ → ℝ) then 0 else 1
  have h_ae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => (1 : ℝ) := by
    have hc : (Set.range ((↑) : ℤ → ℝ)).Countable := Set.countable_range _
    have hnull : volume (Set.range ((↑) : ℤ → ℝ)) = 0 := hc.measure_zero volume
    have h_ae_vol : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.range ((↑) : ℤ → ℝ) :=
      ae_iff.mpr (by convert hnull using 2; ext t; simp)
    filter_upwards [ae_restrict_of_ae h_ae_vol] with t ht
    exact if_neg ht
  have h_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t _ => by
    dsimp [f]; split_ifs <;> norm_num
  have h_int : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t => Real.exp (-(s * t)) * f t) (Ioi 0) := by
    intro s hs
    have h_eq : (fun t => Real.exp (-(s * t)) * f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => Real.exp (-s * t)) := by
      filter_upwards [h_ae] with t ht
      rw [ht, mul_one, neg_mul]
    exact (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).congr_fun_ae h_eq.symm
  have h_tendsto : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun τ => OMA.S_mo_427093.laplace f (τ * lam) / OMA.S_mo_427093.laplace f τ)
        (𝓝[>] 0) (𝓝 (lam ^ (-(1 : ℝ)))) := by
    intro lam hlam
    have h_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        OMA.S_mo_427093.laplace f (τ * lam) / OMA.S_mo_427093.laplace f τ = lam ^ (-(1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := hτ
      rw [laplace_one_ae_eq h_ae (mul_pos hτ_pos hlam), laplace_one_ae_eq h_ae hτ_pos]
      rw [Real.rpow_neg_one, mul_inv]
      field_simp [hτ_pos.ne', hlam.ne']
    exact tendsto_const_nhds.congr' (EventuallyEq.symm h_ev)
  have h_equiv := h 1 f one_pos h_nonneg h_int h_tendsto
  have h_bound := h_equiv.isLittleO.bound (c := 1) one_pos
  rw [Filter.eventually_atTop] at h_bound
  obtain ⟨N, hN⟩ := h_bound
  obtain ⟨n, hn⟩ := exists_nat_ge (max N 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ (n : ℝ) := le_trans (le_max_right N 1) hn
    linarith
  have h_spec := hN (n : ℝ) (le_trans (le_max_left N 1) hn)
  have hf_n : f (n : ℝ) = 0 := by
    dsimp [f]
    rw [if_pos ⟨(n : ℤ), by simp⟩]
  have h_lap : OMA.S_mo_427093.laplace f (1 / (n : ℝ)) = (n : ℝ) := by
    rw [laplace_one_ae_eq h_ae (one_div_pos.mpr hn_pos), one_div, inv_inv]
  dsimp only [Pi.sub_apply] at h_spec
  rw [hf_n, h_lap, mul_zero, zero_mul, sub_zero, norm_zero, mul_zero] at h_spec
  rw [Real.norm_of_nonneg hn_pos.le] at h_spec
  linarith
