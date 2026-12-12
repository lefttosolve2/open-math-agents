import OMAStatements.S_mo_104399

open OMA.S_mo_104399
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p hp
  have hprime : p.Prime := hp.out
  have hnormfac : Tendsto (fun n : ℕ => ‖(n.factorial : ℚ_[p])‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hpR : (1 : ℝ) < p := by
      exact_mod_cast hprime.one_lt
    have hp₁ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
    have hpow : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp₁
    obtain ⟨k, hk⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
    change ((p : ℝ)⁻¹) ^ k < ε at hk
    refine ⟨p ^ k, fun n hn => ?_⟩
    have hdvd : p ^ k ∣ n.factorial :=
      Nat.dvd_factorial (pow_pos hprime.pos k) hn
    obtain ⟨m, hm⟩ := hdvd
    simp only [dist_zero_right, norm_norm]
    calc
      ‖(n.factorial : ℚ_[p])‖ = ‖((p ^ k * m : ℕ) : ℚ_[p])‖ := by rw [hm]
      _ = ‖(p : ℚ_[p])‖ ^ k * ‖(m : ℚ_[p])‖ := by
        simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
      _ ≤ ‖(p : ℚ_[p])‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left
          (IsUltrametricDist.norm_natCast_le_one (ℚ_[p]) m) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ k := by simp [Padic.norm_p]
      _ < ε := hk
  have hterm :
      Tendsto (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hnormfac
  have hcofinite :
      Tendsto (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) cofinite (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hterm
  have hsummable :
      Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hcofinite
  exact ⟨_, hsummable.hasSum⟩
