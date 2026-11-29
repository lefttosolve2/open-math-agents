import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1

-- Credit: @Oceanswave
/-! Divisor-`√n` domain equivalence and natural-exponent Big-O bridge
(`Erdos1060.erdos_1060.parts.ii.R1.H1`). -/

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

private lemma self_le_sigma_one {k : ℕ} (hk : 0 < k) : k ≤ σ 1 k := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  have hle : k ^ 1 ≤ ∑ d ∈ k.divisors, d ^ 1 :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  simpa using hle

private lemma filter_eq_divisors_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).filter (fun k => k * σ 1 k = n) =
    n.divisors.filter (fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hmul⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp at hmul; omega
      · exact hp
    have hdvd : k ∣ n := ⟨σ 1 k, hmul.symm⟩
    have hsq : k * k ≤ n := by
      calc k * k ≤ k * σ 1 k := Nat.mul_le_mul_left k (self_le_sigma_one hk_pos)
        _ = n := hmul
    exact ⟨⟨hdvd, by omega⟩, Nat.le_sqrt.mpr hsq, hmul⟩
  · rintro ⟨⟨hdvd, _⟩, _, hmul⟩
    exact ⟨Nat.le_of_dvd (by omega) hdvd, hmul⟩

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨(m : ℝ), ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hm] with n hn3 hbound
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_eq : (Real.log (n : ℝ)) ^ (m : ℝ) = (Real.log (n : ℝ)) ^ m :=
    Real.rpow_natCast (Real.log (n : ℝ)) m
  have hcard_eq : #{k ≤ n | k * σ 1 k = n} =
      (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card := by
    exact congrArg Finset.card (filter_eq_divisors_sqrt (by omega))
  rw [hcard_eq, hpow_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog_nn m), one_mul]
  exact hbound
