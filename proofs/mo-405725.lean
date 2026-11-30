import OMAStatements.S_mo_405725

open Filter Topology

private theorem norm_sum_le_bound {K : Type} [NormedField K] [IsUltrametricDist K]
    (s : Finset ℕ) (f : ℕ → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <|
      max_le (h _ (Finset.mem_insert_self _ _)) (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))

private theorem norm_sub_one_lt {p : ℕ} [hp : Fact p.Prime] {K : Type}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {ζ : K}
    (hζ : ζ ^ p = 1) : ‖ζ - 1‖ < 1 := by
  have hnorm : ‖ζ‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.out.ne_zero).mp
    (by rw [← norm_pow, hζ, norm_one, one_pow])
  let z := ζ - 1
  have hz : z + 1 = ζ := sub_add_cancel _ _
  have hle : ‖z‖ ≤ 1 := by
    simpa [z, sub_eq_add_neg, hnorm] using IsUltrametricDist.norm_add_le_max ζ (-1)
  have hpK : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hexp : (∑ i ∈ Finset.range p, z ^ i * (p.choose i : K)) + z ^ p = 1 := by
    have h := add_pow z (1 : K) p
    rw [hz, hζ, Finset.sum_range_succ] at h
    simpa using h.symm
  have hmid : ∑ i ∈ (Finset.range p).erase 0, z ^ i * (p.choose i : K) = -(z ^ p) := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
    rw [← Finset.sum_erase_add _ _ h0] at hexp
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hexp
    linear_combination hexp
  have hbound : ‖∑ i ∈ (Finset.range p).erase 0, z ^ i * (p.choose i : K)‖ ≤ ‖(p : K)‖ := by
    apply norm_sum_le_bound _ _ (norm_nonneg _)
    intro i hi
    obtain ⟨hi0, hip⟩ := Finset.mem_erase.mp hi
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self hi0 (Finset.mem_range.mp hip)
    rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_pow]
    have h₁ : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    have h₂ := IsUltrametricDist.norm_natCast_le_one K m
    exact (mul_le_of_le_one_left (by positivity) h₁).trans (mul_le_of_le_one_right (norm_nonneg _) h₂)
  rw [hmid, norm_neg, norm_pow] at hbound
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one hp.out.ne_zero).mp
  simpa only [one_pow] using hbound.trans_lt hpK

theorem OMA.solution : type_of% @OMA.S_mo_405725.main := by
  intro p q hp qPrime hpq K _ _ _ _ _ _ _ _ ζ hζ
  have hcop : p.Coprime q := (Nat.coprime_primes hp.out qPrime).mpr hpq
  have hq : ‖(q : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  let y : ℤ_[p] := ⟨(q : ℚ_[p])⁻¹, by simp [norm_inv, hq]⟩
  refine ⟨(p : ℤ_[p]) * y, ?_, ?_⟩
  · rw [PadicInt.coe_mul, PadicInt.coe_natCast]
    rfl
  · have hz := norm_sub_one_lt hζ
    have ha : Tendsto (fun n : ℕ ↦ (ζ - 1) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
    let F : ContinuousMap ℤ_[p] K := PadicInt.mahlerSeries (fun n : ℕ ↦ (ζ - 1) ^ n)
    have hF (m : ℕ) : F (m : ℤ_[p]) = ζ ^ m := by
      change PadicInt.mahlerSeries (fun n : ℕ ↦ (ζ - 1) ^ n) (m : ℤ_[p]) = ζ ^ m
      rw [PadicInt.mahlerSeries_apply_nat ha le_rfl]
      conv_rhs => rw [← sub_add_cancel ζ (1 : K), add_pow]
      simp only [one_pow, one_mul, nsmul_eq_mul, mul_comm]
    have hcont : Continuous (fun t : ℤ_[p] ↦ F ((p : ℤ_[p]) * t)) :=
      F.continuous.comp (continuous_const.mul continuous_id)
    have hconst : (fun t : ℤ_[p] ↦ F ((p : ℤ_[p]) * t)) = fun _ ↦ 1 := by
      apply PadicInt.denseRange_natCast.equalizer hcont continuous_const
      funext n
      change F ((p : ℤ_[p]) * (n : ℤ_[p])) = 1
      rw [← Nat.cast_mul, hF, pow_mul, hζ, one_pow]
    have hsum := ContinuousMap.hasSum_apply (PadicInt.hasSum_mahlerSeries ha) ((p : ℤ_[p]) * y)
    change HasSum _ (F ((p : ℤ_[p]) * y)) at hsum
    rw [congrFun hconst y] at hsum
    simpa only [PadicInt.mahlerTerm_apply, mahler_apply] using hsum
