import OMAStatements.S_oeis_a172333
import Mathlib

namespace OMA.A172333Proof

open OMA.S_oeis_a172333 Filter Topology

lemma sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, add_comm]

lemma part1 (k : ℕ) (hk : 1 < k) (hP : Pair k) : IsTerm (28 * (3 * k - 1)) := by
  obtain ⟨hp, hq⟩ := hP
  refine ⟨by omega, ?_⟩
  have hp2 : 3 * k - 1 ≠ 2 := by omega
  have hp7 : 3 * k - 1 ≠ 7 := by omega
  have hc1 : Nat.Coprime 28 (3 * k - 1) := by
    rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num]
    apply Nat.Coprime.mul
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    · exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp7)
  have e : 28 * (3 * k - 1) + 22 = 6 * (14 * k - 1) := by omega
  have hq2 : 14 * k - 1 ≠ 2 := by omega
  have hq3 : 14 * k - 1 ≠ 3 := by omega
  have hc2 : Nat.Coprime 6 (14 * k - 1) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    apply Nat.Coprime.mul
    · exact (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    · exact (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hq3)
  rw [e, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2, sigma_prime hp,
    sigma_prime hq]
  have h28 : ArithmeticFunction.sigma 1 28 = 56 := by decide
  have h6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
  rw [h28, h6]
  omega

open Classical in
lemma N_eq (x : ℕ) : N x = K ((x + 28) / 84) := by
  unfold N K
  have hset : (Finset.Icc 1 x).filter (fun n => ∃ k, 1 < k ∧ Pair k ∧ n = 28 * (3 * k - 1))
      = ((Finset.Icc 2 ((x + 28) / 84)).filter Pair).image (fun k => 28 * (3 * k - 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hx⟩, k, hk, hP, rfl⟩
      refine ⟨k, ⟨⟨by omega, ?_⟩, hP⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    · rintro ⟨k, ⟨⟨hk, hkx⟩, hP⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)] at hkx
      exact ⟨⟨by omega, by omega⟩, k, by omega, hP, rfl⟩
  rw [hset, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ha hb
  simp only at hab
  omega

/-- `m x = ⌊(x + 28)/84⌋`. -/
def m (x : ℕ) : ℕ := (x + 28) / 84

lemma m_tendsto : Tendsto m atTop atTop :=
  tendsto_atTop_mono (fun x => Nat.div_le_div_right (Nat.le_add_right x 28))
    (Nat.tendsto_div_const_atTop (by norm_num))

lemma hA : Tendsto (fun x : ℕ => (m x : ℝ) / x) atTop (𝓝 (1 / 84)) := by
  have hlow : Tendsto (fun x : ℕ => (1 / 84 : ℝ) - (55 / 84) / (x : ℝ)) atTop (𝓝 (1 / 84)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (55 / 84 : ℝ))
  have hup : Tendsto (fun x : ℕ => (1 / 84 : ℝ) + (28 / 84) / (x : ℝ)) atTop (𝓝 (1 / 84)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (28 / 84 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h1 : x + 28 < 84 * (m x + 1) := by
      unfold m; have := Nat.lt_mul_div_succ (x + 28) (show 0 < 84 by norm_num); linarith
    have h1' : (x : ℝ) ≤ 84 * (m x : ℝ) + 55 := by
      have : x ≤ 84 * m x + 55 := by omega
      exact_mod_cast this
    rw [show (1 / 84 : ℝ) - 55 / 84 / x = (x - 55) / (84 * x) by field_simp]
    rw [div_le_div_iff₀ (by positivity) hx']
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h1 : 84 * m x ≤ x + 28 := by unfold m; exact Nat.mul_div_le (x + 28) 84
    have h1' : 84 * (m x : ℝ) ≤ (x : ℝ) + 28 := by exact_mod_cast h1
    rw [show (1 / 84 : ℝ) + 28 / 84 / x = (x + 28) / (84 * x) by field_simp]
    rw [div_le_div_iff₀ hx' (by positivity)]
    nlinarith

lemma hB : Tendsto (fun x : ℕ => Real.log x / Real.log (m x)) atTop (𝓝 1) := by
  have hlogx : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℕ => Real.log ((m x : ℝ) / x)) atTop (𝓝 (Real.log (1 / 84))) :=
    ((Real.continuousAt_log (by norm_num)).tendsto).comp hA
  have h0 := hl.div_atTop hlogx
  have h1 : Tendsto (fun x : ℕ => Real.log (m x) / Real.log x) atTop (𝓝 1) := by
    have := h0.add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2, m_tendsto.eventually_ge_atTop 1] with x hx hmx
    have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hm' : (0 : ℝ) < m x := by exact_mod_cast hmx
    have hlx : Real.log x ≠ 0 := by
      have : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      exact (Real.log_pos this).ne'
    rw [Real.log_div hm'.ne' hx'.ne']
    field_simp
    ring
  have := h1.inv₀ (by norm_num)
  simp only [inv_one] at this
  refine this.congr' ?_
  filter_upwards with x
  rw [inv_div]

theorem part2 : (∃ C : ℝ, 0 < C ∧
      Tendsto (fun y : ℕ => (K y : ℝ) / ((y : ℝ) / Real.log y ^ 2)) atTop (𝓝 C)) →
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℕ => (N x : ℝ) / ((x : ℝ) / Real.log x ^ 2)) atTop (𝓝 c) := by
  rintro ⟨C, hC0, hC⟩
  refine ⟨C * (1 / 84), by positivity, ?_⟩
  have h1 := hC.comp m_tendsto
  have h2 : Tendsto (fun x : ℕ => ((m x : ℝ) / Real.log (m x) ^ 2) / ((x : ℝ) / Real.log x ^ 2))
      atTop (𝓝 (1 / 84)) := by
    have := hA.mul (hB.pow 2)
    rw [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2, m_tendsto.eventually_ge_atTop 2] with x hx hmx
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hm1 : (1 : ℝ) < m x := by exact_mod_cast (show 1 < m x by omega)
    have hlx := (Real.log_pos hx1).ne'
    have hlm := (Real.log_pos hm1).ne'
    have hx0 : (x : ℝ) ≠ 0 := by positivity
    field_simp
  refine (h1.mul h2).congr' ?_
  filter_upwards [m_tendsto.eventually_ge_atTop 2] with x hmx
  have hm1 : (1 : ℝ) < m x := by exact_mod_cast (show 1 < m x by omega)
  have hlm := (Real.log_pos hm1).ne'
  have hne : (m x : ℝ) / Real.log (m x) ^ 2 ≠ 0 := by positivity
  simp only [Function.comp, N_eq]
  rw [div_mul_div_cancel₀ hne]
  rfl

theorem main_proof : (∀ k : ℕ, 1 < k → Pair k → IsTerm (28 * (3 * k - 1))) ∧
    ((∃ C : ℝ, 0 < C ∧
      Tendsto (fun y : ℕ => (K y : ℝ) / ((y : ℝ) / Real.log y ^ 2)) atTop (𝓝 C)) →
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℕ => (N x : ℝ) / ((x : ℝ) / Real.log x ^ 2)) atTop (𝓝 c)) :=
  ⟨part1, part2⟩

end OMA.A172333Proof

open OMA.A172333Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a172333.main := main_proof
