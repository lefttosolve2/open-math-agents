import OMAStatements.S_oeis_a228036

/-!
The numbers 2p² are primitive antiharmonic for odd primes p ≡ 2 mod 3.
This proves the sequence is infinite. Inverting its counting function
at square cutoffs gives the full index limit, and the powers-of-ten
limit follows by restriction to that subsequence.
-/

namespace OMA.R_oeis_a228036_R1

open OMA.S_oeis_a228036
open Filter Topology

private theorem two_not_antiharmonic : ¬ Antiharmonic 2 := by
  intro h
  have h₁ := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) Nat.prime_two
  have h₂ := ArithmeticFunction.sigma_apply_prime_pow (k := 2) (i := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h₁ h₂
  exact (by decide : ¬ (3 ∣ 5)) (h₁ ▸ h₂ ▸ h.2)

private theorem prime_square_family {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hm : p % 3 = 2) : Prim (2 * p ^ 2) := by
  have hodd : ¬ 2 ∣ p := fun hd => hp2.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd)
  have hpow : ¬ 2 ∣ p ^ 2 := fun hd => hodd (Nat.prime_two.dvd_of_dvd_pow hd)
  have hcop : Nat.Coprime 2 (p ^ 2) := Nat.prime_two.coprime_iff_not_dvd.mpr hpow
  have h₂₁ : ArithmeticFunction.sigma 1 2 = 3 := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) Nat.prime_two)
  have h₂₂ : ArithmeticFunction.sigma 2 2 = 5 := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 2) (i := 1) Nat.prime_two)
  have h₁ : ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
    simpa [Finset.sum_range_succ] using (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 2) hp)
  have h₂ : ArithmeticFunction.sigma 2 (p ^ 2) = 1 + p ^ 2 + p ^ 4 := by
    simpa [Finset.sum_range_succ] using (ArithmeticFunction.sigma_apply_prime_pow (k := 2) (i := 2) hp)
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, h₂₁, h₂₂, h₁, h₂]
    let j := p / 3
    refine ⟨5 * (3 * j ^ 2 + 3 * j + 1), ?_⟩
    have hform : p = 3 * j + 2 := by dsimp [j]; omega
    rw [hform]
    ring
  · rintro ⟨m, s, hs, _, ha, he⟩
    have hsd : s ^ 2 ∣ 2 * p ^ 2 := ⟨m, by rw [he, Nat.mul_comm]⟩
    have hsodd : ¬ 2 ∣ s := by
      intro h
      have h4 : 2 ^ 2 ∣ 2 * p ^ 2 := (pow_dvd_pow_of_dvd h 2).trans hsd
      change 2 * 2 ∣ 2 * p ^ 2 at h4
      exact hpow (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4)
    have hscop : Nat.Coprime (s ^ 2) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hsodd (Nat.prime_two.dvd_of_dvd_pow h))).symm
    obtain ⟨e, he2, hse⟩ := (Nat.dvd_prime_pow hp).mp (hscop.dvd_of_dvd_mul_left hsd)
    interval_cases e
    · simp at hse
      nlinarith
    · have hbad : ¬ (s * s).Prime := Nat.not_prime_mul (by omega) (by omega)
      apply hbad
      rw [pow_one] at hse
      simpa [pow_two] using (show (s ^ 2).Prime from hse ▸ hp)
    · rw [hse] at he
      have hm2 : m = 2 := Nat.eq_of_mul_eq_mul_right (by positivity) he.symm
      exact two_not_antiharmonic (hm2 ▸ ha)

/-- The counting predicate is infinite by an explicit family of primitive elements. -/
theorem prim_infinite : (Set.ofPred Prim).Infinite := by
  have h := Nat.infinite_setOfPred_prime_and_modEq (q := 3) (a := 2) (by decide) (by decide)
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p, hp, hl⟩ := h.exists_gt (max n 2)
  have hp2 : 2 < p := (le_max_right _ _).trans_lt hl
  have hpn : n < p := (le_max_left _ _).trans_lt hl
  refine ⟨2 * p ^ 2, prime_square_family hp.1 hp2 hp.2, ?_⟩
  nlinarith

private noncomputable def count (x : ℕ) : ℕ := by
  classical
  exact Nat.count Prim x

private noncomputable def ratio (j : ℕ) : ℝ := (count (j ^ 2) : ℝ) / j

private noncomputable def slope : ℝ := (Real.sqrt 6)⁻¹

private theorem inversion (h : Tendsto ratio atTop (𝓝 slope)) :
    Tendsto (fun k : ℕ => (A228023 k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 6) := by
  classical
  let m := fun k => (A228023 k).sqrt
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop (B ^ 2 + 1)] with k hk
    have hn : k - 1 ≤ A228023 k := Nat.le_nth (fun hf => (prim_infinite hf).elim)
    exact Nat.le_sqrt'.mpr (by omega)
  have hm1 : Tendsto (fun k => m k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hm
  have hmpos : ∀ᶠ k in atTop, 0 < m k := hm.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun k : ℕ => ((m k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hfac : Tendsto (fun k : ℕ => 1 + ((m k : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hc (k : ℕ) : count (A228023 k) = k - 1 := Nat.count_nth_of_infinite prim_infinite _
  have hl (k : ℕ) : m k ^ 2 ≤ A228023 k := Nat.sqrt_le' _
  have hu (k : ℕ) : A228023 k < (m k + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hquot : Tendsto (fun k : ℕ => (((k - 1 : ℕ) : ℝ) / m k)) atTop (𝓝 slope) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp hm)
      (show Tendsto (fun k : ℕ => ratio (m k + 1) * (1 + ((m k : ℕ) : ℝ)⁻¹)) atTop (𝓝 slope) by
        simpa only [Function.comp_apply, mul_one] using (h.comp hm1).mul hfac)
    · filter_upwards [hmpos] with k hk
      have hc' := (Nat.count_monotone Prim) (hl k)
      change count (m k ^ 2) ≤ count (A228023 k) at hc'
      rw [hc] at hc'
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    · filter_upwards [hmpos] with k hk
      have hc' := (Nat.count_monotone Prim) (hu k).le
      change count (A228023 k) ≤ count ((m k + 1) ^ 2) at hc'
      rw [hc] at hc'
      have hp : 0 < (m k : ℝ) := by exact_mod_cast hk
      calc
        (((k - 1 : ℕ) : ℝ) / m k) ≤ (count ((m k + 1) ^ 2) : ℝ) / m k :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc') hp.le
        _ = ratio (m k + 1) * (1 + ((m k : ℕ) : ℝ)⁻¹) := by
          simp only [ratio, Nat.cast_add, Nat.cast_one]
          field_simp
  have hkquot : Tendsto (fun k : ℕ => (k : ℝ) / m k) atTop (𝓝 slope) := by
    have hh : Tendsto (fun k : ℕ => (((k - 1 : ℕ) : ℝ) / m k) + ((m k : ℕ) : ℝ)⁻¹)
        atTop (𝓝 slope) := by simpa only [add_zero] using hquot.add hinv
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hnquot : Tendsto (fun k : ℕ => (A228023 k : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun k : ℕ => (1 + ((m k : ℕ) : ℝ)⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) by
        simpa only [one_pow] using hfac.pow 2)
    · filter_upwards [hmpos] with k hk
      have hp : 0 < (m k : ℝ) := by exact_mod_cast hk
      exact (le_div_iff₀ (by positivity : 0 < (m k : ℝ) ^ 2)).mpr (by simpa using (show (m k : ℝ) ^ 2 ≤ A228023 k by exact_mod_cast hl k))
    · filter_upwards [hmpos] with k hk
      have hp : 0 < (m k : ℝ) := by exact_mod_cast hk
      calc
        (A228023 k : ℝ) / (m k : ℝ) ^ 2 ≤ ((m k : ℝ) + 1) ^ 2 / (m k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast (hu k).le) (by positivity)
        _ = (1 + ((m k : ℕ) : ℝ)⁻¹) ^ 2 := by field_simp
  have hroot : Real.sqrt (6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs : slope ^ 2 ≠ 0 := by unfold slope; positivity
  have hval : 1 / slope ^ 2 = 6 := by rw [slope, inv_pow, one_div, inv_inv, hroot]
  have hf : Tendsto (fun k : ℕ => ((A228023 k : ℝ) / (m k : ℝ) ^ 2) / ((k : ℝ) / m k) ^ 2)
      atTop (𝓝 6) := hval ▸ hnquot.div (hkquot.pow 2) hs
  apply hf.congr'
  filter_upwards [hmpos, eventually_ge_atTop (1 : ℕ)] with k hm' hk
  have hmp : 0 < (m k : ℝ) := by exact_mod_cast hm'
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  field_simp

/-- Lower bounds at square cutoffs for the count of primitive antiharmonic numbers. -/
def H1 : Prop := ∀ c < slope, ∀ᶠ j : ℕ in atTop, c < ratio j

/-- Upper bounds at square cutoffs for the count of primitive antiharmonic numbers. -/
def H2 : Prop := ∀ c > slope, ∀ᶠ j : ℕ in atTop, ratio j < c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228036.main := by
  intro h₁ h₂
  have h := inversion (tendsto_order.2 ⟨h₁, h₂⟩)
  refine ⟨?_, h⟩
  have hp' : Tendsto (fun n : ℕ => (10 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hp : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hp'.eventually (eventually_ge_atTop (B : ℝ))] with n hn
    exact_mod_cast hn
  apply (h.comp hp).congr
  intro n
  change (A228023 (10 ^ n) : ℝ) / (((10 : ℕ) ^ n : ℕ) : ℝ) ^ 2 =
    (A228023 (10 ^ n) : ℝ) / (100 : ℝ) ^ n
  rw [Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

end OMA.R_oeis_a228036_R1
