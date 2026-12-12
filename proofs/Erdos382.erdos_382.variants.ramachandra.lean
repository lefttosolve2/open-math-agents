import FormalConjectures.ErdosProblems.«382»

section
open Finset Filter Real Asymptotics
open Nat (prime_of_mem_primeFactors le_of_dvd mul_le_mul_left)

private lemma lo (m : ℕ) : 17 ^ m ≤ 2 * 4 ^ m * (3 * m).choose m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    have h := single_le_sum (f := fun ij : ℕ × ℕ => (3 * j).choose ij.1 * (9 : ℕ).choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (j, 3) ∈ antidiagonal (j + 3) by simp)
    rw [← Nat.add_choose_eq] at h; change (3 * j).choose j * 84 ≤ _ at h
    rw [show 3 * (j + 3) = 3 * j + 9 by ring, pow_add, pow_add]
    nlinarith [ih j (by omega), mul_le_mul_left (4 ^ j) h, Nat.zero_le (4 ^ j * (3 * j).choose j)]

private lemma cu {v k m : ℕ} (hv : 0 < v) (hk : k ≤ v) (fac : ∀ p ∈ (v.choose k).primeFactors, p ≤ m) :
    v.choose k ≤ v ^ v.sqrt * 4 ^ m := by
  let T := (v.choose k).primeFactors; let A := {p ∈ T | p ≤ v.sqrt}; let B := {p ∈ T | ¬ p ≤ v.sqrt}
  let w p := p ^ (v.choose k).factorization p
  have sp : (∏ p ∈ A, w p) * (∏ p ∈ B, w p) = v.choose k :=
    (prod_filter_mul_prod_filter_not ..).trans (Nat.prod_factorization_pow_eq_self (Nat.choose_pos hk).ne')
  have ac : #A ≤ v.sqrt := by
    simpa using card_le_card (show A ⊆ Icc 1 v.sqrt from fun p hp => mem_Icc.2 ⟨(prime_of_mem_primeFactors (mem_filter.1 hp).1).pos, (mem_filter.1 hp).2⟩)
  have ha : ∏ p ∈ A, w p ≤ v ^ v.sqrt :=
    (prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hv).trans (by simpa using Nat.pow_le_pow_right hv ac)
  have hb : ∏ p ∈ B, w p ≤ 4 ^ m := calc
    _ ≤ ∏ p ∈ B, p := prod_le_prod' fun p hp => (Nat.pow_le_pow_right (prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 (lt_of_not_ge (mem_filter.1 hp).2)))).trans_eq (pow_one p)
    _ ≤ ∏ p ∈ m.primesLE, p := prod_le_prod_of_subset_of_one_le'
      (fun p hp => Nat.mem_primesLE.2 ⟨fac p (mem_filter.1 hp).1, prime_of_mem_primeFactors (mem_filter.1 hp).1⟩)
      fun _ hp _ => (Nat.prime_of_mem_primesLE hp).pos
    _ ≤ _ := primorial_le_four_pow m
  exact sp ▸ Nat.mul_le_mul ha hb

theorem OMA.solution : type_of% @Erdos382.erdos_382.variants.ramachandra := fun ε hε => by
  have hc : 0 < log 17 - 2 * log 4 := by
    have := log_lt_log (by norm_num) (show (4 : ℝ) ^ 2 < 17 by norm_num); rw [log_pow] at this; push_cast at this; linarith
  set c := log 17 - 2 * log 4 with hcd
  have td := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [((isLittleO_log_rpow_atTop hε).comp_tendsto td).bound (by positivity : 0 < c / 24),
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto td).bound (by positivity : 0 < c / 24),
    (tendsto_sqrt_atTop.comp td).eventually_ge_atTop (24 / c), eventually_ge_atTop 16] with v l1 l2 hA hv16
  intro u h
  have hu2 := Erdos382.lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, huv, -, hrep⟩ := h
  set k := v - u; set m := min k (v / 3)
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have he : 1 ≤ (v : ℝ) ^ ε := one_le_rpow hv1 hε.le; have hs := sqrt_nonneg (v : ℝ)
  by_contra! bad
  rw [rpow_add hvR, ← sqrt_eq_rpow] at bad
  have hsk : √(v : ℝ) < k := lt_of_le_of_lt (le_mul_of_one_le_right hs he) bad
  have hsq : v < k ^ 2 := by exact_mod_cast (show (v : ℝ) < (k : ℝ) ^ 2 by nlinarith [sq_sqrt hvR.le])
  have hp0 : (∏ x ∈ Icc u v, x) ≠ 0 := prod_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; omega
  have pk : Nat.maxPrimeFac (∏ x ∈ Icc u v, x) ≤ k := by
    generalize hpd : Nat.maxPrimeFac (∏ x ∈ Icc u v, x) = p at hrep
    by_contra! e
    have hp : p.Prime := hpd ▸ Nat.prime_maxPrimeFac_of_one_lt _ ((show 1 < v by omega).trans_le
      (le_of_dvd (Nat.pos_of_ne_zero hp0) (dvd_prod_of_mem _ (mem_Icc.2 ⟨huv, le_rfl⟩))))
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 (hpd ▸ Nat.maxPrimeFac_dvd : p ∣ ∏ x ∈ Icc u v, x)
    rw [← mul_prod_erase _ _ hx] at hrep; have := mem_Icc.1 hx
    have hco : Nat.Coprime (p ^ 2) (∏ y ∈ (Icc u v).erase x, y) := Nat.Coprime.prod_right fun y hy =>
      (hp.coprime_iff_not_dvd.2 fun hy' => by
        obtain ⟨neq, hy⟩ := mem_erase.1 hy; have := mem_Icc.1 hy
        rcases neq.lt_or_gt with g | g
        · exact absurd (le_of_dvd (by omega) (Nat.dvd_sub hpx hy')) (by omega)
        · exact absurd (le_of_dvd (by omega) (Nat.dvd_sub hy' hpx)) (by omega)).pow_left 2
    have := le_of_dvd (by omega) (hco.dvd_of_dvd_mul_right hrep); have := Nat.pow_lt_pow_left e two_ne_zero; omega
  have fac q (hq : q ∈ (v.choose k).primeFactors) : q ≤ m := by
    have hqp := prime_of_mem_primeFactors hq
    have hh : q ∣ v.descFactorial k := Nat.descFactorial_eq_factorial_mul_choose v k ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    rw [Nat.descFactorial_eq_prod_range] at hh
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hh
    have qk := (Nat.le_maxPrimeFac hp0 hqp (hd.trans (dvd_prod_of_mem _ (mem_Icc.2 ⟨by have := mem_range.1 hi; omega, by omega⟩)))).trans pk
    by_contra! h3
    have := hqp.factorization_pos_of_dvd (Nat.choose_pos (by omega)).ne' (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_choose_of_lt_three_mul (by omega) qk (by omega) (by omega)] at this; exact lt_irrefl 0 this
  have mono : ∀ j, m ≤ j → j ≤ k → v.choose m ≤ v.choose j := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h4 => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have cc := (lo m).trans (mul_le_mul_left _ ((Nat.choose_le_choose m (by omega)).trans ((mono k (by omega) le_rfl).trans (cu (by omega) (by omega) fac))))
  have l := log_le_log (by positivity) (show (17 : ℝ) ^ m ≤ 2 * 4 ^ m * ((v : ℝ) ^ v.sqrt * 4 ^ m) by exact_mod_cast cc)
  repeat rw [log_mul (by positivity) (by positivity)] at l
  simp only [log_pow] at l
  have hL := log_nonneg hv1; have sv : √(v : ℝ) * √(v : ℝ) = v := mul_self_sqrt hvR.le
  simp only [Function.comp_apply, norm_of_nonneg hL, ← sqrt_eq_rpow, norm_of_nonneg hs, norm_of_nonneg (by positivity : (0 : ℝ) ≤ (v : ℝ) ^ ε)] at l1 l2
  rw [Function.comp_apply, div_le_iff₀ hc] at hA
  have hm' : (m : ℝ) * c = m * log 17 - 2 * (m * log 4) := by rw [hcd]; ring
  have F1 : (m : ℝ) * c ≤ 1 + √(v : ℝ) * log v := by
    nlinarith [mul_le_mul_of_nonneg_right (nat_sqrt_le_real_sqrt (a := v)) hL, log_two_lt_d9]
  rcases (by omega : m = k ∨ v ≤ 6 * m) with h1 | h1
  · rw [h1] at F1
    nlinarith [mul_le_mul_of_nonneg_left l1 hs, mul_lt_mul_of_pos_right bad hc, mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs he) hc.le]
  · have h6 : (v : ℝ) ≤ 6 * m := by exact_mod_cast h1
    have P1 := mul_le_mul_of_nonneg_left l2 hs; have P3 := mul_le_mul_of_nonneg_left hA hs
    rw [mul_left_comm, sv] at P1; rw [← mul_assoc, sv] at P3
    nlinarith [mul_le_mul_of_nonneg_right h6 hc.le, one_le_sqrt.2 hv1]

end
