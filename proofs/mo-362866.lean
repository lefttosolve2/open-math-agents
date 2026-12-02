import OMAStatements.S_mo_362866
import Mathlib

namespace W227

lemma mom_ge_one (r : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ OMA.S_mo_362866.moment r n := by
  unfold OMA.S_mo_362866.moment
  have h0 : (0:ℕ) ∈ Finset.Ico 0 n := by simp; omega
  have := Finset.single_le_sum (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ r)
    (fun j _ => Real.rpow_nonneg (by positivity) r) h0
  simpa using this

lemma mom_le (q : ℝ) (hq1 : -1 < q) (hq0 : q < 0) (m : ℕ) :
    OMA.S_mo_362866.moment q (m + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (q + 1) / (q + 1) + 1 := by
  unfold OMA.S_mo_362866.moment
  rw [← Finset.range_eq_Ico, Finset.sum_range_succ']
  have hA : AntitoneOn (fun x : ℝ => x ^ q) (Set.Icc 1 (1 + (m : ℝ))) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hq0.le).mono
      (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  have hS := hA.sum_le_integral
  rw [integral_rpow (Or.inl hq1)] at hS
  have e : ∀ i ∈ Finset.range m, (((i + 1 + 1 : ℕ) : ℝ)) ^ q = (1 + ((i + 1 : ℕ) : ℝ)) ^ q := by
    intro i _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl e]
  have hc : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
  have h1 : (0:ℝ) < q + 1 := by linarith
  have h2 : (1:ℝ) ^ (q + 1) = 1 := Real.one_rpow _
  have h3 : (0:ℝ) ≤ 1 / (q + 1) := by positivity
  have h4 : (((0 + 1 : ℕ) : ℝ)) ^ q = 1 := by norm_num
  rw [h4, hc]
  rw [h2] at hS
  have : ((1 + (m:ℝ)) ^ (q + 1) - 1) / (q + 1) ≤ (1 + (m:ℝ)) ^ (q + 1) / (q + 1) := by
    apply div_le_div_of_nonneg_right _ h1.le; linarith
  linarith

end W227

open Real Filter in
theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq1 hq0
  set s := q + 1 with hs
  have hs0 : 0 < s := by linarith
  set a := -q with ha
  have ha0 : 0 < a := by linarith
  set c := s / (1 + s) with hc
  have hc0 : 0 < c := by positivity
  -- eventual estimates over the reals
  have hlo := (isLittleO_log_rpow_atTop ha0).def (show 0 < c / 4 by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, 2 * Real.log x < c * x ^ a ∧ 3 ≤ c * x ^ a := by
    have ht : Tendsto (fun x : ℝ => c * x ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha0).const_mul_atTop hc0
    filter_upwards [hlo, ht.eventually_ge_atTop 3, eventually_gt_atTop 1] with x h1 h2 h3
    have hxa : 0 < x ^ a := Real.rpow_pos_of_pos (by linarith) a
    have hl : 0 ≤ Real.log x := Real.log_nonneg h3.le
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hxa.le] at h1
    refine ⟨?_, h2⟩
    nlinarith
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  rw [eventually_atTop] at hevN
  obtain ⟨N, hN⟩ := hevN
  refine ⟨max N 2, by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hA, hB⟩ := hN n (le_trans (le_max_left _ _) hn)
  -- lower bound for X
  set X := (n : ℝ) / OMA.S_mo_362866.lehmer q n with hX
  have hM1 := W227.mom_ge_one (q - 1) n hn1
  have hM0 := W227.mom_ge_one q n hn1
  have hMle : OMA.S_mo_362866.moment q n ≤ (n:ℝ) ^ s * ((1 + s) / s) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := W227.mom_le q hq1 hq0 m
    have hp : 1 ≤ ((m + 1 : ℕ) : ℝ) ^ s :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m + 1 by omega)) hs0.le
    have e : ((m + 1 : ℕ) : ℝ) ^ s * ((1 + s) / s) = ((m + 1 : ℕ) : ℝ) ^ s / s + ((m + 1 : ℕ) : ℝ) ^ s := by
      field_simp
    rw [e]; rw [← hs] at this; linarith
  have hXge : c * (n : ℝ) ^ a ≤ X := by
    have hpow : (n:ℝ) ^ a * (n:ℝ) ^ s = n := by
      rw [← Real.rpow_add hnpos, show a + s = 1 by rw [ha, hs]; ring, Real.rpow_one]
    have hns : 0 < (n:ℝ) ^ s := Real.rpow_pos_of_pos hnpos s
    rw [hX, OMA.S_mo_362866.lehmer, div_div_eq_mul_div]
    rw [le_div_iff₀ (by linarith)]
    calc c * (n:ℝ) ^ a * OMA.S_mo_362866.moment q n
        ≤ c * (n:ℝ) ^ a * ((n:ℝ) ^ s * ((1 + s) / s)) := by
          gcongr
      _ = ((n:ℝ) ^ a * (n:ℝ) ^ s) * (c * ((1 + s) / s)) := by ring
      _ = (n:ℝ) := by
          rw [hpow, hc]; field_simp
      _ ≤ (n:ℝ) * OMA.S_mo_362866.moment (q - 1) n := by nlinarith
  -- sigma bound
  have hsig : (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n:ℝ) ^ 2 := by
    calc (∑ d ∈ n.divisors, (d : ℝ)) ≤ ∑ d ∈ n.divisors, (n : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          exact_mod_cast Nat.divisor_le hd
      _ = (n.divisors.card : ℝ) * n := by simp
      _ ≤ (n:ℝ) * n := by
          gcongr; exact_mod_cast Nat.card_divisors_le_self n
      _ = (n:ℝ) ^ 2 := by ring
  have hX3 : 3 ≤ X := le_trans hB hXge
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hexp : (n:ℝ) ^ 2 < Real.exp X := by
    have e : (n:ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
      rw [show (2:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [e, Real.exp_lt_exp]; linarith
  have hEpos : 0 < Real.exp X := Real.exp_pos X
  calc (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n:ℝ) ^ 2 := hsig
    _ < Real.exp X := hexp
    _ ≤ Real.exp X * Real.log X := by nlinarith
