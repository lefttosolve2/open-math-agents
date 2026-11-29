import OMAStatements.S_oeis_a356459
import Mathlib

namespace OMA.A356459Proof

open OMA.S_oeis_a356459
open Filter Topology

private lemma a_eq (n : ℕ) :
    a n = ∑ m ∈ Finset.Icc 1 n, (∑ d ∈ Finset.Icc 1 (n / m), d) * (n.factorial / m.factorial) := by
  unfold a
  simp_rw [Finset.sum_mul]
  have h1 : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, d * (n.factorial / (k / d).factorial) =
      ∑ p ∈ (Finset.Icc 1 n).sigma Nat.divisors, p.2 * (n.factorial / (p.1 / p.2).factorial) :=
    (Finset.sum_sigma (Finset.Icc 1 n) Nat.divisors
      (fun p => p.2 * (n.factorial / (p.1 / p.2).factorial))).symm
  have h2 : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 (n / m), d * (n.factorial / m.factorial) =
      ∑ q ∈ (Finset.Icc 1 n).sigma (fun m => Finset.Icc 1 (n / m)),
        q.2 * (n.factorial / q.1.factorial) :=
    (Finset.sum_sigma (Finset.Icc 1 n) (fun m => Finset.Icc 1 (n / m))
      (fun q => q.2 * (n.factorial / q.1.factorial))).symm
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p => ⟨p.1 / p.2, p.2⟩) (fun q => ⟨q.2 * q.1, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hk1, hkn⟩, hdk, hk0⟩
    have hd0 : 0 < p.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hdk; omega
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdk
    have hm0 : 0 < p.1 / p.2 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hmle : p.1 / p.2 ≤ n := le_trans (Nat.div_le_self p.1 p.2) hkn
    have hdle : p.2 ≤ n / (p.1 / p.2) := (Nat.le_div_iff_mul_le hm0).2 (by rw [hmul]; exact hkn)
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hm0, hmle⟩, ⟨hd0, hdle⟩⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hm1, hmn⟩, ⟨hd1, hdn⟩⟩
    have hmul1 : 1 ≤ q.2 * q.1 := Nat.mul_pos hd1 hm1
    have hmuln : q.2 * q.1 ≤ n := le_trans (Nat.mul_le_mul_right q.1 hdn) (Nat.div_mul_le_self n q.1)
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨⟨hmul1, hmuln⟩, dvd_mul_right q.2 q.1, Nat.ne_of_gt hmul1⟩
  · intro p hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (by simp)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    exact Sigma.ext (Nat.mul_div_right q.1 hq.2.1) (by simp)
  · intro p _
    rfl

private lemma two_mul_sum_Icc (q : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 q, d = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma sum_Icc_cast (q : ℕ) :
    (∑ d ∈ Finset.Icc 1 q, (d : ℝ)) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_Icc q)
  push_cast at h
  linarith

private noncomputable def f (n m : ℕ) : ℝ :=
  if m = 0 then 0
  else ((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / (2 * (m.factorial : ℝ) * (n : ℝ) ^ 2)

private noncomputable def g (m : ℕ) : ℝ :=
  if m = 0 then 0 else 1 / (2 * (m : ℝ) ^ 2 * (m.factorial : ℝ))

private noncomputable def bound (m : ℕ) : ℝ :=
  1 / (m.factorial : ℝ)

private lemma a_div_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) = ∑' m : ℕ, f n m := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have ha : (a n : ℝ) = ∑ m ∈ Finset.Icc 1 n,
      (((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / 2) *
        ((n.factorial : ℝ) / (m.factorial : ℝ)) := by
    rw [a_eq n]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hdvd : m.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hm.2
    have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [sum_Icc_cast, Nat.cast_div hdvd hm0]
  have hsum : (a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) =
      ∑ m ∈ Finset.Icc 1 n, f n m := by
    rw [ha, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp only [f, hm0, ↓reduceIte]
    have hmf0 : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn0, hnf0, hmf0]
  rw [hsum, tsum_eq_sum]
  intro m hm
  by_cases hm0 : m = 0
  · simp [f, hm0]
  · have hmn : n < m := by
      rw [Finset.mem_Icc] at hm
      omega
    have hdiv0 : n / m = 0 := Nat.div_eq_of_lt hmn
    simp [f, hm0, hdiv0]

private lemma tendsto_div_cast_div (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hle : ∀ᶠ n : ℕ in atTop,
      1 / (m : ℝ) - 1 / (n : ℝ) ≤ ((n / m : ℕ) : ℝ) / (n : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by positivity
    have hnat : n < m * (n / m) + m := by
      have := Nat.div_add_mod n m
      have := Nat.mod_lt n hm
      omega
    have hreal : (n : ℝ) < (m : ℝ) * ((n / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hnat
    rw [div_sub_div _ _ hm0.ne' hn0.ne', div_le_div_iff₀ (mul_pos hm0 hn0) hn0]
    nlinarith
  have hge : ∀ᶠ n : ℕ in atTop,
      ((n / m : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by positivity
    have hnat : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hreal : (m : ℝ) * ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ hn0 hm0]
    linarith
  have hlim : Tendsto (fun n : ℕ => 1 / (m : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hle hge

private lemma tendsto_f (m : ℕ) :
    Tendsto (fun n : ℕ => f n m) atTop (nhds (g m)) := by
  by_cases hm0 : m = 0
  · simp [f, g, hm0]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
    have hev : ∀ᶠ n : ℕ in atTop,
        f n m = (1 / (2 * (m.factorial : ℝ))) * (((n / m : ℕ) : ℝ) / (n : ℝ)) *
          ((((n / m : ℕ) : ℝ) / (n : ℝ)) + 1 / (n : ℝ)) := by
      refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hmf0 : (m.factorial : ℝ) ≠ 0 := by positivity
      simp only [f, hm0, ↓reduceIte]
      field_simp [hn0, hmf0]
    rw [tendsto_congr' hev]
    have h1 := tendsto_div_cast_div m hm1
    have h2 := h1.add tendsto_one_div_atTop_nhds_zero_nat
    have h3 := (tendsto_const_nhds (x := (1 : ℝ) / (2 * (m.factorial : ℝ)))).mul (h1.mul h2)
    have hlim : (1 : ℝ) / (2 * (m.factorial : ℝ)) * (1 / (m : ℝ) * (1 / (m : ℝ) + 0)) = g m := by
      simp only [g, hm0, ↓reduceIte]
      ring
    rw [← hlim]
    refine h3.congr fun n => ?_
    ring

private lemma norm_f_le :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ‖f n m‖ ≤ bound m := by
  refine eventually_atTop.2 ⟨1, fun n hn m => ?_⟩
  by_cases hm0 : m = 0
  · simp [f, bound, hm0]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
    have hnn : 0 ≤ f n m := by
      simp only [f, hm0, ↓reduceIte]
      positivity
    rw [Real.norm_of_nonneg hnn]
    by_cases hmn : n < m
    · have hdiv0 : n / m = 0 := Nat.div_eq_of_lt hmn
      simp only [f, hm0, ↓reduceIte, hdiv0, Nat.cast_zero, zero_mul, zero_div, bound]
      positivity
    · have hmn' : m ≤ n := le_of_not_gt hmn
      have hq1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm1).2 (by simpa using hmn')
      have hqreal : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n m
      have hq1real : (1 : ℝ) ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast hq1
      have hnum : ((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) ≤
          2 * ((n : ℝ) / (m : ℝ)) ^ 2 := by
        have hsum : ((n / m : ℕ) : ℝ) + 1 ≤ 2 * ((n / m : ℕ) : ℝ) := by linarith
        nlinarith
      have hden_pos : (0 : ℝ) < 2 * (m.factorial : ℝ) * (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < n := by positivity
        positivity
      have hf_le : f n m ≤ 1 / ((m : ℝ) ^ 2 * (m.factorial : ℝ)) := by
        simp only [f, hm0, ↓reduceIte]
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hm0' : (m : ℝ) ≠ 0 := by positivity
        have h1 : 2 * ((n : ℝ) / (m : ℝ)) ^ 2 * ((m : ℝ) ^ 2 * (m.factorial : ℝ)) =
            2 * (m.factorial : ℝ) * (n : ℝ) ^ 2 := by
          field_simp [hn0, hm0']
        calc ((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) * ((m : ℝ) ^ 2 * (m.factorial : ℝ))
            ≤ 2 * ((n : ℝ) / (m : ℝ)) ^ 2 * ((m : ℝ) ^ 2 * (m.factorial : ℝ)) := by gcongr
          _ = 1 * (2 * (m.factorial : ℝ) * (n : ℝ) ^ 2) := by linarith
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have hbound : 1 / ((m : ℝ) ^ 2 * (m.factorial : ℝ)) ≤ bound m := by
        simp only [bound]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < m.factorial by positivity]
      exact le_trans hf_le hbound

private lemma summable_bound : Summable bound := by
  convert Real.summable_pow_div_factorial 1 using 1
  ext m
  simp [bound]

private lemma summable_g : Summable g := by
  refine Summable.of_nonneg_of_le (fun m => by by_cases hm : m = 0 <;> simp [g, hm]; positivity)
    (fun m => ?_) summable_bound
  by_cases hm0 : m = 0
  · simp [g, bound, hm0]
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    simp only [g, hm0, ↓reduceIte, bound]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) < m.factorial by positivity]

private lemma factorial_add_six (k : ℕ) :
    720 * 7 ^ k ≤ (k + 6).factorial := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.factorial_succ, pow_succ']
    have : 7 ≤ k + 6 + 1 := by omega
    nlinarith

private lemma c_bounds :
    (0.5732 : ℝ) ≤ ∑' m : ℕ, g m ∧ ∑' m : ℕ, g m < 0.5733 := by
  have hsplit : ∑' m : ℕ, g m = (∑ m ∈ Finset.range 6, g m) + ∑' k : ℕ, g (k + 6) :=
    (summable_g.sum_add_tsum_nat_add 6).symm
  have hhead : ∑ m ∈ Finset.range 6, g m = 495269 / 864000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [g, Nat.factorial]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, g (k + 6) := by
    refine tsum_nonneg fun k => ?_
    simp only [g, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    positivity
  have hgeom_sum : Summable (fun k : ℕ => (1 / 51840 : ℝ) * (1 / 7 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_summable : Summable (fun k : ℕ => g (k + 6)) :=
    (summable_nat_add_iff 6).2 summable_g
  have htail_le : ∑' k : ℕ, g (k + 6) ≤ ∑' k : ℕ, (1 / 51840 : ℝ) * (1 / 7 : ℝ) ^ k := by
    refine htail_summable.tsum_le_tsum (fun k => ?_) hgeom_sum
    simp only [g, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hfac : (720 : ℝ) * 7 ^ k ≤ ((k + 6).factorial : ℝ) := by
      exact_mod_cast factorial_add_six k
    have hsq : (36 : ℝ) ≤ ((k + 6 : ℕ) : ℝ) ^ 2 := by
      have : (6 : ℝ) ≤ ((k + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 k
      nlinarith
    have hprod : (51840 : ℝ) * 7 ^ k ≤ 2 * ((k + 6 : ℕ) : ℝ) ^ 2 * ((k + 6).factorial : ℝ) := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 7) k]
    rw [one_div]
    calc
      (2 * ((k + 6 : ℕ) : ℝ) ^ 2 * ((k + 6).factorial : ℝ))⁻¹
          ≤ (51840 * (7 : ℝ) ^ k)⁻¹ := by
            gcongr
      _ = (1 / 51840 : ℝ) * (1 / 7 : ℝ) ^ k := by
            rw [mul_inv, one_div, one_div, inv_pow]
  have hgeom_val : ∑' k : ℕ, (1 / 51840 : ℝ) * (1 / 7 : ℝ) ^ k = 7 / 311040 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  constructor
  · linarith
  · linarith

end OMA.A356459Proof

open OMA.A356459Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := by
  refine ⟨∑' m : ℕ, g m, c_bounds.1, c_bounds.2, ?_⟩
  set c : ℝ := ∑' m : ℕ, g m
  have hc0 : c ≠ 0 := by linarith [c_bounds.1]
  have h_tendsto :
      Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a356459.a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2))
        Filter.atTop (nhds c) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (OMA.S_oeis_a356459.a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) = ∑' m : ℕ, f n m :=
      Filter.eventually_atTop.2 ⟨1, fun n hn => a_div_eq_tsum hn⟩
    rw [Filter.tendsto_congr' hev]
    exact tendsto_tsum_of_dominated_convergence summable_bound tendsto_f norm_f_le
  have h_one :
      Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a356459.a n : ℝ) / (c * (n.factorial : ℝ) * (n : ℝ) ^ 2))
        Filter.atTop (nhds 1) := by
    have h_eq :
        (fun n : ℕ => (OMA.S_oeis_a356459.a n : ℝ) / (c * (n.factorial : ℝ) * (n : ℝ) ^ 2)) =
          (fun n : ℕ => ((OMA.S_oeis_a356459.a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2)) / c) := by
      ext n
      ring
    rw [h_eq]
    simpa [div_self hc0] using h_tendsto.div_const c
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact h_one
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hnf0 : (n.factorial : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero hc0 hnf0) (pow_ne_zero 2 hn0)
