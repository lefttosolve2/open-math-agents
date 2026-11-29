import OMAStatements.S_oeis_a356459
import Mathlib

/-!
# Proof of OEIS A356459 Asymptotic

We prove that `a(n) ~ c * n! * n^2` as `n -> ∞`, where
`c = ∑' m : ℕ, 1 / (2 * (m + 1)^2 * (m + 1)!)` satisfies `0.5732 ≤ c < 0.5733`.

Reindexing the double sum `a(n) = ∑_{k=1}^n ∑_{d|k} d * (n! / (k/d)!)` by `m = k / d` gives
`a(n) / (n! * n^2) = ∑_{m=1}^n (1 / m!) * (⌊n/m⌋ * (⌊n/m⌋ + 1) / (2 * n^2))`.
Dominated convergence for `tsum` with majorant `1 / (m^2 * m!)` yields the limit `c`,
and truncating the series at 5 terms bounds `c` within `[0.5732, 0.5733)`.
-/

namespace OMA.A356459Proof

open OMA.S_oeis_a356459 Filter Topology

private noncomputable def term (m : ℕ) : ℝ :=
  1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1).factorial : ℝ))

private noncomputable def c : ℝ :=
  ∑' m : ℕ, term m

private lemma two_pow_le_factorial_succ (m : ℕ) : 2 ^ m ≤ (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 2 ^ m * 2 ≤ (m + 1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (m + 1).factorial * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 2) * (m + 1).factorial := Nat.mul_comm _ _

private lemma term_nonneg (m : ℕ) : 0 ≤ term m := by
  unfold term
  positivity

private lemma term_le_inv_two_pow (m : ℕ) : term m ≤ (1 / 2 : ℝ) ^ m := by
  unfold term
  rw [one_div_pow]
  have h1 : (2 : ℝ) ^ m ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ m
  have h2 : (1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have h3 : (2 : ℝ) ^ m ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1).factorial : ℝ) := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  exact one_div_le_one_div_of_le (by positivity) h3

private lemma summable_term : Summable term :=
  Summable.of_nonneg_of_le term_nonneg term_le_inv_two_pow
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma factorial_add_six_ge (m : ℕ) : 720 * 2 ^ m ≤ (m + 6).factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, show m + 1 + 6 = (m + 6) + 1 by omega, Nat.factorial_succ]
    calc 720 * (2 ^ m * 2) = 2 * (720 * 2 ^ m) := by ring
      _ ≤ (m + 7) * (m + 6).factorial := Nat.mul_le_mul (by omega) ih

private lemma c_bounds : 0.5732 ≤ c ∧ c < 0.5733 := by
  have hsplit := summable_term.sum_add_tsum_nat_add 5
  have hpart : ∑ m ∈ Finset.range 5, term m = 495269 / 864000 := by
    simp [Finset.sum_range_succ, term, Nat.factorial]
    norm_num
  constructor
  · have htail_nonneg : 0 ≤ ∑' m : ℕ, term (m + 5) :=
      tsum_nonneg (fun m => term_nonneg (m + 5))
    rw [c, ← hsplit, hpart]
    linarith
  · have htail_le : ∀ m : ℕ, term (m + 5) ≤ (1 / 51840 : ℝ) * (1 / 2 : ℝ) ^ m := by
      intro m
      unfold term
      rw [one_div_pow, one_div_mul_one_div]
      have hfac : (720 : ℝ) * (2 : ℝ) ^ m ≤ ((m + 5 + 1).factorial : ℝ) := by
        exact_mod_cast factorial_add_six_ge m
      have hsq : (36 : ℝ) ≤ ((m + 5 + 1 : ℕ) : ℝ) ^ 2 := by
        have : (6 : ℝ) ≤ ((m + 5 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ m + 5 + 1)
        nlinarith
      have hden : (51840 : ℝ) * (2 : ℝ) ^ m ≤
          2 * ((m + 5 + 1 : ℕ) : ℝ) ^ 2 * ((m + 5 + 1).factorial : ℝ) := by
        have hpos : (0 : ℝ) ≤ 720 * (2 : ℝ) ^ m := by positivity
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have hgeom : Summable (fun m : ℕ => (1 / 51840 : ℝ) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_sum : ∑' m : ℕ, term (m + 5) ≤ 1 / 25920 := by
      calc ∑' m : ℕ, term (m + 5)
          ≤ ∑' m : ℕ, (1 / 51840 : ℝ) * (1 / 2 : ℝ) ^ m :=
            (summable_term.comp_injective (add_left_injective 5)).tsum_le_tsum htail_le hgeom
        _ = (1 / 51840 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
        _ = (1 / 51840 : ℝ) * (1 - 1 / 2)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 / 25920 := by norm_num
    rw [c, ← hsplit, hpart]
    linarith

private lemma two_mul_sum_Icc (M : ℕ) : 2 * ∑ d ∈ Finset.Icc 1 M, d = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), mul_add, ih]
    ring

private lemma a_eq_reindexed (n : ℕ) :
    a n = ∑ m ∈ Finset.Icc 1 n, (∑ d ∈ Finset.Icc 1 (n / m), d) * (n.factorial / m.factorial) := by
  unfold a
  have hrew : ∑ m ∈ Finset.Icc 1 n, (∑ d ∈ Finset.Icc 1 (n / m), d) * (n.factorial / m.factorial) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 (n / m), d * (n.factorial / m.factorial) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
  rw [hrew, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkn⟩, hdk, hk0⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hmd : k / d * d = k := Nat.div_mul_cancel hdk
    have hm1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd1
    have hmn : k / d ≤ n := le_trans (Nat.div_le_self k d) hkn
    have hdm : d ≤ n / (k / d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmd]; exact hkn)
    exact ⟨⟨hm1, hmn⟩, ⟨hd1, hdm⟩⟩
  · intro ⟨k1, d1⟩ hp1 ⟨k2, d2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hdiv, hd⟩
    subst hd
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
    have h1 : k1 / d1 * d1 = k1 := Nat.div_mul_cancel hp1.2.1
    have h2 : k2 / d1 * d1 = k2 := Nat.div_mul_cancel hp2.2.1
    have hk : k1 = k2 := by rw [← h1, ← h2, hdiv]
    subst hk
    rfl
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, hmn⟩, ⟨hd1, hdm⟩⟩
    refine ⟨⟨m * d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hk1 : 1 ≤ m * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hkn : m * d ≤ n := le_trans (Nat.mul_le_mul_left m hdm) (Nat.mul_div_le n m)
      exact ⟨⟨hk1, hkn⟩, dvd_mul_left d m, by omega⟩
    · simp only [Nat.mul_div_cancel _ (by omega : 0 < d)]
  · intro ⟨k, d⟩ _
    rfl

private noncomputable def f (n m : ℕ) : ℝ :=
  if m + 1 ≤ n then
    (1 / ((m + 1).factorial : ℝ)) *
      (((n / (m + 1) : ℕ) : ℝ) * (((n / (m + 1) : ℕ) : ℝ) + 1) / (2 * (n : ℝ) ^ 2))
  else 0

private lemma a_div_eq_tsum (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) = ∑' m : ℕ, f n m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have htsum : ∑' m : ℕ, f n m = ∑ m ∈ Finset.range n, f n m := by
    refine tsum_eq_sum fun m hm => ?_
    simp only [Finset.mem_range, not_lt] at hm
    simp only [f, show ¬ m + 1 ≤ n by omega, ↓reduceIte]
  rw [htsum, a_eq_reindexed]
  push_cast
  rw [Finset.sum_div]
  refine (Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_).symm.symm
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_range]
    omega
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm1 : m - 1 + 1 = m := by omega
    simp only [f, hm1, hm.2, ↓reduceIte]
    have hdvd : m.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hm.2
    have hdiv_cast : ((n.factorial / m.factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) / (m.factorial : ℝ) := by
      rw [Nat.cast_div hdvd (by exact_mod_cast Nat.factorial_ne_zero m)]
    have htri : (∑ d ∈ Finset.Icc 1 (n / m), (d : ℝ)) =
        ((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / 2 := by
      have h2 : ((2 * ∑ d ∈ Finset.Icc 1 (n / m), d : ℕ) : ℝ) =
          ((n / m * (n / m + 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_sum_Icc (n / m)
      push_cast at h2
      linarith
    rw [hdiv_cast, htri]
    have hmfac_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp

private lemma norm_f_le (n m : ℕ) : ‖f n m‖ ≤ 2 * term m := by
  have hnonneg : 0 ≤ f n m := by
    unfold f
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg hnonneg]
  unfold f term
  split_ifs with hle
  · have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hM_pos : 1 ≤ n / (m + 1) := Nat.div_pos hle (Nat.succ_pos m)
    have hM_le : ((n / (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]
      exact_mod_cast Nat.mul_div_le n (m + 1)
    have hM1 : ((n / (m + 1) : ℕ) : ℝ) + 1 ≤ 2 * ((n / (m + 1) : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n / (m + 1) : ℕ) : ℝ) := by exact_mod_cast hM_pos
      linarith
    have hprod : ((n / (m + 1) : ℕ) : ℝ) * (((n / (m + 1) : ℕ) : ℝ) + 1) ≤
        2 * ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      calc ((n / (m + 1) : ℕ) : ℝ) * (((n / (m + 1) : ℕ) : ℝ) + 1)
          ≤ ((n / (m + 1) : ℕ) : ℝ) * (2 * ((n / (m + 1) : ℕ) : ℝ)) := by
            gcongr
        _ = 2 * ((n / (m + 1) : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 2 * ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
            gcongr
    have hfrac : ((n / (m + 1) : ℕ) : ℝ) * (((n / (m + 1) : ℕ) : ℝ) + 1) / (2 * (n : ℝ) ^ 2) ≤
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 =
          2 * (n : ℝ) ^ 2 := by
        field_simp
      nlinarith
    have hfac_nonneg : (0 : ℝ) ≤ 1 / ((m + 1).factorial : ℝ) := by positivity
    calc (1 / ((m + 1).factorial : ℝ)) *
          (((n / (m + 1) : ℕ) : ℝ) * (((n / (m + 1) : ℕ) : ℝ) + 1) / (2 * (n : ℝ) ^ 2))
        ≤ (1 / ((m + 1).factorial : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac hfac_nonneg
      _ = 2 * (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1).factorial : ℝ))) := by
          ring
  · positivity

private lemma tendsto_div_cast_div (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlower : Tendsto (fun n : ℕ => 1 / (k : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / (k : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (n : ℝ) < (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0 < k)
    have h1 : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
      have : (n : ℝ) / (k : ℝ) < ((n / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hk_pos).mpr (by linarith)
      linarith
    have h2 : ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) ≤ ((n / k : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hn_pos.le
    have h3 : ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) = 1 / (k : ℝ) - 1 / (n : ℝ) := by
      field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]
      exact_mod_cast Nat.mul_div_le n k
    have h2 : ((n / k : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    have h3 : ((n : ℝ) / (k : ℝ)) / (n : ℝ) = 1 / (k : ℝ) := by
      field_simp
    linarith

private lemma tendsto_f (m : ℕ) : Tendsto (fun n : ℕ => f n m) atTop (nhds (term m)) := by
  have h1 : Tendsto (fun n : ℕ => ((n / (m + 1) : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds (1 / ((m + 1 : ℕ) : ℝ))) :=
    tendsto_div_cast_div (m + 1) (Nat.succ_pos m)
  have h2 : Tendsto (fun n : ℕ => (((n / (m + 1) : ℕ) : ℝ) + 1) / (n : ℝ))
      atTop (nhds (1 / ((m + 1 : ℕ) : ℝ))) := by
    have hadd : Tendsto (fun n : ℕ => ((n / (m + 1) : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ))
        atTop (nhds (1 / ((m + 1 : ℕ) : ℝ) + 0)) :=
      h1.add tendsto_one_div_atTop_nhds_zero_nat
    simp only [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [add_div]
  have hprod : Tendsto
      (fun n : ℕ => (1 / (2 * ((m + 1).factorial : ℝ))) *
        ((((n / (m + 1) : ℕ) : ℝ) / (n : ℝ)) * ((((n / (m + 1) : ℕ) : ℝ) + 1) / (n : ℝ))))
      atTop
      (nhds ((1 / (2 * ((m + 1).factorial : ℝ))) *
        ((1 / ((m + 1 : ℕ) : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ))))) :=
    tendsto_const_nhds.mul (h1.mul h2)
  have hlim : (1 / (2 * ((m + 1).factorial : ℝ))) *
      ((1 / ((m + 1 : ℕ) : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ))) = term m := by
    unfold term
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  simp only [f, hn, ↓reduceIte]
  ring

private lemma tendsto_a_div :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2)) atTop (nhds c) := by
  have hdom : Tendsto (fun n : ℕ => ∑' m : ℕ, f n m) atTop (nhds (∑' m : ℕ, term m)) :=
    tendsto_tsum_of_dominated_convergence (summable_term.mul_left 2) tendsto_f
      (Eventually.of_forall fun n m => norm_f_le n m)
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (a_div_eq_tsum n hn).symm

theorem main_proof : ∃ c : ℝ, 0.5732 ≤ c ∧ c < 0.5733 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ) * (n : ℝ) ^ 2) := by
  refine ⟨c, c_bounds.1, c_bounds.2, ?_⟩
  have hc_pos : 0 < c := by linarith [c_bounds.1]
  have hne : ∀ᶠ n : ℕ in atTop, c * (n.factorial : ℝ) * (n : ℝ) ^ 2 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have h1 : Tendsto (fun n : ℕ => ((a n : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2)) / c)
      atTop (nhds (c / c)) :=
    tendsto_a_div.div_const c
  rw [div_self hc_pos.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp only [Pi.div_apply]
  ring

end OMA.A356459Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := by
  exact OMA.A356459Proof.main_proof
