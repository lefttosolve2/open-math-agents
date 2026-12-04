import OMAStatements.S_mo_386491
import Mathlib

open OMA.S_mo_386491
open Filter
open scoped BigOperators Topology

lemma mo386491_term_zero (K : ℂ → ℂ) (a u : ℂ) :
    term K a u 0 = 1 / u := by
  simp [term]

lemma mo386491_term_succ (K : ℂ → ℂ) (a u : ℂ) (n : ℕ) :
    term K a u (n + 1) =
      term K a u n * (K (u + (n : ℂ) * a) / (u + ((n + 1 : ℕ) : ℂ) * a)) := by
  unfold term
  rw [Finset.prod_range_succ (fun j => K (u + (j : ℂ) * a)) n,
    Finset.prod_range_succ (fun j => u + (j : ℂ) * a) (n + 1)]
  rw [mul_div_mul_comm]

lemma mo386491_term_shift (K : ℂ → ℂ) (a u : ℂ) (n : ℕ) (hu : u ≠ 0) :
    u * term K a u (n + 1) = K u * term K a (u + a) n := by
  unfold term
  rw [Finset.prod_range_succ' (fun j => K (u + (j : ℂ) * a)) n,
    Finset.prod_range_succ' (fun j => u + (j : ℂ) * a) (n + 1)]
  have he (j : ℕ) : u + ((j + 1 : ℕ) : ℂ) * a = u + a + (j : ℂ) * a := by
    push_cast
    ring
  simp only [he, Nat.cast_zero, zero_mul, add_zero]
  rw [← mul_div_assoc, mul_comm u, mul_div_mul_right _ _ hu, mul_comm _ (K u),
    mul_div_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := by
  intro a ha K M U hM hU hK
  have hre (u : ℂ) (n : ℕ) :
      (u + (n : ℂ) * (a : ℂ)).re = u.re + (n : ℝ) * a := by
    simp [Complex.add_re, Complex.mul_re]
  have hshift (u : ℂ) (hu : U ≤ u.re) : U ≤ (u + (a : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hbase (n : ℕ) : 0 < U + (n : ℝ) * a := by positivity
  have hnorm (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
      U + (n : ℝ) * a ≤ ‖u + (n : ℂ) * (a : ℂ)‖ := by
    calc
      _ ≤ (u + (n : ℂ) * (a : ℂ)).re := by rw [hre]; linarith
      _ ≤ _ := Complex.re_le_norm _
  have hnz (u : ℂ) (hu : U ≤ u.re) : u ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hu
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M - U) / a)
  have hlarge : 2 * M ≤ U + (N : ℝ) * a := by
    have hh := (div_lt_iff₀ ha).mp hN
    linarith
  have hratio (n : ℕ) (hn : N ≤ n) : M / (U + (n : ℝ) * a) ≤ 1 / 2 := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn' ha.le
    apply (div_le_iff₀ (hbase n)).2
    linarith
  let B : ℕ → ℝ := fun n =>
    (∏ j ∈ Finset.range n, M / (U + ((j + 1 : ℕ) : ℝ) * a)) / U
  have hB (n : ℕ) : 0 ≤ B n := by
    dsimp [B]
    exact div_nonneg (Finset.prod_nonneg fun j _ => div_nonneg hM (hbase (j + 1)).le) hU.le
  have hBstep (n : ℕ) : B (n + 1) = B n * (M / (U + ((n + 1 : ℕ) : ℝ) * a)) := by
    dsimp [B]
    rw [Finset.prod_range_succ]
    ring
  have hBs : Summable B := by
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (hB (n + 1)), Real.norm_of_nonneg (hB n), hBstep]
    simpa only [mul_comm (B n)] using
      mul_le_mul_of_nonneg_left (hratio (n + 1) (by omega)) (hB n)
  have hbound (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
      ‖term K (a : ℂ) u n‖ ≤ B n := by
    induction n with
    | zero =>
        rw [mo386491_term_zero, norm_div, norm_one]
        simp only [B, Finset.range_zero, Finset.prod_empty]
        have hh : U ≤ ‖u‖ := hu.trans (Complex.re_le_norm _)
        exact div_le_div_of_nonneg_left zero_le_one hU hh
    | succ n ih =>
        rw [mo386491_term_succ, norm_mul, norm_div, hBstep]
        refine mul_le_mul ih ?_ (by positivity) (hB n)
        have hk := hK (u + (n : ℂ) * (a : ℂ)) (by
          rw [hre]
          exact hu.trans (le_add_of_nonneg_right (by positivity)))
        exact (div_le_div_of_nonneg_right hk (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left hM (hbase (n + 1)) (hnorm u hu (n + 1)))
  let F : ℂ → ℂ := fun u => ∑' n, term K (a : ℂ) u n
  have hs (u : ℂ) (hu : U ≤ u.re) : HasSum (fun n => term K (a : ℂ) u n) (F u) :=
    (hBs.of_norm_bounded (hbound u hu)).hasSum
  have heq (u : ℂ) (hu : U ≤ u.re) : u * F u - 1 = K u * F (u + (a : ℂ)) := by
    have ht : HasSum (fun n => u * term K (a : ℂ) u (n + 1)) (K u * F (u + (a : ℂ))) := by
      simpa only [mo386491_term_shift K (a : ℂ) u _ (hnz u hu)] using
        (hs (u + (a : ℂ)) (hshift u hu)).mul_left (K u)
    have hh := (hasSum_nat_add_iff (f := fun n => u * term K (a : ℂ) u n) 1).mp ht
    have he := ((hs u hu).mul_left u).unique hh
    simp [mo386491_term_zero, hnz u hu] at he
    rw [he]
    ring
  let C : ℝ := ∑' n, B n
  have hF (u : ℂ) (hu : U ≤ u.re) : ‖F u‖ ≤ C := by
    have hsn : Summable (fun n => ‖term K (a : ℂ) u n‖) :=
      hBs.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound u hu)
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (hbound u hu) hBs)
  refine ⟨F, hs, heq, ⟨C, hF⟩, ?_⟩
  intro G hG hbounded
  obtain ⟨D, hD⟩ := hbounded
  have hdiff (u : ℂ) (hu : U ≤ u.re) :
      G u - F u = K u * (G (u + (a : ℂ)) - F (u + (a : ℂ))) / u := by
    apply (eq_div_iff (hnz u hu)).2
    linear_combination hG u hu - heq u hu
  have hcontract (u : ℂ) (hu : U ≤ u.re) (hl : U + (N : ℝ) * a ≤ u.re) :
      ‖G u - F u‖ ≤ (1 / 2 : ℝ) * ‖G (u + (a : ℂ)) - F (u + (a : ℂ))‖ := by
    rw [hdiff u hu, norm_div, norm_mul, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr (hnz u hu)
    apply (div_le_iff₀ hp).2
    have hh := (hlarge.trans hl).trans (Complex.re_le_norm u)
    linarith [hK u hu]
  have hpow (n : ℕ) (u : ℂ) (hu : U ≤ u.re) (hl : U + (N : ℝ) * a ≤ u.re) :
      ‖G u - F u‖ ≤ (1 / 2 : ℝ) ^ n * (D + C) := by
    induction n generalizing u with
    | zero => simpa only [pow_zero, one_mul] using
        (norm_sub_le (G u) (F u)).trans (add_le_add (hD u hu) (hF u hu))
    | succ n ih =>
        have hl' : U + (N : ℝ) * a ≤ (u + (a : ℂ)).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        calc
          _ ≤ (1 / 2 : ℝ) * ‖G (u + (a : ℂ)) - F (u + (a : ℂ))‖ := hcontract u hu hl
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (D + C)) :=
            mul_le_mul_of_nonneg_left (ih _ (hshift u hu) hl') (by norm_num)
          _ = _ := by rw [pow_succ]; ring
  have htail (u : ℂ) (hu : U ≤ u.re) (hl : U + (N : ℝ) * a ≤ u.re) : G u = F u := by
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (D + C)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const (D + C)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => hpow n u hu hl)))
  have hprop (n : ℕ) (u : ℂ) (hu : U ≤ u.re)
      (hl : U + (N : ℝ) * a ≤ u.re + (n : ℝ) * a) : G u = F u := by
    induction n generalizing u with
    | zero =>
        apply htail u hu
        simpa using hl
    | succ n ih =>
        have hl' : U + (N : ℝ) * a ≤ (u + (a : ℂ)).re + (n : ℝ) * a := by
          simp only [Complex.add_re, Complex.ofReal_re]
          push_cast at hl
          linarith
        apply sub_eq_zero.mp
        rw [hdiff u hu, ih _ (hshift u hu) hl', sub_self, mul_zero, zero_div]
  intro u hu
  exact hprop N u hu (by linarith)
