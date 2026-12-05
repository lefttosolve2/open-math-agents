import OMAReductions.R_Green43_green_43_R2

/-!
# Incidence supply for Green's Problem 43 (step H1)

We prove that for every `δ > 0` and all large `N`, every choice of residues `a p` gives at least
`N^(1-δ)` incidences between integers `n ∈ [1, N]` and primes `p ∈ [x, 2x)`, `x = N^0.51`, with
`p ∣ n - a p`.

Proof: double counting turns the incidence sum into `∑_p #{n ≤ N : p ∣ n - a p}`, and each term is
at least `⌊N/p⌋ ≥ N/(2x) - 1`. The number of primes in `[x, 2x)` is bounded below by a
Chebyshev-type estimate obtained from the Erdős argument for Bertrand's postulate: the central
binomial coefficient `C(2n, n) > 4^n/n` is at most `(2n)^√(2n) · 4^(2n/3) · (2n)^K`, where `K` is
the number of primes in `(n, 2n]`, giving `K ≥ n / (4 log 2n)` for large `n`. Elementary
asymptotics (`log = o(x^δ)`) finish the bound.
-/

namespace G43H1

open Nat Finset

theorem cb_bound (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ #{p ∈ Ioc n (2 * n) | p.Prime} := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  rw [← prod_pow_factorization_centralBinom,
    ← prod_filter_mul_prod_filter_not (range (2 * n + 1)) (· ≤ n)]
  apply mul_le_mul'
  · have hA : ∏ p ∈ range (2 * n + 1) with p ≤ n, f p = ∏ p ∈ range (2 * n / 3 + 1), f p := by
      symm
      apply prod_subset
      · intro p hp
        simp only [mem_range, mem_filter] at hp ⊢
        omega
      · intro p hp hp'
        simp only [mem_range, mem_filter, not_lt] at hp hp'
        have h1 : 2 * n < 3 * p := by omega
        by_cases hpr : p.Prime
        · simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hp.2 h1]
        · simp [f, factorization_eq_zero_of_not_prime _ hpr]
    rw [hA]
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · have hB : ∏ p ∈ (range (2 * n + 1)).filter (fun p => ¬ p ≤ n), f p =
        ∏ p ∈ ((range (2 * n + 1)).filter (fun p => ¬ p ≤ n)).filter Nat.Prime, f p := by
      symm
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [hB]
    refine (Finset.prod_le_pow_card _ _ (2 * n) fun p _ =>
      pow_factorization_choose_le (mul_pos two_pos n_pos)).trans ?_
    refine pow_right_mono₀ n2_pos (card_le_card fun p hp => ?_)
    simp only [mem_filter, mem_range, mem_Ioc, not_le] at hp ⊢
    exact ⟨⟨hp.1.2, by omega⟩, hp.2⟩

theorem K_log (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 4 < Real.log n + (√(2 * (n : ℝ)) + #{p ∈ Ioc n (2 * n) | p.Prime}) * Real.log (2 * n)
      + (2 * n / 3) * Real.log 4 := by
  set K := #{p ∈ Ioc n (2 * n) | p.Prime}
  have h1 : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ K) :=
    (four_pow_lt_mul_centralBinom n hn).trans_le
      (Nat.mul_le_mul_left _ (cb_bound n (by omega)))
  have h2 : ((4 : ℝ) ^ n) < (n : ℝ) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ K) := by
    exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul hnpos.ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at h3
  have hs : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ √(2 * (n : ℝ)) := by
    have := @Real.nat_sqrt_le_real_sqrt (2 * n)
    simpa using this
  have hd : (((2 * n / 3 : ℕ)) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    simpa using this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl2 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hs hl2, mul_le_mul_of_nonneg_right hd hl4]

theorem K_ge (n : ℕ) (hn : 1280000 ≤ n) :
    (n : ℝ) ≤ 4 * Real.log (2 * n) * #{p ∈ Ioc n (2 * n) | p.Prime} := by
  have h := K_log n (by omega)
  set K : ℝ := ((#{p ∈ Ioc n (2 * n) | p.Prime} : ℕ) : ℝ)
  have hnR : (1280000 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := 2 * n with hu
  set s := √u with hs_def
  set t := √s with ht_def
  have hu0 : 0 ≤ u := by positivity
  have hss : s * s = u := Real.mul_self_sqrt hu0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have htt : t * t = s := Real.mul_self_sqrt hs0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs40 : 1600 ≤ s := by
    rw [hs_def]; apply Real.le_sqrt_of_sq_le; nlinarith
  have ht40 : 40 ≤ t := by
    rw [ht_def]; apply Real.le_sqrt_of_sq_le; nlinarith
  have htpos : 0 < t := by linarith
  have hlogu : Real.log u = 4 * Real.log t := by
    rw [← hss, ← htt, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have hlogn : Real.log (n : ℝ) ≤ Real.log u := Real.log_le_log (by linarith) (by linarith)
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  -- n = t^4 / 2, √(2n) = t^2
  have hn4 : (n : ℝ) = t * t * (t * t) / 2 := by rw [htt, hss, hu]; ring
  have hlu : Real.log u ≤ 4 * t := by rw [hlogu]; linarith
  have hlu0 : 0 ≤ Real.log u := by rw [hlogu]; positivity
  have key : (n : ℝ) / 4 ≤ K * Real.log u := by
    have e1 : (n : ℝ) * Real.log 4 / 3 - Real.log n - s * Real.log u ≤ K * Real.log u := by nlinarith
    have e2 : s * Real.log u ≤ t * t * (4 * t) := by
      rw [← htt]; exact mul_le_mul_of_nonneg_left hlu (by positivity)
    have e3 : (n : ℝ) * 1.38 / 3 ≤ (n : ℝ) * Real.log 4 / 3 := by nlinarith
    nlinarith [mul_pos htpos htpos]
  linarith

theorem count_ge (N p : ℕ) (hp : 0 < p) (a : ℤ) :
    N / p ≤ #{n ∈ Icc (1 : ℤ) N | (p : ℤ) ∣ n - a} := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  set n0 : ℤ := (a - 1) % p + 1
  have hn0a : 0 ≤ (a - 1) % p := Int.emod_nonneg _ hpZ.ne'
  have hn0b : (a - 1) % p < p := Int.emod_lt_of_pos _ hpZ
  have hdiv : (p : ℤ) ∣ n0 - a := by
    have : n0 - a = (a - 1) % p - (a - 1) := by ring
    rw [this, Int.emod_def]
    exact ⟨-((a - 1) / p), by ring⟩
  have hq : ((N / p : ℕ) : ℤ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  calc N / p = #(range (N / p)) := by simp
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun k : ℕ => n0 + (k : ℤ) * p)
      · intro k hk
        simp only [coe_range, Set.mem_Iio] at hk
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
        have hk' : ((k : ℕ) : ℤ) + 1 ≤ ((N / p : ℕ) : ℤ) := by exact_mod_cast hk
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        have : n0 + (k : ℤ) * p - a = (n0 - a) + p * k := by ring
        rw [this]; exact dvd_add hdiv (dvd_mul_right _ _)
      · intro k _ l _ hkl
        simp only at hkl
        have : (k : ℤ) * p = l * p := by linarith
        exact_mod_cast mul_right_cancel₀ hpZ.ne' this

open Classical in
theorem main_bound (N : ℕ) (x δ : ℝ) (a : ℕ → ℤ) (hx1 : 1280000 ≤ x) (h4 : 4 * x ≤ N)
    (hL : 16 * Real.log (4 * x) ≤ x) (hD : 32 * Real.log (4 * x) ≤ (N : ℝ) ^ δ) :
    (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, ((((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℕ) : ℝ) := by
  set S := (range (N + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x
  have hxpos : 0 < x := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  -- double counting
  have hsum : ∑ p ∈ S, N / p ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, ((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.Icc (1 : ℤ) N)
      (t := range (N + 1)) (r := fun n p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧
        (p : ℤ) ∣ (n - a p))
    unfold bipartiteAbove bipartiteBelow at this
    rw [this]
    calc ∑ p ∈ S, N / p
        ≤ ∑ p ∈ S, #{n ∈ Finset.Icc (1 : ℤ) N | Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧
          (p : ℤ) ∣ (n - a p)} := by
          apply sum_le_sum
          intro p hp
          simp only [S, mem_filter] at hp
          have := count_ge N p hp.2.1.pos (a p)
          refine this.trans (le_of_eq (congrArg card (filter_congr fun n _ => ?_)))
          exact ⟨fun h => ⟨hp.2.1, hp.2.2.1, hp.2.2.2, h⟩, fun h => h.2.2.2⟩
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hsumR : (#S : ℝ) * ((N : ℝ) / (2 * x) - 1) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N,
      ((((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℕ) : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hsum
    push_cast at hc
    refine le_trans ?_ hc
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    simp only [S, mem_filter] at hp
    have hp0 : 0 < p := hp.2.1.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have h1 : N < p * (N / p + 1) := by
      have := Nat.div_add_mod N p
      have := Nat.mod_lt N hp0
      nlinarith
    have h1R : (N : ℝ) < p * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h2 : (N : ℝ) / (2 * x) ≤ N / p := by
      apply div_le_div_of_nonneg_left hNpos.le hpR hp.2.2.2.le
    have h3 : (N : ℝ) / p < ((N / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hpR]; linarith
    linarith
  -- Chebyshev-type count
  set n := ⌈x⌉₊ with hn_def
  have hxn : x ≤ n := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
  have hn_large : 1280000 ≤ n := by
    have : (1280000 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hK := K_ge n hn_large
  set K := #{p ∈ Ioc n (2 * n) | p.Prime}
  have hKS : K ≤ #S + 2 := by
    have hsub : {p ∈ Ioc n (2 * n) | p.Prime} ⊆ S ∪ {2 * n - 1, 2 * n} := by
      intro p hp
      simp only [mem_filter, mem_Ioc] at hp
      have hpR1 : (n : ℝ) < p := by exact_mod_cast hp.1.1
      have hpR2 : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp.1.2
      by_cases hlt : (p : ℝ) < 2 * x
      · apply mem_union_left
        simp only [S, mem_filter, mem_range]
        refine ⟨?_, hp.2, by linarith, hlt⟩
        have : (p : ℝ) < N + 1 := by linarith
        exact_mod_cast this
      · apply mem_union_right
        have : (2 * n : ℝ) < p + 2 := by linarith
        have : 2 * n < p + 2 := by exact_mod_cast this
        simp only [mem_insert, mem_singleton]
        omega
    calc K ≤ #(S ∪ {2 * n - 1, 2 * n}) := card_le_card hsub
      _ ≤ #S + #({2 * n - 1, 2 * n} : Finset ℕ) := card_union_le _ _
      _ ≤ #S + 2 := by gcongr; exact card_le_two
  have hKSR : (K : ℝ) ≤ #S + 2 := by exact_mod_cast hKS
  -- logs
  set L := Real.log (4 * x)
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hlog2n : Real.log (2 * n) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hxK : x ≤ 4 * L * K := by
    have : 4 * Real.log (2 * n) * K ≤ 4 * L * K := by gcongr
    linarith
  -- K ≥ x/(4L) ≥ 4, so #S ≥ K - 2 ≥ x / (8 L)
  have hS : x / (8 * L) ≤ #S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hD1 : (N : ℝ) / (4 * x) ≤ (N : ℝ) / (2 * x) - 1 := by
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hprod : x / (8 * L) * ((N : ℝ) / (4 * x)) ≤ #S * ((N : ℝ) / (2 * x) - 1) := by
    apply mul_le_mul hS hD1 (by positivity) (by positivity)
  have heq : x / (8 * L) * ((N : ℝ) / (4 * x)) = N / (32 * L) := by
    field_simp; ring
  have hfin : (N : ℝ) ^ (1 - δ) ≤ N / (32 * L) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hNpos.le (by positivity) hD
  linarith

theorem log4_lt : Real.log 4 ≤ 3 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  linarith

theorem conds (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in Filter.atTop,
    1280000 ≤ (N : ℝ) ^ (0.51 : ℝ) ∧ 4 * (N : ℝ) ^ (0.51 : ℝ) ≤ N ∧
    16 * Real.log (4 * (N : ℝ) ^ (0.51 : ℝ)) ≤ (N : ℝ) ^ (0.51 : ℝ) ∧
    32 * Real.log (4 * (N : ℝ) ^ (0.51 : ℝ)) ≤ (N : ℝ) ^ δ := by
  apply tendsto_natCast_atTop_atTop.eventually (p := fun y : ℝ => 1280000 ≤ y ^ (0.51 : ℝ) ∧
    4 * y ^ (0.51 : ℝ) ≤ y ∧ 16 * Real.log (4 * y ^ (0.51 : ℝ)) ≤ y ^ (0.51 : ℝ) ∧
    32 * Real.log (4 * y ^ (0.51 : ℝ)) ≤ y ^ δ)
  have hQ : ∀ᶠ z : ℝ in Filter.atTop, 1280000 ≤ z ∧ 16 * Real.log (4 * z) ≤ z := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num),
      Filter.eventually_ge_atTop (1280000 : ℝ)] with z hz hz1
    refine ⟨hz1, ?_⟩
    have hz0 : 0 < z := by linarith
    rw [Real.log_mul (by norm_num) hz0.ne']
    have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlz, id, Real.norm_of_nonneg hz0.le] at hz
    linarith [log4_lt]
  have h051 : (0 : ℝ) < 0.51 := by norm_num
  have h049 : (0 : ℝ) < 0.49 := by norm_num
  filter_upwards [(tendsto_rpow_atTop h051).eventually hQ,
    (tendsto_rpow_atTop h049).eventually (Filter.eventually_ge_atTop (4 : ℝ)),
    isLittleO_log_rpow_atTop hδ |>.bound (show (0 : ℝ) < 1 / 64 by norm_num),
    (tendsto_rpow_atTop hδ).eventually (Filter.eventually_ge_atTop (192 : ℝ)),
    Filter.eventually_ge_atTop (1 : ℝ)] with y hy1 hy2 hy3 hy4 hy5
  have hy0 : 0 < y := by linarith
  refine ⟨hy1.1, ?_, hy1.2, ?_⟩
  · have : y = y ^ (0.51 : ℝ) * y ^ (0.49 : ℝ) := by
      rw [← Real.rpow_add hy0]; norm_num
    have hp : 0 ≤ y ^ (0.51 : ℝ) := by positivity
    nlinarith
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hy0]
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy5
    rw [Real.norm_of_nonneg hly, Real.norm_of_nonneg (by positivity)] at hy3
    linarith [log4_lt]

end G43H1

theorem OMA.solution : OMA.R_Green43_green_43_R2.H1 := by
  intro δ hδ
  filter_upwards [G43H1.conds δ hδ] with N hN
  intro a
  exact G43H1.main_bound N _ δ a hN.1 hN.2.1 hN.2.2.1 hN.2.2.2
