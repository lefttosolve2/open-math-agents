import OMAStatements.S_mo_219587
import Mathlib

namespace W219587
open Real

lemma pt (t : ℕ) (ht : 2 ≤ t) (x v : ℕ) (hx : 2 ≤ x) :
    ((v : ℝ) + 1) ≤ (if x < t then 2 * Real.log t / Real.log 2 else 1) *
      (((x : ℝ) ^ v) ^ (Real.log 2 / Real.log t)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) htR
  have hlt0 : 0 < Real.log t := lt_of_lt_of_le hl2 hlt
  set δ := Real.log 2 / Real.log t with hδ
  have hδ0 : 0 < δ := div_pos hl2 hlt0
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hlt0]; exact hlt
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have e1 : ((x : ℝ) ^ v) ^ δ = ((x : ℝ) ^ δ) ^ v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, mul_comm, Real.rpow_mul hx0, Real.rpow_natCast]
  rw [e1]
  set y := (x : ℝ) ^ δ with hy
  split_ifs with h
  · have h2 : (2 : ℝ) ^ δ ≤ y := Real.rpow_le_rpow (by norm_num) hxR hδ0.le
    have h3 : 1 + δ / 2 ≤ (2 : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * δ)
      nlinarith
    have h4 : 1 + (v : ℝ) * (δ / 2) ≤ (1 + δ / 2) ^ v :=
      one_add_mul_le_pow (by linarith) v
    have h5 : (1 + δ / 2) ^ v ≤ y ^ v := pow_le_pow_left₀ (by linarith) (by linarith) v
    have e2 : 2 * Real.log t / Real.log 2 = 2 / δ := by
      rw [hδ]; field_simp
    rw [e2, div_mul_eq_mul_div, le_div_iff₀ hδ0]
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    nlinarith
  · push_neg at h
    have hxt : (t : ℝ) ≤ x := by exact_mod_cast h
    have h2 : (t : ℝ) ^ δ ≤ y := Real.rpow_le_rpow (by linarith) hxt hδ0.le
    have h3 : (t : ℝ) ^ δ = 2 := by
      rw [Real.rpow_def_of_pos (by linarith), hδ, mul_div_cancel₀ _ hlt0.ne', Real.exp_log (by norm_num)]
    have h4 : 1 + (v : ℝ) * 1 ≤ (1 + 1 : ℝ) ^ v :=
      one_add_mul_le_pow (by norm_num) v
    have h5 : (2 : ℝ) ^ v ≤ y ^ v := pow_le_pow_left₀ (by norm_num) (by linarith) v
    norm_num at h4
    linarith

lemma div_bound (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.card : ℝ) ≤ (2 * Real.log t / Real.log 2) ^ t *
      (n : ℝ) ^ (Real.log 2 / Real.log t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) htR
  have hK : 1 ≤ 2 * Real.log t / Real.log 2 := by
    rw [le_div_iff₀ hl2]; linarith
  have e0 : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast; rfl
  have e1 : (n : ℝ) ^ (Real.log 2 / Real.log t) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (Real.log 2 / Real.log t) := by
    rw [Real.finset_prod_rpow _ _ (fun i _ => by positivity), ← e0]
  rw [Nat.card_divisors hn, e1]
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < t then 2 * Real.log t / Real.log 2 else 1) *
          (((p : ℝ) ^ (n.factorization p)) ^ (Real.log 2 / Real.log t))) := by
        apply Finset.prod_le_prod
        · intro i _; positivity
        · intro i hi
          exact pt t ht i _ (Nat.prime_of_mem_primeFactors hi).two_le
    _ = (∏ p ∈ n.primeFactors, (if p < t then 2 * Real.log t / Real.log 2 else 1)) *
          ∏ p ∈ n.primeFactors, (((p : ℝ) ^ (n.factorization p)) ^ (Real.log 2 / Real.log t)) :=
        Finset.prod_mul_distrib
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => by positivity))
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ hK
        calc (n.primeFactors.filter (fun p => p < t)).card ≤ (Finset.range t).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = t := Finset.card_range t

end W219587

namespace W219587
open Real

lemma upper_an (s : ℝ) (N : ℕ) (hs : Real.sqrt (Real.log N) = s) (hu : 200 ≤ Real.log s)
    (h24 : 24 * (Real.log s) ^ 2 ≤ s) (n : ℕ) (hn : n < N) :
    (n.divisors.card : ℝ) ≤ (N : ℝ) ^ (3 / Real.log (Real.log N)) := by
  set u := Real.log s with hu'
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have hs0 : 0 < s := by nlinarith
  have hL0 : 0 < Real.log N := by
    rw [← hs] at hs0; exact Real.sqrt_pos.mp hs0
  have hL : Real.log N = s ^ 2 := by rw [← hs, Real.sq_sqrt hL0.le]
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra h
    push_neg at h
    have := Real.log_nonpos (Nat.cast_nonneg N) h.le
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hll : Real.log (Real.log N) = 2 * u := by
    rw [hL, Real.log_pow]; push_cast; ring
  rw [hll]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
    positivity
  have hs2 : 4800 ≤ s := by nlinarith
  set t := ⌈s⌉₊ with ht'
  have hts : s ≤ t := Nat.le_ceil s
  have hts' : (t : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hlt1 : u ≤ Real.log t := Real.log_le_log hs0 hts
  have hlt2 : Real.log t ≤ 2 * u := by
    have : Real.log t ≤ Real.log (2 * s) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hs0.ne'] at this
    linarith
  have hlt0 : 0 < Real.log t := by linarith
  have hd := div_bound t ht2 n h0.ne'
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  have hδ0 : 0 ≤ Real.log 2 / Real.log t := by positivity
  have hδ1 : Real.log 2 / Real.log t ≤ 1 / u := by
    rw [div_le_div_iff₀ hlt0 (by linarith)]; nlinarith
  have h1 : (n : ℝ) ^ (Real.log 2 / Real.log t) ≤ (N : ℝ) ^ (1 / u) :=
    le_trans (Real.rpow_le_rpow (Nat.cast_nonneg n) hnN hδ0)
      (Real.rpow_le_rpow_of_exponent_le hN1 hδ1)
  have hK0 : 0 ≤ 2 * Real.log t / Real.log 2 := by positivity
  have hK : 2 * Real.log t / Real.log 2 ≤ 6 * u := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (2 * Real.log t / Real.log 2) ^ t ≤ (N : ℝ) ^ (1 / (2 * u)) := by
    rw [Real.rpow_def_of_pos hN0, hL]
    calc (2 * Real.log t / Real.log 2) ^ t ≤ (Real.exp (6 * u)) ^ t := by
          apply pow_le_pow_left₀ hK0
          exact le_trans hK (le_trans (by linarith) (Real.add_one_le_exp _))
      _ = Real.exp (t * (6 * u)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (s ^ 2 * (1 / (2 * u))) := by
          apply Real.exp_le_exp.mpr
          have : (t : ℝ) * (6 * u) ≤ 2 * s * (6 * u) := by nlinarith
          have h3 : 2 * s * (6 * u) ≤ s ^ 2 * (1 / (2 * u)) := by
            rw [mul_one_div, le_div_iff₀ (by linarith)]
            nlinarith
          linarith
  have e : (3 : ℝ) / (2 * u) = 1 / (2 * u) + 1 / u := by field_simp; ring
  rw [e, Real.rpow_add hN0]
  calc (n.divisors.card : ℝ) ≤ _ := hd
    _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by positivity)

end W219587

namespace W219587
open Real OMA.S_mo_219587

lemma beta_le (n : ℕ) (α : ℝ) : beta n α ≤ n.divisors.card := by
  apply csSup_le'
  rintro k ⟨a, _, _, rfl⟩
  exact Finset.card_filter_le _ _

lemma le_beta (n : ℕ) (α a : ℝ) (h1 : 1 < a) (h2 : a < (n : ℝ) - (n : ℝ) ^ (1 / α)) :
    sigmaA a n α ≤ beta n α := by
  apply le_csSup
  · exact ⟨n.divisors.card, by rintro k ⟨a, _, _, rfl⟩; exact Finset.card_filter_le _ _⟩
  · exact ⟨a, h1, h2, rfl⟩

lemma div_primorial (T : ℕ) : 2 ^ (Nat.primeCounting T) ≤ (primorial T).divisors.card := by
  rw [Nat.card_divisors (primorial_ne_zero T), primeFactors_primorial,
    ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have hp' := Nat.mem_primesLE.mp hp
  have : 0 < (primorial T).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp'.2 (primorial_ne_zero T)
      ((Nat.Prime.dvd_primorial_iff hp'.2).mpr hp'.1)
  omega

lemma sig_ge (T k : ℕ) (α : ℝ) (hα : 2 ≤ α) (hk : α ≤ k) :
    (primorial T).divisors.card ≤ sigmaA (3 / 2) ((primorial T) ^ k) α + 1 := by
  have hP0 : primorial T ≠ 0 := primorial_ne_zero T
  have hP1 : (1 : ℝ) ≤ (primorial T : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP0
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    linarith
  have hsub : (primorial T).divisors.erase 1 ⊆
      ((Nat.divisors ((primorial T) ^ k)).filter (fun d : ℕ => (3 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ 3 / 2 + (((primorial T) ^ k : ℕ) : ℝ) ^ (1 / α))) := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd1, hdP, _⟩ := hd
    have hd0 : d ≠ 0 := fun h => hP0 (by rw [h] at hdP; exact Nat.eq_zero_of_zero_dvd hdP)
    have hd2 : 2 ≤ d := by omega
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_trans hdP (dvd_pow_self _ hk0), pow_ne_zero _ hP0⟩, ?_, ?_⟩
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    · have hle : (d : ℝ) ≤ primorial T := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hdP
      have e : (((primorial T) ^ k : ℕ) : ℝ) ^ (1 / α) =
          (primorial T : ℝ) ^ ((k : ℝ) * (1 / α)) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      rw [e]
      have h1 : (1 : ℝ) ≤ (k : ℝ) * (1 / α) := by
        rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      have := Real.rpow_le_rpow_of_exponent_le hP1 h1
      rw [Real.rpow_one] at this
      linarith
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase (s := (primorial T).divisors) (a := 1)
  unfold sigmaA
  omega

lemma cond_ok (n : ℕ) (α : ℝ) (hα : 2 ≤ α) (hn : 4 ≤ n) :
    (3 / 2 : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 / α) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (1 / α) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have h3 : (2 : ℝ) ≤ Real.sqrt n := by
    have : |(2 : ℝ)| ≤ Real.sqrt n := Real.abs_le_sqrt (by linarith)
    exact le_trans (le_abs_self _) this
  nlinarith

set_option maxHeartbeats 2000000 in
lemma lower_an (s : ℝ) (N k : ℕ) (hk : 2 ≤ k) (hs : Real.sqrt (Real.log N) = s)
    (hu : 200 ≤ Real.log s) (h24 : 24 * (Real.log s) ^ 2 ≤ s) (hsk : 1000 * (k : ℝ) ≤ s) :
    ∃ T : ℕ, 2 ≤ T ∧ (primorial T) ^ k < N ∧
      (N : ℝ) ^ ((1 / (32 * (k : ℝ))) / Real.log (Real.log N)) + 1 ≤
        (2 : ℝ) ^ (Nat.primeCounting T) := by
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = Real.log s := ⟨_, rfl⟩
  rw [← hu'] at hu h24
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have hs0 : 0 < s := by nlinarith
  have hL0 : 0 < Real.log N := by
    rw [← hs] at hs0; exact Real.sqrt_pos.mp hs0
  have hL : Real.log N = s ^ 2 := by rw [← hs, Real.sq_sqrt hL0.le]
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra h
    push_neg at h
    have := Real.log_nonpos (Nat.cast_nonneg N) h.le
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hll : Real.log (Real.log N) = 2 * u := by
    rw [hL, Real.log_pow, hu']; push_cast; ring
  rw [hll]
  have hs2 : 4800 ≤ s := by nlinarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌊s ^ 2 / (2 * k)⌋₊ := ⟨_, rfl⟩
  have hT1 : (T : ℝ) ≤ s ^ 2 / (2 * k) := by rw [hT]; exact Nat.floor_le (by positivity)
  have hT2 : s ^ 2 / (2 * k) < T + 1 := by rw [hT]; exact Nat.lt_floor_add_one _
  clear hT
  have hbig : 500 * s ≤ s ^ 2 / (2 * k) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hT3 : 2000000 ≤ (T : ℝ) := by linarith
  have hT4 : s ^ 2 / (4 * k) ≤ (T : ℝ) := by
    have : s ^ 2 / (4 * k) = (s ^ 2 / (2 * k)) / 2 := by field_simp; ring
    rw [this]; linarith
  have hTk : (T : ℝ) * k ≤ s ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hT1 hk0.le
    have e : s ^ 2 / (2 * k) * k = s ^ 2 / 2 := by field_simp
    linarith
  have hTs : (T : ℝ) ≤ s ^ 2 := by
    have : s ^ 2 / (2 * k) ≤ s ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg s]
    linarith
  have hlogT : Real.log T ≤ 2 * u := by
    have := Real.log_le_log (by linarith) hTs
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  refine ⟨T, by exact_mod_cast (by linarith : (2 : ℝ) ≤ T), ?_, ?_⟩
  · have h1 : (primorial T) ^ k ≤ 4 ^ (T * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (primorial_le_four_pow T) k
    have h2 : ((4 ^ (T * k) : ℕ) : ℝ) < N := by
      push_cast
      have e4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
      rw [e4, ← Real.exp_nat_mul, ← Real.exp_log hN0, hL]
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith
    have h3 : (((primorial T) ^ k : ℕ) : ℝ) < N := lt_of_le_of_lt (by exact_mod_cast h1) h2
    exact_mod_cast h3
  · have hpi := Chebyshev.pi_ge T
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt ((T : ℝ) + 1) := ⟨_, rfl⟩
    have hr2 : r ^ 2 = (T : ℝ) + 1 := by rw [hr]; exact Real.sq_sqrt (by linarith)
    have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
    clear hr
    have hr10 : 10 ≤ r := by nlinarith
    have hlog1 : Real.log ((T : ℝ) + 1) ≤ 2 * (r - 1) := by
      rw [← hr2, Real.log_pow]; push_cast
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < r)
      linarith
    have hA : (T : ℝ) / 2 ≤ T * Real.log 2 - Real.log ((T : ℝ) + 1) := by nlinarith
    have hu0 : 0 < u := by linarith
    have hpi2 : (T : ℝ) / (4 * u) ≤ (Nat.primeCounting T : ℝ) := by
      refine le_trans ?_ hpi
      rw [div_le_div_iff₀ (by positivity) hlogT0]
      have := mul_le_mul hA hlogT hlogT0.le
        (by linarith : (0 : ℝ) ≤ T * Real.log 2 - Real.log ((T : ℝ) + 1))
      linarith
    have hpi3 : s ^ 2 / (16 * k * u) ≤ (Nat.primeCounting T : ℝ) := by
      refine le_trans ?_ hpi2
      have e : s ^ 2 / (16 * k * u) = (s ^ 2 / (4 * k)) / (4 * u) := by field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right hT4 (by positivity)
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.exp (s ^ 2 / (64 * k * u)) := ⟨_, rfl⟩
    have hY2 : 2 ≤ Y := by
      rw [hY]
      have h1 : (1 : ℝ) ≤ s ^ 2 / (64 * k * u) := by
        rw [le_div_iff₀ (by positivity)]
        have : u ≤ s := by nlinarith
        nlinarith
      have := Real.add_one_le_exp (s ^ 2 / (64 * k * u))
      linarith
    have e1 : (N : ℝ) ^ ((1 / (32 * (k : ℝ))) / (2 * u)) = Y := by
      rw [Real.rpow_def_of_pos hN0, hL, hY]
      congr 1
      field_simp
      ring
    have e2 : (2 : ℝ) ^ (Nat.primeCounting T) =
        Real.exp (Nat.primeCounting T * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : Y ^ 2 ≤ (2 : ℝ) ^ (Nat.primeCounting T) := by
      rw [e2, hY, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      have h4 : s ^ 2 / (16 * k * u) * Real.log 2 ≤ (Nat.primeCounting T : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hpi3 (by linarith)
      have e3 : 2 * (s ^ 2 / (64 * k * u)) = s ^ 2 / (16 * k * u) * (1 / 2) := by
        field_simp; ring
      have h5 : 0 ≤ s ^ 2 / (16 * k * u) := by positivity
      rw [e3]
      nlinarith
    rw [e1]
    nlinarith

end W219587

theorem OMA.solution : type_of% @OMA.S_mo_219587.main := by
  intro α hα
  have hk : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
  set k := ⌈α⌉₊ with hk'
  have hkR : (2 : ℝ) ≤ k := le_trans hα hk
  have hk2 : 2 ≤ k := by exact_mod_cast hkR
  refine ⟨1 / (32 * (k : ℝ)), 3, by positivity, by norm_num,
    ⌈Real.exp ((Real.exp 200 + 1000 * (k : ℝ)) ^ 2)⌉₊, ?_⟩
  intro N hN
  have hN' : Real.exp ((Real.exp 200 + 1000 * (k : ℝ)) ^ 2) ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN'
    exact_mod_cast this
  have hL : (Real.exp 200 + 1000 * (k : ℝ)) ^ 2 ≤ Real.log N := by
    rw [← Real.log_exp ((Real.exp 200 + 1000 * (k : ℝ)) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hN'
  have hsS : Real.exp 200 + 1000 * (k : ℝ) ≤ Real.sqrt (Real.log N) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hL)
  set s := Real.sqrt (Real.log N) with hs
  have he : Real.exp 200 ≤ s := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) he
  have hu : 200 ≤ Real.log s := by
    rw [← Real.log_exp 200]
    exact Real.log_le_log (Real.exp_pos _) he
  have h24 : 24 * (Real.log s) ^ 2 ≤ s := by
    have h1 := Real.pow_div_factorial_le_exp (x := Real.log s) (by linarith) 3
    rw [Real.exp_log hs0] at h1
    have e : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e] at h1
    have h2 : 0 ≤ (Real.log s) ^ 2 * (Real.log s - 200) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hsk : 1000 * (k : ℝ) ≤ s := by
    have := Real.exp_pos 200
    linarith
  constructor
  · obtain ⟨T, hT2, hlt, hcount⟩ := W219587.lower_an s N k hk2 hs.symm hu h24 hsk
    have hP2 : 2 ≤ primorial T := by
      calc 2 = primorial 2 := by decide
        _ ≤ primorial T := primorial_mono hT2
    have hn4 : 4 ≤ (primorial T) ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (primorial T) ^ 2 := Nat.pow_le_pow_left hP2 2
        _ ≤ (primorial T) ^ k := Nat.pow_le_pow_right (by omega) hk2
    have h1 := W219587.le_beta ((primorial T) ^ k) α (3 / 2) (by norm_num)
      (W219587.cond_ok _ α hα hn4)
    have h2 : OMA.S_mo_219587.beta ((primorial T) ^ k) α ≤ OMA.S_mo_219587.gamma N α :=
      Finset.le_sup (f := fun n => OMA.S_mo_219587.beta n α) (Finset.mem_range.2 hlt)
    have h3 := W219587.sig_ge T k α hα hk
    have h4 := W219587.div_primorial T
    have h5 : 2 ^ (Nat.primeCounting T) ≤ OMA.S_mo_219587.gamma N α + 1 := by omega
    have h6 : (2 : ℝ) ^ (Nat.primeCounting T) ≤ (OMA.S_mo_219587.gamma N α : ℝ) + 1 := by
      exact_mod_cast h5
    linarith
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup (Finset.range N)
      ⟨0, Finset.mem_range.2 hNpos⟩ (fun n => OMA.S_mo_219587.beta n α)
    have e' : OMA.S_mo_219587.gamma N α = OMA.S_mo_219587.beta n α := e
    rw [e']
    calc (OMA.S_mo_219587.beta n α : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast W219587.beta_le n α
      _ ≤ _ := W219587.upper_an s N hs.symm hu h24 n (Finset.mem_range.1 hn)
