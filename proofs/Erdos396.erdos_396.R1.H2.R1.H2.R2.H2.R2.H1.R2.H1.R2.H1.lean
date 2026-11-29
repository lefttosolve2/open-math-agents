import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

/-!
# Step H1 of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R2

Chebyshev's bounds (`Chebyshev.pi_ge` and `Chebyshev.eventually_primeCounting_le`) give
`n ≤ (π(16n) - π(n)) (log₂ n + 1)` for all large `n`, so the stretch `(n, 16 n]` contributes at least
`1 / (16 (log₂ n + 1))` to `∑ 1/p`. The interval `(b^4, b^5]` contains `m = ⌊log₂ b / 4⌋` disjoint
stretches `(16^i b^4, 16^(i+1) b^4]`, each with `log₂ ≤ 5 log₂ b + 4`, so `∑_A 1/p ≥ 1/768`; likewise
`∑_J 1/q ≥ 1/896` on `(b^5, b^6]`. Take `D = (768 · 896)^18`.
-/

open Finset

/-- Chebyshev on a stretch: `n ≤ (π(16 n) - π(n)) (log₂ n + 1)` for all large `n`. -/
theorem mt_diff : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    n ≤ (Nat.primeCounting (16 * n) - Nat.primeCounting n) * (Nat.log 2 n + 1) := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1 / 10) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨⌈X₀⌉₊ + 2 ^ 10, fun n hn => ?_⟩
  have hn10 : 2 ^ 10 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnX : X₀ ≤ (n : ℝ) := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈X₀⌉₊ ≤ n by omega)
    linarith
  have hup := hX₀ n hnX
  rw [Nat.floor_natCast] at hup
  have hlow := Chebyshev.pi_ge (16 * n)
  set a : ℝ := Real.log 2 with ha
  have ha1 : 0.6931471803 < a := Real.log_two_gt_d9
  have ha2 : a < 0.6931471808 := Real.log_two_lt_d9
  set L : ℝ := Real.log n with hLdef
  have hnR : (2 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn10
  have hnpR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hL10 : 10 * a ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ 10) ≤ Real.log n := Real.log_le_log (by positivity) hnR
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLpos : 0 < L := by linarith
  have hlog4 : Real.log 4 = 2 * a := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl16 : Real.log ((16 * n : ℕ) : ℝ) = L + 4 * a := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    ring
  have hl16b : Real.log (((16 * n : ℕ) : ℝ) + 1) ≤ L + 5 * a := by
    have h1 : ((16 * n : ℕ) : ℝ) + 1 ≤ 32 * n := by push_cast; linarith
    have h2 : Real.log (((16 * n : ℕ) : ℝ) + 1) ≤ Real.log (32 * n) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log ((32 : ℝ) * n) = L + 5 * a := by
      rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  -- lower bound for π(16 n)
  set P16 : ℝ := ((Nat.primeCounting (16 * n) : ℕ) : ℝ) with hP16
  set Pn : ℝ := ((Nat.primeCounting n : ℕ) : ℝ) with hPn
  have hden : 0 < L + 4 * a := by linarith
  have hlow' : 16 * n * a - (L + 5 * a) ≤ P16 * (L + 4 * a) := by
    rw [hl16] at hlow
    have h1 := (div_le_iff₀ hden).mp hlow
    have h2 := hl16b
    push_cast at h1 h2
    linarith
  have hup' : Pn * L ≤ (2 * a + 1 / 10) * n := by
    rw [hlog4] at hup
    have h1 := (le_div_iff₀ hLpos).mp (by linarith [hup] : Pn ≤ (2 * a + 1 / 10) * n / L)
    linarith
  have hP16nn : 0 ≤ P16 := by positivity
  -- P16 L ≥ (16 n a - L - 5 a) / 1.4
  have h14 : L + 4 * a ≤ 14 / 10 * L := by linarith
  have hP16L : 10 * (16 * n * a - (L + 5 * a)) ≤ 14 * (P16 * L) := by
    have := mul_le_mul_of_nonneg_left h14 hP16nn
    nlinarith
  -- (P16 - Pn) L ≥ 6 n - 2 L
  have hdiff : 6 * n - 2 * L ≤ (P16 - Pn) * L := by nlinarith
  -- L ≤ (log₂ n + 1) a
  set ℓ := Nat.log 2 n with hℓ
  have hLℓ : L ≤ (ℓ + 1 : ℝ) * a := by
    have h1 : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast h1
    have h3 : Real.log n < Real.log ((2 : ℝ) ^ (ℓ + 1)) := Real.log_lt_log hnpR h2
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hLn : L ≤ n := by
    have := Real.log_le_sub_one_of_pos hnpR
    linarith
  have hmono : Nat.primeCounting n ≤ Nat.primeCounting (16 * n) :=
    Nat.monotone_primeCounting (by omega)
  have hDnn : (0 : ℝ) ≤ P16 - Pn := by
    have : (Pn : ℝ) ≤ P16 := by rw [hPn, hP16]; exact_mod_cast hmono
    linarith
  have hfinal : (n : ℝ) ≤ (P16 - Pn) * (ℓ + 1 : ℝ) := by
    have h1 : (P16 - Pn) * L ≤ (P16 - Pn) * ((ℓ + 1 : ℝ) * a) := mul_le_mul_of_nonneg_left hLℓ hDnn
    nlinarith
  have hcast : (((Nat.primeCounting (16 * n) - Nat.primeCounting n) * (ℓ + 1) : ℕ) : ℝ) =
      (P16 - Pn) * (ℓ + 1 : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hmono]
    push_cast
    ring
  have : (n : ℝ) ≤ (((Nat.primeCounting (16 * n) - Nat.primeCounting n) * (ℓ + 1) : ℕ) : ℝ) := by
    rw [hcast]; exact hfinal
  exact_mod_cast this


/-- The primes in `(n, 16 n]` number `π(16 n) - π(n)`. -/
theorem mt_card (n : ℕ) :
    ((Ioc n (16 * n)).filter Nat.Prime).card = Nat.primeCounting (16 * n) - Nat.primeCounting n := by
  have hc : ∀ m : ℕ, ((range (m + 1)).filter Nat.Prime).card = Nat.primeCounting m := by
    intro m
    rw [← Nat.primesBelow_eq_filter_range, Nat.primesBelow_card_eq_primeCounting']
    rfl
  have hsplit : (range (16 * n + 1)).filter Nat.Prime =
      (range (n + 1)).filter Nat.Prime ∪ (Ioc n (16 * n)).filter Nat.Prime := by
    ext x
    simp only [mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x < n + 1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hdis : Disjoint ((range (n + 1)).filter Nat.Prime) ((Ioc n (16 * n)).filter Nat.Prime) := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter, mem_range] at h1
    rw [mem_filter, mem_Ioc] at h2
    omega
  have := card_union_of_disjoint hdis
  rw [← hsplit, hc, hc] at this
  omega

/-- One stretch `(n, 16 n]` contributes at least `1 / (16 (log₂ n + 1))` to `∑ 1/p`. -/
theorem mt_piece (n K : ℕ) (hn : 0 < n) (hK : 0 < K)
    (hcount : n ≤ (Nat.primeCounting (16 * n) - Nat.primeCounting n) * K) :
    (1 : ℚ) / (16 * K) ≤ ∑ p ∈ (Ioc n (16 * n)).filter Nat.Prime, (1 : ℚ) / p := by
  set S := (Ioc n (16 * n)).filter Nat.Prime with hS
  have hcard : S.card = Nat.primeCounting (16 * n) - Nat.primeCounting n := mt_card n
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hterm : ∀ p ∈ S, (1 : ℚ) / (16 * n) ≤ (1 : ℚ) / p := by
    intro p hp
    rw [hS, mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    apply one_div_le_one_div_of_le hp0
    exact_mod_cast hp.1.2
  have h1 : (S.card : ℚ) * (1 / (16 * n)) ≤ ∑ p ∈ S, (1 : ℚ) / p := by
    have := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have h2 : (n : ℚ) ≤ (S.card : ℚ) * K := by
    rw [hcard]; exact_mod_cast hcount
  calc (1 : ℚ) / (16 * K) = (n : ℚ) * (1 / (16 * n)) / K := by field_simp
    _ ≤ ((S.card : ℚ) * K) * (1 / (16 * n)) / K := by
        apply div_le_div_of_nonneg_right _ hKQ.le
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (S.card : ℚ) * (1 / (16 * n)) := by field_simp
    _ ≤ ∑ p ∈ S, (1 : ℚ) / p := h1

/-- `m` consecutive stretches above `c` give `m / (16 K)`. -/
theorem mt_interval (N₀ : ℕ)
    (hN : ∀ n ≥ N₀, n ≤ (Nat.primeCounting (16 * n) - Nat.primeCounting n) * (Nat.log 2 n + 1))
    (c m K : ℕ) (hc : N₀ ≤ c) (hcpos : 0 < c) (hK : ∀ i < m, Nat.log 2 (16 ^ i * c) + 1 ≤ K)
    (hKpos : 0 < K) :
    (m : ℚ) / (16 * K) ≤ ∑ p ∈ (Ioc c (16 ^ m * c)).filter Nat.Prime, (1 : ℚ) / p := by
  have hpiece : ∀ i < m, (1 : ℚ) / (16 * K) ≤
      ∑ p ∈ (Ioc (16 ^ i * c) (16 * (16 ^ i * c))).filter Nat.Prime, (1 : ℚ) / p := by
    intro i hi
    have hn0 : 0 < 16 ^ i * c := by positivity
    have hge : N₀ ≤ 16 ^ i * c := le_trans hc (Nat.le_mul_of_pos_left c (by positivity))
    have h1 := hN (16 ^ i * c) hge
    exact mt_piece (16 ^ i * c) K hn0 hKpos
      (le_trans h1 (Nat.mul_le_mul_left _ (hK i hi)))
  have hsub : (range m).biUnion (fun i => (Ioc (16 ^ i * c) (16 * (16 ^ i * c))).filter Nat.Prime) ⊆
      (Ioc c (16 ^ m * c)).filter Nat.Prime := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨i, hi, hp⟩ := hp
    rw [mem_range] at hi
    rw [mem_filter, mem_Ioc] at hp ⊢
    have h1 : c ≤ 16 ^ i * c := Nat.le_mul_of_pos_left c (by positivity)
    have h2 : 16 * (16 ^ i * c) ≤ 16 ^ m * c := by
      rw [← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) hi)
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hdis : (range m : Set ℕ).PairwiseDisjoint
      (fun i => (Ioc (16 ^ i * c) (16 * (16 ^ i * c))).filter Nat.Prime) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    rw [mem_filter, mem_Ioc] at hpi hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have : 16 * (16 ^ i * c) ≤ 16 ^ j * c := by
        rw [← mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) h)
      omega
    · have : 16 * (16 ^ j * c) ≤ 16 ^ i * c := by
        rw [← mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) h)
      omega
  calc (m : ℚ) / (16 * K) = ∑ i ∈ range m, (1 : ℚ) / (16 * K) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ range m, ∑ p ∈ (Ioc (16 ^ i * c) (16 * (16 ^ i * c))).filter Nat.Prime, (1 : ℚ) / p :=
        sum_le_sum fun i hi => hpiece i (mem_range.mp hi)
    _ = ∑ p ∈ (range m).biUnion (fun i => (Ioc (16 ^ i * c) (16 * (16 ^ i * c))).filter Nat.Prime),
          (1 : ℚ) / p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (Ioc c (16 ^ m * c)).filter Nat.Prime, (1 : ℚ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)


theorem mt_main : ∃ D : ℕ, 0 < D ∧ ∃ B : ℕ, ∀ b ≥ B,
    (1:ℚ) ≤ (D:ℚ) * ((∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p) *
      (∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q)) ^ 18 := by
  obtain ⟨N₀, hN⟩ := mt_diff
  refine ⟨(768 * 896) ^ 18, by positivity, N₀ + 256, fun b hb => ?_⟩
  have hb256 : 256 ≤ b := by omega
  have hb0 : b ≠ 0 := by omega
  set ℓ := Nat.log 2 b with hℓ
  have hℓ8 : 8 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hbℓ : 2 ^ ℓ ≤ b := Nat.pow_log_le_self 2 hb0
  have hbℓ' : b < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  set m := ℓ / 4 with hm
  have h16m : 16 ^ m ≤ b := by
    have e : (16 : ℕ) ^ m = 2 ^ (4 * m) := by rw [pow_mul]; norm_num
    rw [e]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hbℓ
  have hNb : N₀ ≤ b := by omega
  -- the first interval
  have hA : (m : ℚ) / (16 * (5 * ℓ + 5)) ≤ ∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p := by
    have hc : N₀ ≤ b ^ 4 := le_trans hNb (Nat.le_self_pow (by norm_num) b)
    have hK : ∀ i < m, Nat.log 2 (16 ^ i * b ^ 4) + 1 ≤ 5 * ℓ + 5 := by
      intro i hi
      have h1 : 16 ^ i * b ^ 4 < 2 ^ (5 * (ℓ + 1)) := by
        have h2 : 16 ^ i * b ^ 4 ≤ b ^ 5 := by
          calc 16 ^ i * b ^ 4 ≤ 16 ^ m * b ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi.le)
            _ ≤ b * b ^ 4 := Nat.mul_le_mul_right _ h16m
            _ = b ^ 5 := by ring
        have h3 : b ^ 5 < (2 ^ (ℓ + 1)) ^ 5 := Nat.pow_lt_pow_left hbℓ' (by norm_num)
        rw [← pow_mul, mul_comm] at h3
        omega
      have := Nat.log_lt_of_lt_pow (by positivity) h1
      omega
    calc (m : ℚ) / (16 * (5 * ℓ + 5)) = (m : ℚ) / (16 * ((5 * ℓ + 5 : ℕ) : ℚ)) := by push_cast; ring
      _ ≤ ∑ p ∈ (Ioc (b ^ 4) (16 ^ m * b ^ 4)).filter Nat.Prime, (1:ℚ)/p :=
          mt_interval N₀ hN (b ^ 4) m (5 * ℓ + 5) hc (by positivity) hK (by omega)
      _ ≤ ∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
          intro p hp
          rw [mem_filter, mem_Ioc] at hp ⊢
          have : 16 ^ m * b ^ 4 ≤ b ^ 5 := by
            calc 16 ^ m * b ^ 4 ≤ b * b ^ 4 := Nat.mul_le_mul_right _ h16m
              _ = b ^ 5 := by ring
          exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  -- the second interval
  have hJ : (m : ℚ) / (16 * (6 * ℓ + 6)) ≤ ∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q := by
    have hc : N₀ ≤ b ^ 5 := le_trans hNb (Nat.le_self_pow (by norm_num) b)
    have hK : ∀ i < m, Nat.log 2 (16 ^ i * b ^ 5) + 1 ≤ 6 * ℓ + 6 := by
      intro i hi
      have h1 : 16 ^ i * b ^ 5 < 2 ^ (6 * (ℓ + 1)) := by
        have h2 : 16 ^ i * b ^ 5 ≤ b ^ 6 := by
          calc 16 ^ i * b ^ 5 ≤ 16 ^ m * b ^ 5 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi.le)
            _ ≤ b * b ^ 5 := Nat.mul_le_mul_right _ h16m
            _ = b ^ 6 := by ring
        have h3 : b ^ 6 < (2 ^ (ℓ + 1)) ^ 6 := Nat.pow_lt_pow_left hbℓ' (by norm_num)
        rw [← pow_mul, mul_comm] at h3
        omega
      have := Nat.log_lt_of_lt_pow (by positivity) h1
      omega
    calc (m : ℚ) / (16 * (6 * ℓ + 6)) = (m : ℚ) / (16 * ((6 * ℓ + 6 : ℕ) : ℚ)) := by push_cast; ring
      _ ≤ ∑ p ∈ (Ioc (b ^ 5) (16 ^ m * b ^ 5)).filter Nat.Prime, (1:ℚ)/p :=
          mt_interval N₀ hN (b ^ 5) m (6 * ℓ + 6) hc (by positivity) hK (by omega)
      _ ≤ ∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
          intro p hp
          rw [mem_filter, mem_Ioc] at hp ⊢
          have : 16 ^ m * b ^ 5 ≤ b ^ 6 := by
            calc 16 ^ m * b ^ 5 ≤ b * b ^ 5 := Nat.mul_le_mul_right _ h16m
              _ = b ^ 6 := by ring
          exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hm8 : (ℓ : ℚ) ≤ 8 * m := by
    have : ℓ ≤ 8 * m := by omega
    exact_mod_cast this
  have hℓQ : (8 : ℚ) ≤ ℓ := by exact_mod_cast hℓ8
  have hA' : (1 : ℚ) / 768 ≤ ∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p := by
    refine le_trans ?_ hA
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hJ' : (1 : ℚ) / 896 ≤ ∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q := by
    refine le_trans ?_ hJ
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hprod : (1 : ℚ) / (768 * 896) ≤ (∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p) *
      (∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q) := by
    calc (1 : ℚ) / (768 * 896) = (1 / 768) * (1 / 896) := by norm_num
      _ ≤ _ := mul_le_mul hA' hJ' (by norm_num) (le_trans (by norm_num) hA')
  have hpow : ((1 : ℚ) / (768 * 896)) ^ 18 ≤ ((∑ p ∈ (Ioc (b^4) (b^5)).filter Nat.Prime, (1:ℚ)/p) *
      (∑ q ∈ (Ioc (b^5) (b^6)).filter Nat.Prime, (1:ℚ)/q)) ^ 18 :=
    pow_le_pow_left₀ (by norm_num) hprod 18
  have hD : (((768 * 896) ^ 18 : ℕ) : ℚ) * ((1 : ℚ) / (768 * 896)) ^ 18 = 1 := by
    norm_num
  calc (1 : ℚ) = (((768 * 896) ^ 18 : ℕ) : ℚ) * ((1 : ℚ) / (768 * 896)) ^ 18 := hD.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  obtain ⟨D, hD, B, hB⟩ := mt_main
  exact ⟨D, hD, B, fun b hb => hB b hb⟩

