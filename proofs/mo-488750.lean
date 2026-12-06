import OMAStatements.S_mo_488750

open scoped BigOperators
open Finset

private lemma two_pow_primeFactors_le_divisors (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s => ∏ q ∈ s, q) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hn⟩
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (Nat.prime_of_mem_primeFactors (hs hq)).prime
    · intro q hq
      exact Nat.dvd_of_mem_primeFactors (hs hq)
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    dsimp only at heq
    ext q
    constructor
    · intro hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hs₁ hq)
      have hdvd : q ∣ ∏ r ∈ s₂, r := heq ▸ Finset.dvd_prod_of_mem _ hq
      obtain ⟨r, hr, hqr⟩ := (hqp.prime.dvd_finsetProd_iff id).mp hdvd
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hs₂ hr)
      have : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
      exact this ▸ hr
    · intro hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hs₂ hq)
      have hdvd : q ∣ ∏ r ∈ s₁, r := heq.symm ▸ Finset.dvd_prod_of_mem _ hq
      obtain ⟨r, hr, hqr⟩ := (hqp.prime.dvd_finsetProd_iff id).mp hdvd
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hs₁ hr)
      have : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
      exact this ▸ hr

private lemma harmonic_sum_le_one_add_log : ∀ N : ℕ, 1 ≤ N →
    ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma sum_divisors_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) ≤
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
  have hnat : ∑ m ∈ Finset.Icc 1 N, m.divisors.card =
      ∑ k ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun m => k ∣ m)).card := by
    have h1 : ∀ m ∈ Finset.Icc 1 N,
        m.divisors.card = ((Finset.Icc 1 N).filter (fun k => k ∣ m)).card := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      congr 1
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, hne⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), le_trans (Nat.le_of_dvd (by omega) hdvd) hm.2⟩, hdvd⟩
      · rintro ⟨⟨_, _⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hcard : ∀ k ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun m => k ∣ m)).card : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hle : ((Finset.Icc 1 N).filter (fun m => k ∣ m)).card ≤ N / k := by
      have hsub : ((Finset.Icc 1 N).filter (fun m => k ∣ m)).card ≤ (Finset.Icc 1 (N / k)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m / k) ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          have hkpos : 0 < k := by omega
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hkpos, Nat.div_le_div_right hm.1.2⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
          calc m₁ = k * (m₁ / k) := (Nat.mul_div_cancel' hm₁.2).symm
            _ = k * (m₂ / k) := by dsimp only at heq; rw [heq]
            _ = m₂ := Nat.mul_div_cancel' hm₂.2
      simpa [Nat.card_Icc] using hsub
    calc (((Finset.Icc 1 N).filter (fun m => k ∣ m)).card : ℝ)
        ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ (N : ℝ) / (k : ℝ) := Nat.cast_div_le
  have hcast : (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => k ∣ m)).card : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  calc (((Finset.Icc 1 N).filter (fun m => k ∣ m)).card : ℝ)
      ≤ (N : ℝ) / (k : ℝ) := hcard k hk
    _ = (N : ℝ) * (1 / (k : ℝ)) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  set N := ⌊x⌋₊ + 2
  have hN1 : 1 ≤ N := by omega
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsqrtN_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hterm :
      (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
        (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p) ≤
      Real.sqrt (N : ℝ) * Real.log x *
        ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p + 2).divisors.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hp.1) (Nat.floor_le (by linarith))
    have hpN : ((p + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : p + 2 ≤ N := by omega
      exact_mod_cast this
    have hsqrt : Real.sqrt ((p : ℝ) + 2) ≤ Real.sqrt (N : ℝ) := by
      have : (p : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ N)
      exact Real.sqrt_le_sqrt this
    have hlog : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hpx
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hdiv : (2 : ℝ) ^ (p + 2).primeFactors.card ≤ ((p + 2).divisors.card : ℝ) := by
      exact_mod_cast two_pow_primeFactors_le_divisors (p + 2) (by omega)
    calc (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt ((p : ℝ) + 2) * Real.log (p : ℝ)
        ≤ ((p + 2).divisors.card : ℝ) * Real.sqrt (N : ℝ) * Real.log x := by
          gcongr
      _ = Real.sqrt (N : ℝ) * Real.log x * ((p + 2).divisors.card : ℝ) := by ring
  have hsum_le :
      (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p + 2).divisors.card : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) := by
    have hmap :
        (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p + 2).divisors.card : ℝ)) =
        ∑ m ∈ ((range (⌊x⌋₊ + 1)).filter Nat.Prime).image (· + 2), (m.divisors.card : ℝ) := by
      rw [Finset.sum_image]
      intro a _ b _ h; dsimp only at h; omega
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨p, ⟨hp1, _⟩, rfl⟩ := hm
    simp only [Finset.mem_Icc]; omega
  have hdiv_bound :
      (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    calc (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ))
        ≤ (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := sum_divisors_le N
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log N hN1) (by positivity)
  calc (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
        (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p)
      ≤ Real.sqrt (N : ℝ) * Real.log x *
          ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p + 2).divisors.card : ℝ) := hterm
    _ ≤ Real.sqrt (N : ℝ) * Real.log x * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (le_trans hsum_le hdiv_bound) (by positivity)
    _ = Real.sqrt (N : ℝ) * Real.log x * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
