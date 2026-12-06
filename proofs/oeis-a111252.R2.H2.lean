import OMAReductions.R_oeis_a111252_R2

-- Step oeis-a111252.R2.H2: for all C, B there is m ≥ B with C m^2 < #{k < m^3 : 2k+1 prime}.
-- (1) Odd primes p ≤ N give distinct k = p/2 < N with 2k+1 = p, so the count is ≥ π N - 1.
-- (2) With m = k^2, k = 12C + 30 + B and n = k^6: Mathlib's Chebyshev bounds
--     n log 2 - log(n+1) - 2 √n log n ≤ θ n ≤ π n log n, together with log k ≤ k,
--     give π n > C k^4 + 1.

open Finset Real

namespace OMA.A111252

lemma count_ge (N : ℕ) :
    Nat.primeCounting N ≤ ((range N).filter fun k => (2 * k + 1).Prime).card + 1 := by
  have hsplit : Nat.primeCounting N ≤ ((range (N + 1)).filter fun p => p.Prime ∧ p ≠ 2).card + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have : (range (N + 1)).filter Nat.Prime ⊆
        insert 2 ((range (N + 1)).filter fun p => p.Prime ∧ p ≠ 2) := by
      intro p hp
      simp only [mem_filter, mem_range, mem_insert] at hp ⊢
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp.1, hp.2, h2⟩
    exact (card_le_card this).trans (card_insert_le _ _)
  refine hsplit.trans (Nat.add_le_add_right ?_ 1)
  apply card_le_card_of_injOn (fun p => p / 2)
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hp
    obtain ⟨hpN, hp, hp2⟩ := hp
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    simp only [coe_filter, Set.mem_setOf_eq, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (p / 2) + 1 = p := by omega
    rw [this]; exact hp
  · intro p hp q hq hpq
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hp hq
    have hp' : p % 2 = 1 := by
      rcases hp.2.1.eq_two_or_odd with h | h
      · exact absurd h hp.2.2
      · exact h
    have hq' : q % 2 = 1 := by
      rcases hq.2.1.eq_two_or_odd with h | h
      · exact absurd h hq.2.2
      · exact h
    simp only at hpq
    omega

lemma analytic (C B : ℕ) : ∃ m ≥ B, C * m ^ 2 + 1 < Nat.primeCounting (m ^ 3) := by
  set k : ℕ := 12 * C + 30 + B with hkdef
  refine ⟨k ^ 2, ?_, ?_⟩
  · have hBk : B ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    nlinarith
  by_contra hcon
  push Not at hcon
  set n : ℕ := (k ^ 2) ^ 3 with hn
  have hK30 : (30 : ℝ) ≤ k := by exact_mod_cast (show 30 ≤ k by omega)
  have hKC : 12 * (C : ℝ) + 30 ≤ k := by exact_mod_cast (show 12 * C + 30 ≤ k by omega)
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hkpos : (0 : ℝ) < k := by linarith
  have hn' : (n : ℝ) = (k : ℝ) ^ 6 := by rw [hn]; push_cast; ring
  have hlogk : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hkpos).trans (by linarith)
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hlogn : Real.log n = 6 * Real.log k := by
    rw [hn', Real.log_pow]; norm_num
  have hsqrt : √(n : ℝ) = (k : ℝ) ^ 3 := by
    rw [hn', show (k : ℝ) ^ 6 = ((k : ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hk6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by rw [hn']; linarith)]
    exact Real.log_le_log (by rw [hn']; linarith) (by rw [hn']; linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hth := Chebyshev.theta_ge n
  have hpi := Chebyshev.theta_le_pi_mul_log n
  have hlognpos : 0 < Real.log n := by
    rw [hlogn]; have := Real.log_pos (show (1 : ℝ) < k by linarith); linarith
  have hcon' : (Nat.primeCounting n : ℝ) ≤ (C : ℝ) * (k : ℝ) ^ 4 + 1 := by
    have h := hcon
    have : ((Nat.primeCounting n : ℕ) : ℝ) ≤ ((C * (k ^ 2) ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h
    simpa [pow_mul, ← pow_mul] using this
  have hmul : (Nat.primeCounting n : ℝ) * Real.log n ≤ ((C : ℝ) * (k : ℝ) ^ 4 + 1) * Real.log n :=
    mul_le_mul_of_nonneg_right hcon' hlognpos.le
  have hprod : 2 * √(n : ℝ) * Real.log n = 12 * (k : ℝ) ^ 3 * Real.log k := by
    rw [hsqrt, hlogn]; ring
  have hnl2 : (n : ℝ) * Real.log 2 = (k : ℝ) ^ 6 * Real.log 2 := by rw [hn']
  have hrhs : ((C : ℝ) * (k : ℝ) ^ 4 + 1) * Real.log n =
      6 * Real.log k * ((C : ℝ) * (k : ℝ) ^ 4 + 1) := by
    rw [hlogn]; ring
  rw [hlogn] at hlogn1
  set L := Real.log k
  have h1 : 6 * L * ((C : ℝ) * (k : ℝ) ^ 4 + 1) ≤ 6 * k * ((C : ℝ) * (k : ℝ) ^ 4 + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 12 * (k : ℝ) ^ 3 * L ≤ 12 * (k : ℝ) ^ 4 := by nlinarith [pow_pos hkpos 3]
  have h3 : (k : ℝ) ^ 6 / 2 ≤ (k : ℝ) ^ 6 * Real.log 2 := by nlinarith
  have hk5 : (12 * (C : ℝ) + 30) * (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 6 := by
    have := mul_le_mul_of_nonneg_right hKC (pow_nonneg hkpos.le 5)
    nlinarith
  have h30 : 24 * (k : ℝ) + 24 * (k : ℝ) ^ 4 + 2 < 30 * (k : ℝ) ^ 5 := by
    have hk4 : (30 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK30 3
    nlinarith [pow_pos hkpos 4, pow_pos hkpos 3]
  linarith [hth, hpi, hmul, hlogn1, h1, h2, h3, hk5, h30, hprod, hnl2, hrhs]

end OMA.A111252

theorem OMA.solution : OMA.R_oeis_a111252_R2.H2 := by
  unfold OMA.R_oeis_a111252_R2.H2
  intro C B
  obtain ⟨m, hm, h⟩ := OMA.A111252.analytic C B
  exact ⟨m, hm, by have := OMA.A111252.count_ge (m ^ 3); omega⟩
