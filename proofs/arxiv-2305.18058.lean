import OMAStatements.S_arxiv_2305_18058
import Mathlib

private lemma sum_range_choose_half_odd (m : ℕ) :
    2 * ∑ t ∈ Finset.range (m + 1), (2 * m + 1).choose t = 2 ^ (2 * m + 1) := by
  have htot : ∑ t ∈ Finset.range (2 * m + 2), (2 * m + 1).choose t = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hsplit : ∑ t ∈ Finset.range (2 * m + 2), (2 * m + 1).choose t =
      (∑ t ∈ Finset.range (m + 1), (2 * m + 1).choose t) +
      (∑ t ∈ Finset.Ico (m + 1) (2 * m + 2), (2 * m + 1).choose t) := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
  have hsym : ∑ t ∈ Finset.Ico (m + 1) (2 * m + 2), (2 * m + 1).choose t =
      ∑ t ∈ Finset.range (m + 1), (2 * m + 1).choose t := by
    refine Finset.sum_nbij (fun t => 2 * m + 1 - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨2 * m + 1 - k, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      exact (Nat.choose_symm (by omega)).symm
  omega

private lemma sum_range_choose_half_even (n : ℕ) :
    2 * (∑ t ∈ Finset.range (n + 1), (2 * n + 2).choose t) + (2 * n + 2).choose (n + 1) =
      2 ^ (2 * n + 2) := by
  have htot : ∑ t ∈ Finset.range (2 * n + 3), (2 * n + 2).choose t = 2 ^ (2 * n + 2) :=
    Nat.sum_range_choose (2 * n + 2)
  have hsplit1 : ∑ t ∈ Finset.range (2 * n + 3), (2 * n + 2).choose t =
      (∑ t ∈ Finset.range (n + 2), (2 * n + 2).choose t) +
      (∑ t ∈ Finset.Ico (n + 2) (2 * n + 3), (2 * n + 2).choose t) := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
  have hsplit2 : ∑ t ∈ Finset.range (n + 2), (2 * n + 2).choose t =
      (∑ t ∈ Finset.range (n + 1), (2 * n + 2).choose t) + (2 * n + 2).choose (n + 1) :=
    Finset.sum_range_succ _ (n + 1)
  have hsym : ∑ t ∈ Finset.Ico (n + 2) (2 * n + 3), (2 * n + 2).choose t =
      ∑ t ∈ Finset.range (n + 1), (2 * n + 2).choose t := by
    refine Finset.sum_nbij (fun t => 2 * n + 2 - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨2 * n + 2 - k, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      exact (Nat.choose_symm (by omega)).symm
  omega

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ j => simp; ring

private lemma succ_mul_choose (m k : ℕ) :
    (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
  by_cases h : k ≤ m
  · have hpos : 0 < k.factorial * (m - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have h1 : (m + 1).choose (k + 1) * (k + 1).factorial * (m + 1 - (k + 1)).factorial =
        (m + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial h
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub] at h1
    calc (k + 1) * (m + 1).choose (k + 1) * (k.factorial * (m - k).factorial)
        = (m + 1).choose (k + 1) * ((k + 1) * k.factorial) * (m - k).factorial := by ring
      _ = (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial := by
            rw [Nat.factorial_succ]
      _ = (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [← h2]
      _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : m < k), mul_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have hgoal : (2 : ℤ) * (∑ t ∈ Finset.range (n + 1),
      (n + 1 + 1 - t).choose 2 * (2 * (n + 1) + 1).choose t : ℕ) =
      (2 : ℤ) * ((n + 1) * 4 ^ n : ℕ) := by
    have hpad : ∑ t ∈ Finset.range (n + 2),
        (n + 2 - t).choose 2 * (2 * n + 3).choose t =
        ∑ t ∈ Finset.range (n + 1),
        (n + 2 - t).choose 2 * (2 * n + 3).choose t := by
      rw [Finset.sum_range_succ]
      simp
    have heq0 : (∑ t ∈ Finset.range (n + 1),
        (n + 1 + 1 - t).choose 2 * (2 * (n + 1) + 1).choose t) =
        ∑ t ∈ Finset.range (n + 2), (n + 2 - t).choose 2 * (2 * n + 3).choose t := by
      rw [hpad]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show n + 1 + 1 = n + 2 by omega, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    rw [heq0, Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.range (n + 2),
        (2 : ℤ) * (((n + 2 - t).choose 2 * (2 * n + 3).choose t : ℕ) : ℤ) =
        ((n + 1 : ℤ) * (n + 2) * ((2 * n + 3).choose t : ℤ) -
          2 * (n + 1 : ℤ) * ((t * (2 * n + 3).choose t : ℕ) : ℤ) +
          ((t * (t - 1) * (2 * n + 3).choose t : ℕ) : ℤ)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have h2c : (2 : ℤ) * ((n + 2 - t).choose 2 : ℤ) =
          ((n + 2 : ℤ) - t) * ((n + 1 : ℤ) - t) := by
        have hnat := two_mul_choose_two (n + 2 - t)
        have hcast : (2 : ℤ) * ((n + 2 - t).choose 2 : ℤ) =
            ((n + 2 - t : ℕ) : ℤ) * ((n + 2 - t - 1 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [hcast]
        have h1 : ((n + 2 - t : ℕ) : ℤ) = (n + 2 : ℤ) - t := by omega
        have h2 : ((n + 2 - t - 1 : ℕ) : ℤ) = (n + 1 : ℤ) - t := by omega
        rw [h1, h2]
      have ht1 : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
        cases t with
        | zero => simp
        | succ k => push_cast; ring
      push_cast
      calc (2 : ℤ) * (((n + 2 - t).choose 2 : ℤ) * ((2 * n + 3).choose t : ℤ))
          = ((2 : ℤ) * ((n + 2 - t).choose 2 : ℤ)) * ((2 * n + 3).choose t : ℤ) := by ring
        _ = ((n + 2 : ℤ) - t) * ((n + 1 : ℤ) - t) * ((2 * n + 3).choose t : ℤ) := by rw [h2c]
        _ = (n + 1 : ℤ) * (n + 2) * ((2 * n + 3).choose t : ℤ) -
            2 * (n + 1 : ℤ) * ((t : ℤ) * ((2 * n + 3).choose t : ℤ)) +
            ((t : ℤ) * ((t : ℤ) - 1)) * ((2 * n + 3).choose t : ℤ) := by ring
        _ = _ := by rw [← ht1]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    set S0 : ℕ := ∑ t ∈ Finset.range (n + 2), (2 * n + 3).choose t
    set A : ℕ := ∑ k ∈ Finset.range (n + 1), (2 * n + 2).choose k
    set B : ℕ := ∑ k ∈ Finset.range n, (2 * n + 1).choose k
    set M : ℕ := (2 * n + 1).choose n
    have hS0 : 2 * S0 = 2 ^ (2 * n + 3) := by
      have := sum_range_choose_half_odd (n + 1)
      simpa [S0, Nat.mul_add] using this
    have hS1 : ∑ t ∈ Finset.range (n + 2), t * (2 * n + 3).choose t = (2 * n + 3) * A := by
      rw [Finset.sum_range_succ']
      simp only [zero_mul, add_zero, A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact succ_mul_choose (2 * n + 2) k
    have hS2 : ∑ t ∈ Finset.range (n + 2), t * (t - 1) * (2 * n + 3).choose t =
        (2 * n + 3) * (2 * n + 2) * B := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_mul, Nat.sub_self, mul_zero, add_zero, B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := succ_mul_choose (2 * n + 2) (k + 1)
      have h2 := succ_mul_choose (2 * n + 1) k
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub]
      calc (k + 1 + 1) * (k + 1) * (2 * n + 3).choose (k + 2)
          = (k + 1) * ((k + 2) * (2 * n + 3).choose (k + 2)) := by ring
        _ = (k + 1) * ((2 * n + 3) * (2 * n + 2).choose (k + 1)) := by rw [h1]
        _ = (2 * n + 3) * ((k + 1) * (2 * n + 2).choose (k + 1)) := by ring
        _ = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).choose k) := by rw [h2]
        _ = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).choose k := by ring
    have hmid : (2 * n + 2).choose (n + 1) = 2 * M := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 from rfl, Nat.choose_succ_succ]
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
        rw [show 2 * n + 1 - n = n + 1 by omega] at this
        exact this
      rw [hsym]
      ring
    have hA : 2 * A + 2 * M = 2 ^ (2 * n + 2) := by
      rw [← hmid]
      exact sum_range_choose_half_even n
    have hB : 2 * B + 2 * M = 2 ^ (2 * n + 1) := by
      have h := sum_range_choose_half_odd n
      rw [Finset.sum_range_succ] at h
      change 2 * (B + M) = 2 ^ (2 * n + 1) at h
      linarith
    have hpow : (2 : ℤ) ^ (2 * n) = (4 : ℤ) ^ n := by
      rw [pow_mul]
      norm_num
    have hS0z : (S0 : ℤ) = 4 * (4 : ℤ) ^ n := by
      have h1 : (2 : ℤ) * S0 = 2 ^ (2 * n + 3) := by exact_mod_cast hS0
      have h2 : (2 : ℤ) ^ (2 * n + 3) = 8 * (4 : ℤ) ^ n := by
        rw [pow_add, hpow]; norm_num; ring
      linarith
    have hAz : (A : ℤ) = 2 * (4 : ℤ) ^ n - M := by
      have h1 : (2 : ℤ) * A + 2 * M = 2 ^ (2 * n + 2) := by exact_mod_cast hA
      have h2 : (2 : ℤ) ^ (2 * n + 2) = 4 * (4 : ℤ) ^ n := by
        rw [pow_add, hpow]; norm_num; ring
      linarith
    have hBz : (B : ℤ) = (4 : ℤ) ^ n - M := by
      have h1 : (2 : ℤ) * B + 2 * M = 2 ^ (2 * n + 1) := by exact_mod_cast hB
      have h2 : (2 : ℤ) ^ (2 * n + 1) = 2 * (4 : ℤ) ^ n := by
        rw [pow_add, hpow]; norm_num; ring
      linarith
    have hS1z : (∑ t ∈ Finset.range (n + 2), ((t * (2 * n + 3).choose t : ℕ) : ℤ)) =
        (2 * n + 3 : ℤ) * A := by
      rw [← Nat.cast_sum, hS1]; push_cast; ring
    have hS2z : (∑ t ∈ Finset.range (n + 2), ((t * (t - 1) * (2 * n + 3).choose t : ℕ) : ℤ)) =
        (2 * n + 3 : ℤ) * (2 * n + 2) * B := by
      rw [← Nat.cast_sum, hS2]; push_cast; ring
    have hS0sum : (∑ t ∈ Finset.range (n + 2), ((2 * n + 3).choose t : ℤ)) = S0 := by
      rw [← Nat.cast_sum]
    rw [hS0sum, hS1z, hS2z, hS0z, hAz, hBz]
    push_cast
    ring
  have hnat : 2 * (∑ t ∈ Finset.range (n + 1),
      (n + 1 + 1 - t).choose 2 * (2 * (n + 1) + 1).choose t) = 2 * ((n + 1) * 4 ^ n) := by
    exact_mod_cast hgoal
  simpa using Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hnat
