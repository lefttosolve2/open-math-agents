import OMAStatements.S_mo_476699
import Mathlib

/-!
Abel summation. With `B N = ∑ n ∈ Icc 1 N, a n / n ^ ρ` and `c n = (n + 1) ^ ρ - n ^ ρ ≥ 0` one has
`∑ n ∈ Icc 1 N, a n = N ^ ρ * B N - ∑ n < N, B n * c n`, and `∑ n < N, c n = N ^ ρ`.
Given `ε`, the hypothesis gives `‖B n‖ ≤ K + ε / 3 * n ^ (1 - ρ)` for every `n`, where `K` bounds
the finitely many initial terms, so the right side has norm at most
`ε / 3 * N + (K + ε / 3 * N ^ (1 - ρ)) * N ^ ρ`.
This is at most `ε * N` as soon as `K ≤ ε / 3 * N ^ (1 - ρ)`, which holds for large `N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ0 hρ1 hB
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → ℂ,
      ∀ N, B N = ∑ n ∈ Finset.Icc 1 N, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, ∀ n, c n = ((n + 1 : ℕ) : ℝ) ^ ρ - (n : ℝ) ^ ρ :=
    ⟨_, fun _ => rfl⟩
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    rw [hcdef]
    exact sub_nonneg.2
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.2 (Nat.le_add_right n 1)) hρ0.le)
  have hsumc : ∀ N : ℕ, ∑ n ∈ Finset.range N, c n = (N : ℝ) ^ ρ := fun N => by
    have h : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ ρ - (n : ℝ) ^ ρ)
        = (N : ℝ) ^ ρ - ((0 : ℕ) : ℝ) ^ ρ :=
      Finset.sum_range_sub (fun n : ℕ => (n : ℝ) ^ ρ) N
    rw [Nat.cast_zero, Real.zero_rpow hρ0.ne', sub_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun n _ => hcdef n)
  have hB0 : B 0 = 0 := by
    rw [hBdef, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
  have habel : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n
      = (((N : ℝ) ^ ρ : ℝ) : ℂ) * B N - ∑ n ∈ Finset.range N, B n * ((c n : ℝ) : ℂ) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Finset.sum_range_zero,
        hB0, mul_zero, sub_zero]
    | succ N ih =>
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
      have hP : ((((N + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hpos ρ).ne'
      have hBs : B (N + 1) = B N + a (N + 1) / ((((N + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) := by
        rw [hBdef (N + 1), hBdef N]
        exact Finset.sum_Icc_succ_top (Nat.le_add_left 1 N) _
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ, hBs, hcdef,
        Complex.ofReal_sub]
      linear_combination (-(a (N + 1))) * (mul_inv_cancel₀ hP)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Asymptotics.isLittleO_iff.1 hB hε3)
  have hB' : ∀ N, M ≤ N → ‖B N‖ ≤ ε / 3 * (N : ℝ) ^ (1 - ρ) := by
    intro N hN
    have h : ‖B N‖ ≤ ε / 3 * ‖(N : ℝ) ^ (1 - ρ)‖ := by
      rw [hBdef]
      exact hM N hN
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ n ∈ Finset.range M, ‖B n‖ := ⟨_, rfl⟩
  have hBall : ∀ n, ‖B n‖ ≤ K + ε / 3 * (n : ℝ) ^ (1 - ρ) := by
    intro n
    have hpos : 0 ≤ ε / 3 * (n : ℝ) ^ (1 - ρ) :=
      mul_nonneg hε3.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rcases Nat.lt_or_ge n M with h | h
    · have h1 : ‖B n‖ ≤ K := by
        rw [hK]
        exact Finset.single_le_sum (f := fun i => ‖B i‖) (fun i _ => norm_nonneg (B i))
          (Finset.mem_range.2 h)
      linarith
    · have h1 := hB' n h
      have h2 : 0 ≤ K := by
        rw [hK]
        exact Finset.sum_nonneg (fun i _ => norm_nonneg (B i))
      linarith
  have hlim : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - ρ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - ρ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (K / (ε / 3)), Filter.eventually_ge_atTop M,
    Filter.eventually_ge_atTop 1] with N hKN hNM hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hP0 : 0 ≤ (N : ℝ) ^ ρ := Real.rpow_nonneg hNpos.le _
  have hPQ : (N : ℝ) ^ ρ * (N : ℝ) ^ (1 - ρ) = N := by
    rw [← Real.rpow_add hNpos, show ρ + (1 - ρ) = 1 by ring, Real.rpow_one]
  have hK' : K ≤ ε / 3 * (N : ℝ) ^ (1 - ρ) := by
    have h := (div_le_iff₀ hε3).1 hKN
    linarith
  have hb1 : ‖(((N : ℝ) ^ ρ : ℝ) : ℂ) * B N‖
      ≤ (N : ℝ) ^ ρ * (ε / 3 * (N : ℝ) ^ (1 - ρ)) := by
    rw [norm_mul, Complex.norm_of_nonneg hP0]
    exact mul_le_mul_of_nonneg_left (hB' N hNM) hP0
  have hb2 : ‖∑ n ∈ Finset.range N, B n * ((c n : ℝ) : ℂ)‖
      ≤ (K + ε / 3 * (N : ℝ) ^ (1 - ρ)) * (N : ℝ) ^ ρ := by
    calc ‖∑ n ∈ Finset.range N, B n * ((c n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.range N, ‖B n * ((c n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (K + ε / 3 * (N : ℝ) ^ (1 - ρ)) * c n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [norm_mul, Complex.norm_of_nonneg (hc0 n)]
          refine mul_le_mul_of_nonneg_right ?_ (hc0 n)
          have hnN : (n : ℝ) ≤ N := Nat.cast_le.2 (Finset.mem_range.1 hn).le
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hnN (by linarith : (0 : ℝ) ≤ 1 - ρ)
          have h2 := mul_le_mul_of_nonneg_left h1 hε3.le
          have h3 := hBall n
          linarith
      _ = (K + ε / 3 * (N : ℝ) ^ (1 - ρ)) * (N : ℝ) ^ ρ := by
          rw [← Finset.mul_sum, hsumc]
  have hε' : ε * ((N : ℝ) ^ ρ * (N : ℝ) ^ (1 - ρ)) = ε * N := by rw [hPQ]
  have hKP := mul_le_mul_of_nonneg_right hK' hP0
  rw [habel N, Real.norm_of_nonneg hNpos.le]
  have h4 := norm_sub_le ((((N : ℝ) ^ ρ : ℝ) : ℂ) * B N)
    (∑ n ∈ Finset.range N, B n * ((c n : ℝ) : ℂ))
  linarith
