import OMAReductions.R_oeis_a379061_R1

open Filter Topology

namespace A9Bridge

theorem pt {X Y : ℕ} {A B : ℤ} (hA : 0 < A) (k : ℕ)
    (h : ((k : ℤ) + 1) * |A * (X : ℤ) - B * (Y : ℤ)| < A * (Y : ℤ)) :
    (0 : ℝ) < Y ∧ |(X : ℝ) / Y - B / A| < 1 / ((k : ℝ) + 1) := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  have hy : (0:ℤ) < A * (Y : ℤ) := lt_of_le_of_lt (by positivity) h
  have hyz : (0:ℤ) < (Y : ℤ) := pos_of_mul_pos_right hy hA.le
  have hyr : (0:ℝ) < (Y : ℝ) := by exact_mod_cast hyz
  refine ⟨hyr, ?_⟩
  have h2 : ((k:ℝ) + 1) * |(A:ℝ) * (X : ℝ) - (B:ℝ) * (Y : ℝ)| < (A:ℝ) * (Y : ℝ) := by
    exact_mod_cast h
  have e : (X : ℝ) / Y - B / A = ((A:ℝ) * X - B * Y) / (A * Y) := by
    field_simp
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < A * Y), div_lt_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hk1]
  linarith

theorem ratioS {x y : ℕ → ℕ} {A B : ℤ} {c : ℝ} (hA : 0 < A) (hc : (B : ℝ) / A = c) (S : Set ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, n ∈ S →
      ((k : ℤ) + 1) * |A * (x n : ℤ) - B * (y n : ℤ)| < A * (y n : ℤ)) :
    Tendsto (fun n => (x n : ℝ) / (y n : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N, fun n hn hS => ?_⟩
  rw [Real.dist_eq, ← hc]
  exact (pt hA k (hN n hn hS)).2.trans hk

theorem ratio {x y : ℕ → ℕ} {A B : ℤ} {c : ℝ} (hA : 0 < A) (hc : (B : ℝ) / A = c)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |A * (x n : ℤ) - B * (y n : ℤ)| < A * (y n : ℤ)) :
    Tendsto (fun n => (x n : ℝ) / (y n : ℝ)) atTop (𝓝 c) := by
  have := ratioS (x := x) (y := y) hA hc Set.univ (fun k => by
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn _ => hN n hn⟩)
  simpa using this

end A9Bridge

namespace A9Bridge2

theorem natlog3_le (x : ℕ) (hx : x ≠ 0) : (Nat.log 3 x : ℝ) ≤ Real.log x := by
  have h1 : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 hx
  have h2 : ((3:ℝ)) ^ Nat.log 3 x ≤ (x:ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((3:ℝ) ^ Nat.log 3 x) ≤ Real.log x := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h5 : (0:ℝ) ≤ Nat.log 3 x := Nat.cast_nonneg _
  nlinarith

theorem gold : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
  have h1 := Real.goldenRatio_sq
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination h1)
  rw [hinv]
  linear_combination (-1 : ℝ) * h1

theorem up (x n m ε : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hε : 1 / (m + 1) < ε)
    (h : (m + 1) * x ≤ (m + 2) * n) : x / n ≤ 1 + ε := by
  have hm1 : 0 < m + 1 := by linarith
  have hε0 : 0 < ε := lt_trans (by positivity) hε
  have key : 1 < (m + 1) * ε := by rwa [div_lt_iff₀ hm1, mul_comm] at hε
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; linarith
  · rw [div_le_iff₀ h0]
    nlinarith

theorem lo (x n m ε : ℝ) (hn : 0 < n) (hm : 0 ≤ m) (hε : 1 / (m + 1) < ε)
    (h : m * n ≤ (m + 1) * x) : 1 - ε ≤ x / n := by
  have hm1 : 0 < m + 1 := by linarith
  have key : 1 < (m + 1) * ε := by rwa [div_lt_iff₀ hm1, mul_comm] at hε
  rw [le_div_iff₀ hn]
  nlinarith

theorem lo2 (x n m ε : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hε : 1 / (m + 1) < ε)
    (h : -((m + 2) * n) ≤ (m + 1) * x) : -1 - ε ≤ x / n := by
  have hm1 : 0 < m + 1 := by linarith
  have hε0 : 0 < ε := lt_trans (by positivity) hε
  have key : 1 < (m + 1) * ε := by rwa [div_lt_iff₀ hm1, mul_comm] at hε
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; linarith
  · rw [le_div_iff₀ h0]
    nlinarith

theorem up2 (x n m ε : ℝ) (hn : 0 < n) (hm : 0 ≤ m) (hε : 1 / (m + 1) < ε)
    (h : (m + 1) * x ≤ -(m * n)) : x / n ≤ -1 + ε := by
  have hm1 : 0 < m + 1 := by linarith
  have key : 1 < (m + 1) * ε := by rwa [div_lt_iff₀ hm1, mul_comm] at hε
  rw [div_le_iff₀ hn]
  nlinarith

end A9Bridge2

namespace A9Bridge3

theorem up3 (S n m ε : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hε : 1 / (m + 1) < ε)
    (h : (m + 1) * S ≤ (3 * (m + 1) + 1) * n) : S / n ≤ 3 + ε := by
  have hm1 : 0 < m + 1 := by linarith
  have hε0 : 0 < ε := lt_trans (by positivity) hε
  have key : 1 < (m + 1) * ε := by rwa [div_lt_iff₀ hm1, mul_comm] at hε
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; linarith
  · rw [div_le_iff₀ h0]
    nlinarith

theorem sq_bridge (c s C n : ℕ) (h : c ^ 2 ≤ C * s ^ 2 * n) :
    (c : ℝ) ≤ Real.sqrt C * (s : ℝ) * Real.sqrt n := by
  have h2 : (c : ℝ) ^ 2 ≤ (C : ℝ) * (s : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast h
  have h3 : (Real.sqrt C * (s : ℝ) * Real.sqrt n) ^ 2 = (C : ℝ) * (s : ℝ) ^ 2 * (n : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← h3] at h2
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 h2

end A9Bridge3

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h1 m] with n hn
    have hn2 : ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m:ℝ) + 2) * (n:ℝ) := by
      exact_mod_cast hn
    exact A9Bridge2.up _ _ _ _ (Nat.cast_nonneg n) (Nat.cast_nonneg m) hm hn2
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h2 m).and_eventually (Filter.eventually_gt_atTop 0)).mono fun n hnn => ?_
    obtain ⟨hn, hn0⟩ := hnn
    have hn2 : (m:ℝ) * (n:ℝ) ≤ ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    exact A9Bridge2.lo _ _ _ _ (by exact_mod_cast hn0) (Nat.cast_nonneg m) hm hn2
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h3 m] with n hn
    have hn2 : -(((m:ℝ) + 2) * (n:ℝ)) ≤ ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    exact A9Bridge2.lo2 _ _ _ _ (Nat.cast_nonneg n) (Nat.cast_nonneg m) hm hn2
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h4 m).and_eventually (Filter.eventually_gt_atTop 0)).mono fun n hnn => ?_
    obtain ⟨hn, hn0⟩ := hnn
    have hn2 : ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m:ℝ) * (n:ℝ)) := by
      exact_mod_cast hn
    exact A9Bridge2.up2 _ _ _ _ (by exact_mod_cast hn0) (Nat.cast_nonneg m) hm hn2
