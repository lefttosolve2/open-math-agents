import OMAStatements.S_arxiv_2602_22104

open Filter

namespace OMA.Arxiv260222104Proof

/-- Dimension `d ≥ 3`: `δ n = a / (n (n+1))` with `a = 1 / (2C)`. -/
theorem exists_of_three_le (C : ℝ) (d : ℕ) (hC : 0 < C) (hd : 3 ≤ d) :
    ∃ δ : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        C * (n : ℝ) ^ (1 - (d : ℤ)) * (∑ k ∈ Finset.Icc 1 n, δ k) ^ 2 ≤ δ n) ∧
      ∃ n : ℕ, 1 ≤ n ∧ δ n ≠ 0 := by
  set a : ℝ := 1 / (2 * C) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨fun n => a / ((n : ℝ) * (n + 1)), ?_, 1, le_rfl, by norm_num; exact ha0.ne'⟩
  have hS : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, a / ((k : ℝ) * (k + 1)) = a * n / (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
      ring
  intro n hn
  rw [hS n]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hz : (n : ℝ) ^ (1 - (d : ℤ)) ≤ (n : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hn1 (by omega)
  have hz2 : (n : ℝ) ^ (-2 : ℤ) = 1 / (n : ℝ) ^ 2 := by
    rw [zpow_neg, zpow_two, one_div, sq]
  have hpos : 0 ≤ (a * n / (n + 1)) ^ 2 := sq_nonneg _
  calc C * (n : ℝ) ^ (1 - (d : ℤ)) * (a * n / (n + 1)) ^ 2
      ≤ C * (1 / (n : ℝ) ^ 2) * (a * n / (n + 1)) ^ 2 := by
        rw [← hz2]; gcongr
    _ = (C * a) * a / ((n : ℝ) + 1) ^ 2 := by field_simp
    _ ≤ a / ((n : ℝ) * (n + 1)) := by
        have hCa : C * a = 1 / 2 := by rw [ha]; field_simp
        rw [hCa, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = _ := rfl

/-- Dimension `d ≤ 2`: every solution vanishes (harmonic divergence). -/
theorem not_exists_of_le_two (C : ℝ) (d : ℕ) (hC : 0 < C) (hd1 : 1 ≤ d) (hd : d ≤ 2)
    (δ : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n →
        C * (n : ℝ) ^ (1 - (d : ℤ)) * (∑ k ∈ Finset.Icc 1 n, δ k) ^ 2 ≤ δ n)
    (m : ℕ) (hm : 1 ≤ m) (hδm : δ m ≠ 0) : False := by
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, δ k with hSdef
  have hpow : ∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) ≤ (n : ℝ) ^ (1 - (d : ℤ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    interval_cases d
    · norm_num
      exact inv_le_one_of_one_le₀ hn1
    · norm_num
  have hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact le_trans (by positivity) (h n hn)
  have hkey : ∀ n : ℕ, 1 ≤ n → C / n * S n ^ 2 ≤ δ n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc C / n * S n ^ 2 = C * (1 / (n : ℝ)) * S n ^ 2 := by ring
      _ ≤ C * (n : ℝ) ^ (1 - (d : ℤ)) * S n ^ 2 := by gcongr; exact hpow n hn
      _ ≤ δ n := h n hn
  have hSucc : ∀ n : ℕ, S (n + 1) = S n + δ (n + 1) := by
    intro n
    simp only [hSdef]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hδpos : 0 < δ m := lt_of_le_of_ne (hnn m hm) (Ne.symm hδm)
  have hSm : 0 < S m := by
    have : δ m ≤ S m := by
      simp only [hSdef]
      exact Finset.single_le_sum (f := δ) (fun k hk => hnn k (Finset.mem_Icc.1 hk).1)
        (Finset.mem_Icc.2 ⟨hm, le_rfl⟩)
    linarith
  -- telescoping: `1/S(m+k) + C ∑_{j<k} 1/(m+j+1) ≤ 1/S m` and `S (m+k) > 0`
  have tele : ∀ k : ℕ, 0 < S (m + k) ∧
      1 / S (m + k) + C * ∑ j ∈ Finset.range k, 1 / (((m + j : ℕ) : ℝ) + 1) ≤ 1 / S m := by
    intro k
    induction k with
    | zero => simp [hSm]
    | succ k ih =>
      obtain ⟨hpos, hle⟩ := ih
      have hn : 1 ≤ m + k + 1 := by omega
      have hd' := hkey (m + k + 1) hn
      have hdn := hnn (m + k + 1) hn
      have e : S (m + (k + 1)) = S (m + k) + δ (m + k + 1) := by
        rw [← add_assoc]; exact hSucc (m + k)
      set a := S (m + k)
      set b := S (m + (k + 1))
      set x := δ (m + k + 1)
      have hb : 0 < b := by linarith
      have hab : a ≤ b := by linarith
      have hcast : (((m + k + 1 : ℕ)) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hd'
      set N : ℝ := ((m + k : ℕ) : ℝ) + 1
      have hN : 0 < N := by positivity
      refine ⟨hb, ?_⟩
      rw [Finset.sum_range_succ, mul_add]
      -- `1/a - 1/b = x/(a b) ≥ x/b² ≥ C/N`
      have step : C * (1 / N) ≤ 1 / a - 1 / b := by
        have h1 : C * (1 / N) ≤ x / b ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          calc C * (1 / N) * b ^ 2 = C / N * b ^ 2 := by ring
            _ ≤ x := hd'
        have h2 : x / b ^ 2 ≤ x / (a * b) := by
          apply div_le_div_of_nonneg_left hdn (by positivity)
          nlinarith
        have h3 : x / (a * b) = 1 / a - 1 / b := by
          field_simp
          linarith
        linarith
      linarith
  -- harmonic divergence
  have hbound : ∀ k : ℕ, ∑ i ∈ Finset.range (m + k), (1 / ((i : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1)) + 1 / (C * S m) := by
    intro k
    obtain ⟨hpos, hle⟩ := tele k
    rw [Finset.sum_range_add]
    have hp : 0 < 1 / S (m + k) := by positivity
    have : C * ∑ j ∈ Finset.range k, 1 / (((m + j : ℕ) : ℝ) + 1) ≤ 1 / S m := by linarith
    have h2 : ∑ j ∈ Finset.range k, 1 / (((m + j : ℕ) : ℝ) + 1) ≤ 1 / (C * S m) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hSm] at this
      linarith
    push_cast at h2 ⊢
    linarith
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop)
    (∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1)) + 1 / (C * S m) + 1) |>.exists_forall_of_atTop
  have := hN (m + N) (by omega)
  have := hbound N
  linarith

end OMA.Arxiv260222104Proof

open OMA.Arxiv260222104Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_22104.main := by
  intro C d hC hd
  constructor
  · rintro ⟨δ, h, m, hm, hδm⟩
    by_contra hlt
    exact not_exists_of_le_two C d hC hd (by omega) δ h m hm hδm
  · intro h3
    exact exists_of_three_le C d hC h3
