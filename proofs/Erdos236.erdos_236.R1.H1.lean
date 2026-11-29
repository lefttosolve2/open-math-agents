import OMAReductions.R_Erdos236_erdos_236_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` `Finset`/`Nat.log 2` equivalence and little-o bridge (`Erdos236.erdos_236.R1.H1`). -/

open Filter Asymptotics
open scoped Classical

private lemma list_range_filter_length (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((List.range m).filter (fun k => decide (P k))).length =
    ((Finset.range m).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
        Finset.filter_insert]
    by_cases h : P m
    · simp [h, ih]
    · simp [h, ih]

private lemma f_eq_finset_card {n : ℕ} (hn : 1 ≤ n) :
    Erdos236.f n =
      ((Finset.range (Nat.log 2 n + 1)).filter
        (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card := by
  unfold Erdos236.f
  rw [Nat.log2_eq_log_two, list_range_filter_length]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  have hkle : k ≤ Nat.log 2 n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow_le : 2 ^ k ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hkle).trans (Nat.pow_log_le_self 2 (by omega))
  constructor
  · intro hp
    exact ⟨n - 2 ^ k, hp, by omega⟩
  · rintro ⟨p, hp, hsum⟩
    have : n - 2 ^ k = p := by omega
    rwa [this]

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := max 1 ⌈1 / (c * Real.log 2)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_inv : 1 / (K : ℝ) ≤ c * Real.log 2 := by
    have h1 : 1 / (c * Real.log 2) ≤ (⌈1 / (c * Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / (c * Real.log 2)⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / (c * Real.log 2) ≤ (K : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hK_pos]
    rw [div_le_iff₀ (mul_pos hc hlog2_pos)] at h3
    linarith
  obtain ⟨N, hN⟩ := h2 K hK1
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_le_r : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpow_pos : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
  have hlog_bound : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    calc (Nat.log 2 n : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ Nat.log 2 n) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hpow_pos hpow_le_r
  have hKf : K * Erdos236.f n ≤ Nat.log 2 n := by
    rw [f_eq_finset_card (by omega)]
    exact hN n hnN
  have hKf_r : (K : ℝ) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hKf
  have hf_le : (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) * (1 / (K : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hK_pos]
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogn_nn]
  calc (Erdos236.f n : ℝ)
      ≤ (Nat.log 2 n : ℝ) * (1 / (K : ℝ)) := hf_le
    _ ≤ (Nat.log 2 n : ℝ) * (c * Real.log 2) :=
        mul_le_mul_of_nonneg_left hK_inv (Nat.cast_nonneg _)
    _ = c * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
    _ ≤ c * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_bound hc.le
