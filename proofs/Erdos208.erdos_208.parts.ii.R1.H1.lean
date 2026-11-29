import OMAReductions.R_Erdos208_erdos_208_parts_ii_R1

-- Credit: @Oceanswave
/-! `Nat.nth Squarefree` least-successor property and explicit `o(1)`-error synthesis bridge
(`Erdos208.erdos_208.parts.ii.R1.H1`). -/

open Filter Real Erdos208.erdos208

private lemma infinite_squarefree : {n : ℕ | Squarefree n}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => hp.squarefree

private lemma s_strictMono : StrictMono s :=
  Nat.nth_strictMono infinite_squarefree

private lemma s_succ_le_of_squarefree {n y : ℕ} (hgt : s n < y) (hy : Squarefree y) :
    s (n + 1) ≤ y := by
  have hy_eq : s (Nat.count Squarefree y) = y := Nat.nth_count hy
  have hlt_idx : n < Nat.count Squarefree y := by
    rw [← s_strictMono.lt_iff_lt, hy_eq]
    exact hgt
  calc s (n + 1)
      ≤ s (Nat.count Squarefree y) := s_strictMono.monotone hlt_idx
    _ = y := hy_eq

private lemma log_log_pos_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    0 < Real.log (Real.log (m : ℝ)) := by
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_gt1 : 1 < Real.log (m : ℝ) := by
    have he_lt : Real.exp 1 < (m : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he_lt
    rwa [Real.log_exp] at this
  exact Real.log_pos hlog_gt1

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R1.H1 := by
  intro h2
  let M : ℕ → ℝ := fun n => (π ^ 2 / 6) * log (s n : ℝ) / log (log (s n : ℝ))
  let c : ℕ → ℝ := fun n => max 0 (((s (n + 1) - s n : ℕ) : ℝ) / M n - 1)
  have hM_pos : ∀ n : ℕ, 4 ≤ n → 0 < M n := by
    intro n hn
    have hsn4 : 4 ≤ s n := hn.trans (s_strictMono.id_le n)
    have hlog_pos : 0 < log (s n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s n))
    have hll_pos : 0 < log (log (s n : ℝ)) := log_log_pos_of_four_le hsn4
    have hpi_pos : 0 < π ^ 2 / 6 := by positivity
    exact div_pos (mul_pos hpi_pos hlog_pos) hll_pos
  refine ⟨c, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set k : ℕ := max 1 ⌈1 / ε⌉₊
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_inv : 1 / (k : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 1 / ε ≤ (k : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hε] at h3
      rw [div_le_iff₀ hk_pos]
      linarith
    obtain ⟨N, hN⟩ := h2 k hk1
    filter_upwards [eventually_ge_atTop (max N 4)] with n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hsnN : N ≤ s n := hnN.trans (s_strictMono.id_le n)
    have hMn : 0 < M n := hM_pos n hn4
    obtain ⟨y, hxy, hysq, hgap⟩ := hN (s n) hsnN
    have hsucc_le : s (n + 1) ≤ y := s_succ_le_of_squarefree hxy hysq
    have hdiff_le : ((s (n + 1) - s n : ℕ) : ℝ) ≤ ((y - s n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hsucc_le (s n)
    have hgap' : ((s (n + 1) - s n : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * M n := by
      have hrhs : (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (s n : ℝ) / log (log (s n : ℝ)) =
          (1 + 1 / (k : ℝ)) * M n := by
        dsimp only [M]
        ring
      exact hdiff_le.trans (hgap.trans_eq hrhs)
    have hdiv_le : ((s (n + 1) - s n : ℕ) : ℝ) / M n - 1 ≤ 1 / (k : ℝ) := by
      have h1 : ((s (n + 1) - s n : ℕ) : ℝ) / M n ≤ 1 + 1 / (k : ℝ) :=
        (div_le_iff₀ hMn).mpr hgap'
      linarith
    have hc_nn : 0 ≤ c n := le_max_left _ _
    have hc_le : c n ≤ ε := max_le hε.le (hdiv_le.trans hk_inv)
    rw [Real.norm_of_nonneg hc_nn]
    simpa using hc_le
  · filter_upwards [eventually_ge_atTop 4] with n hn4
    have hMn : 0 < M n := hM_pos n hn4
    have hsn_lt : s n < s (n + 1) := s_strictMono (Nat.lt_succ_self n)
    have h1 : ((s (n + 1) - s n : ℕ) : ℝ) / M n - 1 ≤ c n := le_max_right _ _
    have h2 : ((s (n + 1) - s n : ℕ) : ℝ) / M n ≤ 1 + c n := by linarith
    have h3 : ((s (n + 1) - s n : ℕ) : ℝ) ≤ (1 + c n) * M n := (div_le_iff₀ hMn).mp h2
    have hsub : ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) : ℝ) - (s n : ℝ) :=
      Nat.cast_sub hsn_lt.le
    have hrhs : (1 + c n) * M n = (1 + c n) * (π ^ 2 / 6) * log (s n : ℝ) / log (log (s n : ℝ)) := by
      dsimp only [M]
      ring
    linarith
