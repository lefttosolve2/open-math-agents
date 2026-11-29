import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

-- Credit: @Oceanswave
/-! Infinitude of squarefree numbers, least-next-squarefree property, and `rpow`-lifting bridge
(`Erdos208.erdos_208.parts.i.R1.H1`). -/

open Filter Real Erdos208.erdos208

private lemma infinite_squarefree : {n : ℕ | Squarefree n}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => hp.squarefree

private lemma s_strictMono : StrictMono s :=
  Nat.nth_strictMono infinite_squarefree

private lemma s_pos (n : ℕ) : 1 ≤ s n := by
  have hsq : Squarefree (s n) := Nat.nth_mem_of_infinite infinite_squarefree n
  have hne : s n ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact not_squarefree_zero hsq
  omega

private lemma s_succ_le_of_squarefree {n y : ℕ} (hgt : s n < y) (hy : Squarefree y) :
    s (n + 1) ≤ y := by
  have hy_eq : s (Nat.count Squarefree y) = y := Nat.nth_count hy
  have hlt_idx : n < Nat.count Squarefree y := by
    rw [← s_strictMono.lt_iff_lt, hy_eq]
    exact hgt
  calc s (n + 1)
      ≤ s (Nat.count Squarefree y) := s_strictMono.monotone hlt_idx
    _ = y := hy_eq

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1.H1 := by
  intro h2 ε hε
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
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsn_ge : N ≤ s n := hn.trans (s_strictMono.id_le n)
  obtain ⟨y, hxy, hysq, hgap⟩ := hN (s n) hsn_ge
  have hsucc_le : s (n + 1) ≤ y := s_succ_le_of_squarefree hxy hysq
  have hsn_lt : s n < s (n + 1) := s_strictMono (Nat.lt_succ_self n)
  have hdiff_le : s (n + 1) - s n ≤ y - s n := Nat.sub_le_sub_right hsucc_le (s n)
  have hpow_nat : (s (n + 1) - s n) ^ k ≤ s n :=
    (Nat.pow_le_pow_left hdiff_le k).trans hgap
  have hdiff_nn : (0 : ℝ) ≤ (s (n + 1) : ℝ) - (s n : ℝ) := by
    have : (s n : ℝ) ≤ (s (n + 1) : ℝ) := by exact_mod_cast hsn_lt.le
    linarith
  have hpow_r : ((s (n + 1) : ℝ) - (s n : ℝ)) ^ k ≤ (s n : ℝ) := by
    have hsub : ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) : ℝ) - (s n : ℝ) :=
      Nat.cast_sub hsn_lt.le
    rw [← hsub]
    exact_mod_cast hpow_nat
  have hrpow1 : ((s (n + 1) : ℝ) - (s n : ℝ)) ≤ (s n : ℝ) ^ (1 / (k : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hdiff_nn k) hpow_r (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiff_nn, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
    exact h1
  have hrpow2 : (s n : ℝ) ^ (1 / (k : ℝ)) ≤ (s n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast s_pos n) hk_inv
  have hsn_rpow_nn : 0 ≤ (s n : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg hsn_rpow_nn, one_mul]
  exact hrpow1.trans hrpow2
