import OMAReductions.R_Erdos1057_erdos_1057_R1

-- Credit: @Oceanswave
/-! Trivial upper-bound (`C(x) ≤ x + 1`), dyadic monotonicity, and log-ratio bridge
(`Erdos1057.erdos_1057.R1.H1`). -/

open Nat Real Filter Set
open scoped Topology Classical

private lemma carmichaelCounting_le_add_one {x : ℝ} (hx : 0 ≤ x) :
    Erdos1057.carmichaelCounting x ≤ x + 1 := by
  unfold Erdos1057.carmichaelCounting
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆ ((Finset.Iic ⌊x⌋₊ : Finset ℕ) : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_Iic]
    exact Nat.le_floor hn.2
  have hcard : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} : Set ℕ).ncard ≤ ⌊x⌋₊ + 1 := by
    calc ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} : Set ℕ).ncard
        ≤ ((Finset.Iic ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Iic ⌊x⌋₊).card := Set.ncard_coe_finset _
      _ = ⌊x⌋₊ + 1 := by simp
  have hcard_r : (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} : Set ℕ).ncard : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  linarith

private lemma finset_card_le_carmichaelCounting {x : ℝ} {m : ℕ} (hxm : ((2 ^ m : ℕ) : ℝ) ≤ x) :
    (((Finset.Iic (2 ^ m)).filter IsCarmichael).card : ℝ) ≤ Erdos1057.carmichaelCounting x := by
  unfold Erdos1057.carmichaelCounting
  have hfin : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} : Set ℕ).Finite := by
    have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆ ((Finset.Iic ⌊x⌋₊ : Finset ℕ) : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_Iic]
      exact Nat.le_floor hn.2
    exact (Finset.finite_toSet _).subset hsub
  have hsub : (((Finset.Iic (2 ^ m)).filter IsCarmichael : Finset ℕ) : Set ℕ) ⊆
      {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hn
    refine ⟨hn.2, ?_⟩
    have h1 : (n : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hn.1
    exact h1.trans hxm
  have hle : ((Finset.Iic (2 ^ m)).filter IsCarmichael).card ≤
      ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} : Set ℕ).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  exact_mod_cast hle

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_R1.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := max 2 ⌈2 / ε⌉₊
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_inv : 1 / (K : ℝ) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
    have h3 : 2 / ε ≤ (K : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hK_pos]
    linarith
  obtain ⟨M0, hM0⟩ := h2 K (by omega)
  set M : ℕ := max M0 (max 2 ⌈2 / ε⌉₊)
  refine ⟨max ((2 ^ M : ℕ) : ℝ) (Real.exp (2 * Real.log 2 / ε)), fun x hx => ?_⟩
  have hxM : ((2 ^ M : ℕ) : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxExp : Real.exp (2 * Real.log 2 / ε) ≤ x := (le_max_right _ _).trans hx
  have hx_ge4 : (4 : ℝ) ≤ x := by
    have hM2 : 2 ≤ M := (le_max_left _ _).trans (le_max_right M0 _)
    have h4 : (4 : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
      have : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM2
      exact_mod_cast this
    exact h4.trans hxM
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  set m : ℕ := Nat.log 2 ⌊x⌋₊
  have hfl_ge : 2 ^ M ≤ ⌊x⌋₊ := Nat.le_floor hxM
  have hm_ge_M : M ≤ m := Nat.le_log_of_pow_le (by norm_num) hfl_ge
  have hm_ge_M0 : M0 ≤ m := (le_max_left _ _).trans hm_ge_M
  have hm_ge_2 : 2 ≤ m := ((le_max_left _ _).trans (le_max_right M0 _)).trans hm_ge_M
  have h2m_le_fl : 2 ^ m ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    omega)
  have h2m_le_x : ((2 ^ m : ℕ) : ℝ) ≤ x := (by exact_mod_cast h2m_le_fl : ((2 ^ m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hx_lt_2m1 : x < ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hlt : ⌊x⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
    have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one x]
  have hpow_nat : 2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K :=
    hM0 m hm_ge_M0
  have hC_ge_card : (((Finset.Iic (2 ^ m)).filter IsCarmichael).card : ℝ) ≤ Erdos1057.carmichaelCounting x :=
    finset_card_le_carmichaelCounting h2m_le_x
  have hC_pow : ((2 ^ (m * (K - 1)) : ℕ) : ℝ) ≤ (Erdos1057.carmichaelCounting x) ^ K := by
    have h1 : ((2 ^ (m * (K - 1)) : ℕ) : ℝ) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card : ℝ) ^ K := by
      exact_mod_cast hpow_nat
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hC_ge_card K)
  have hC_pos : 0 < Erdos1057.carmichaelCounting x := by
    by_contra hle
    push Not at hle
    have hC0 : Erdos1057.carmichaelCounting x = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [hC0, zero_pow (by omega : K ≠ 0)] at hC_pow
    have : (0 : ℝ) < ((2 ^ (m * (K - 1)) : ℕ) : ℝ) := by positivity
    linarith
  -- Upper bound
  have hupper : Real.log (Erdos1057.carmichaelCounting x) / Real.log x ≤ 1 + ε / 2 := by
    have hC_le : Erdos1057.carmichaelCounting x ≤ 2 * x := by
      linarith [carmichaelCounting_le_add_one hx_pos.le]
    have hlogC_le : Real.log (Erdos1057.carmichaelCounting x) ≤ Real.log 2 + Real.log x := by
      calc Real.log (Erdos1057.carmichaelCounting x)
          ≤ Real.log (2 * x) := Real.log_le_log hC_pos hC_le
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
    have hlog2_div : Real.log 2 / Real.log x ≤ ε / 2 := by
      have hlogx_ge : 2 * Real.log 2 / ε ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) hxExp
        rwa [Real.log_exp] at this
      rw [div_le_iff₀ hlogx_pos]
      rw [div_le_iff₀ hε] at hlogx_ge
      linarith
    calc Real.log (Erdos1057.carmichaelCounting x) / Real.log x
        ≤ (Real.log 2 + Real.log x) / Real.log x := by gcongr
      _ = Real.log 2 / Real.log x + 1 := by field_simp
      _ ≤ 1 + ε / 2 := by linarith
  -- Lower bound
  have hlower : 1 - ε < Real.log (Erdos1057.carmichaelCounting x) / Real.log x := by
    have hlogC_ge : ((m * (K - 1) : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log (Erdos1057.carmichaelCounting x) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ (m * (K - 1)) : ℕ) : ℝ)) hC_pow
      rw [Real.log_pow] at h1
      have h2' : Real.log ((2 ^ (m * (K - 1)) : ℕ) : ℝ) = ((m * (K - 1) : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      rwa [h2'] at h1
    have hlogx_le : Real.log x ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log hx_pos hx_lt_2m1.le
      have h2' : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      rwa [h2'] at h1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrat_ge : (1 - 1 / (K : ℝ)) * (1 - 1 / ((m : ℝ) + 1)) ≤
        Real.log (Erdos1057.carmichaelCounting x) / Real.log x := by
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
      have hLHS_eq : (1 - 1 / (K : ℝ)) * (1 - 1 / ((m : ℝ) + 1)) =
          ((m : ℝ) * ((K : ℝ) - 1)) / ((K : ℝ) * ((m : ℝ) + 1)) := by
        field_simp
        ring
      rw [hLHS_eq, div_le_div_iff₀ (by positivity) hlogx_pos]
      have hlogC_ge' : (m : ℝ) * ((K : ℝ) - 1) * Real.log 2 ≤
          (K : ℝ) * Real.log (Erdos1057.carmichaelCounting x) := by
        push_cast at hlogC_ge
        rw [hKsub] at hlogC_ge
        linarith
      have hlogx_le' : Real.log x ≤ ((m : ℝ) + 1) * Real.log 2 := by
        push_cast at hlogx_le; linarith
      have hmul1 : (m : ℝ) * ((K : ℝ) - 1) * Real.log x ≤
          (m : ℝ) * ((K : ℝ) - 1) * (((m : ℝ) + 1) * Real.log 2) := by
        have hnn : (0 : ℝ) ≤ (m : ℝ) * ((K : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
          nlinarith
        exact mul_le_mul_of_nonneg_left hlogx_le' hnn
      have hmul2 : ((m : ℝ) * ((K : ℝ) - 1) * Real.log 2) * ((m : ℝ) + 1) ≤
          ((K : ℝ) * Real.log (Erdos1057.carmichaelCounting x)) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hlogC_ge' hm1_pos.le
      nlinarith
    have hm_inv : 1 / ((m : ℝ) + 1) < ε / 2 := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (m : ℝ) := by
        have : ⌈2 / ε⌉₊ ≤ m := ((le_max_right 2 _).trans (le_max_right M0 _)).trans hm_ge_M
        exact_mod_cast this
      have h3 : 2 / ε < (m : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hm1_pos]
      linarith
    have hprod : 1 - ε < (1 - 1 / (K : ℝ)) * (1 - 1 / ((m : ℝ) + 1)) := by
      have h1 : (0 : ℝ) < (1 / (K : ℝ)) * (1 / ((m : ℝ) + 1)) := by positivity
      nlinarith
    exact hprod.trans_le hrat_ge
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
