import OMAReductions.R_Erdos1139_erdos_1139_R1

-- Credit: @Oceanswave
/-! `Nat.nth` gap-bracketing and `EReal` limsup-top bridge (`Erdos1139.erdos_1139.R1.H1`). -/

open Filter
open scoped ArithmeticFunction.Omega Classical

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact lt_trans (by norm_num) Real.exp_one_gt_d9

theorem OMA.solution : OMA.R_Erdos1139_erdos_1139_R1.H1 := by
  intro h2
  let P : ℕ → Prop := fun n => 0 < n ∧ Ω n ≤ 2
  let u : ℕ → ℕ := Nat.nth P
  have hP_inf : {n | P n}.Infinite := by
    refine Nat.infinite_setOfPred_prime.mono ?_
    intro p hp
    refine ⟨hp.pos, ?_⟩
    rw [ArithmeticFunction.cardFactors_apply_prime hp]
    omega
  have hu_mono : StrictMono u := Nat.nth_strictMono hP_inf
  have hu_mem : ∀ k, P (u k) := Nat.nth_mem_of_infinite hP_inf
  have hu_ge : ∀ k, k + 1 ≤ u k := by
    intro k
    induction k with
    | zero => exact (hu_mem 0).1
    | succ k ih =>
      have hlt : u k < u (k + 1) := hu_mono (Nat.lt_succ_self k)
      omega
  have hfreq : ∀ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ((B : ℝ) : EReal) ≤ ((((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : ℝ) : EReal) := by
    intro B
    rw [frequently_atTop]
    intro K
    let K' := max K 1
    obtain ⟨a, L, ha_ge, hL_ge, hrun⟩ := h2 (2 * B + 2) (max (u K') 4)
    have ha_uK : u K' ≤ a := (le_max_left _ _).trans ha_ge
    have ha4 : 4 ≤ a := (le_max_right _ _).trans ha_ge
    have hK'_le_a : K' ≤ a := le_trans (by have := hu_ge K'; omega) ha_uK
    let k := Nat.findGreatest (fun i => u i ≤ a) a
    have hk_ge_K' : K' ≤ k := Nat.le_findGreatest hK'_le_a ha_uK
    have hk_ge_K : K ≤ k := (le_max_left K 1).trans hk_ge_K'
    have hk_ge_1 : 1 ≤ k := (le_max_right K 1).trans hk_ge_K'
    have huk_le_a : u k ≤ a :=
      Nat.findGreatest_spec (P := fun i => u i ≤ a) hK'_le_a ha_uK
    have ha_lt_uk1 : a < u (k + 1) := by
      by_contra hle
      push Not at hle
      have hk1_le_a : k + 1 ≤ a := le_trans (by have := hu_ge (k + 1); omega) hle
      have hk1_le_k : k + 1 ≤ k := Nat.le_findGreatest hk1_le_a hle
      omega
    have hgap_ge : a + L + 1 ≤ u (k + 1) := by
      by_contra hlt
      push Not at hlt
      let j := u (k + 1) - a
      have hj1 : 1 ≤ j := by omega
      have hjL : j ≤ L := by omega
      have h3 := hrun j hj1 hjL
      have haj : a + j = u (k + 1) := by omega
      rw [haj] at h3
      have h2' := (hu_mem (k + 1)).2
      omega
    refine ⟨k, hk_ge_K, ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1
      linarith
    rw [le_div_iff₀ hlog_pos]
    have hk1_le_a : (k : ℝ) + 1 ≤ (a : ℝ) := by
      have : k + 1 ≤ a := (hu_ge k).trans huk_le_a
      exact_mod_cast this
    have ha_lt_pow : (a : ℝ) < (2 : ℝ) ^ (Nat.log 2 a + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hlog_le : Real.log ((k : ℝ) + 1) ≤ ((Nat.log 2 a : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_le_log hk1_pos (hk1_le_a.trans ha_lt_pow.le)
      rw [Real.log_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hlog2_ge2 : 2 ≤ Nat.log 2 a := by
      have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
      rwa [Nat.log_pow (by decide : 1 < 2)] at this
    have hlog_le_2 : Real.log ((k : ℝ) + 1) ≤ 2 * (Nat.log 2 a : ℝ) := by
      have hlt1 := log_two_lt_one
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2' : (2 : ℝ) ≤ (Nat.log 2 a : ℝ) := by exact_mod_cast hlog2_ge2
      nlinarith
    have hdiff_nat : (2 * B + 2) * Nat.log 2 a ≤ u (k + 1) - u k := by omega
    have hdiff_r : ((2 * B + 2 : ℕ) : ℝ) * (Nat.log 2 a : ℝ) ≤ (u (k + 1) : ℝ) - (u k : ℝ) := by
      have hle_u : u k ≤ u (k + 1) := (hu_mono (Nat.lt_succ_self k)).le
      have hcast : ((u (k + 1) - u k : ℕ) : ℝ) = (u (k + 1) : ℝ) - (u k : ℝ) :=
        Nat.cast_sub hle_u
      rw [← hcast]
      exact_mod_cast hdiff_nat
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
    have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 a : ℝ) := by positivity
    push_cast at hdiff_r
    nlinarith
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb => ?_
  cases b with
  | top => exact (lt_irrefl ⊤ hb).elim
  | bot =>
    have h0 : (((0 : ℕ) : ℝ) : EReal) ≤
        atTop.limsup (fun k : ℕ => (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) :=
      Filter.le_limsup_of_frequently_le (hfreq 0)
    exact lt_of_lt_of_le (EReal.bot_lt_coe ((0 : ℕ) : ℝ)) h0
  | coe r =>
    obtain ⟨B, hB⟩ := exists_nat_gt r
    have hle : ((B : ℝ) : EReal) ≤
        atTop.limsup (fun k : ℕ => (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) :=
      Filter.le_limsup_of_frequently_le (hfreq B)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hB) hle
