import OMAReductions.R_Green59_green_59_variants_balog_R1

-- Step Green59.green_59.variants.balog.R1.H1: Mertens second theorem
-- Credit: @xor2k

namespace OMA.Proof_Green59_green_59_variants_balog_R1_H1

open Filter Finset Topology

private noncomputable def M (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ)⁻¹

private lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac : n.factorial ≤ n ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Nat.factorial_succ, pow_succ']
        calc (k + 1) * k.factorial ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ (ih hk)
          _ ≤ (k + 1) * (k + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n ^ n : ℕ) : ℝ) := Real.log_le_log hpos (by exact_mod_cast hfac)
    _ = Real.log ((n : ℝ) ^ n) := by push_cast; rfl
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _

private lemma le_log_factorial (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hlog_step : Real.log (((k + 1).factorial : ℕ) : ℝ) =
        Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hlog_diff : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
      have h3 : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    rw [hlog_step]
    push_cast at hlog_diff ⊢
    linarith

private lemma log_div_mul_pred_le (k : ℕ) (hk : 2 ≤ k) :
    Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hs1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq : (k : ℝ) = (Real.sqrt (k : ℝ)) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
    have h1 := Real.log_le_sub_one_of_pos hs_pos
    have hlog_eq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hdiff : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
      1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    have hsq_diff : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      have : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
          (Real.sqrt (k : ℝ)) ^ 2 - (Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 := by ring
      rw [this, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, hkm1_eq]; ring
    field_simp [hs1_pos.ne', hs_pos.ne', hsum_pos.ne']
    linarith
  rw [hdiff]
  have hden_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 4 * ((k : ℝ) - 1) * Real.sqrt (k : ℝ) := by
    have hs1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hkm1_eq]; linarith)
    have hk_le : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
          ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right hs1_le hs_pos.le
        _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))
        ≤ (k : ℝ) * (2 * Real.sqrt (k : ℝ)) := by
          apply mul_le_mul h1 (by linarith) (by positivity) hk_pos.le
      _ ≤ (2 * ((k : ℝ) - 1)) * (2 * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = 4 * ((k : ℝ) - 1) * Real.sqrt (k : ℝ) := by ring
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by rw [← hkm1_eq]; exact hk1_pos
  have hinv_le : 1 / (4 * ((k : ℝ) - 1) * Real.sqrt (k : ℝ)) ≤
      1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      2 / (((k : ℝ) - 1) * Real.sqrt (k : ℝ)) := by
    calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
        ≤ (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 2 / (((k : ℝ) - 1) * Real.sqrt (k : ℝ)) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          calc (2 * Real.sqrt (k : ℝ)) * (((k : ℝ) - 1) * Real.sqrt (k : ℝ))
              = 2 * ((k : ℝ) - 1) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
            _ = 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by
                rw [Real.mul_self_sqrt hk_pos.le]; ring
  calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ 2 / (((k : ℝ) - 1) * Real.sqrt (k : ℝ)) := hstep1
    _ = 8 * (1 / (4 * ((k : ℝ) - 1) * Real.sqrt (k : ℝ))) := by
        field_simp [hs_pos.ne', hkm1_pos.ne']
        ring
    _ ≤ 8 * (1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinv_le (by norm_num)

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Ioc 0 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hle1 : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k hk _
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hle2 : ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
    Finset.sum_le_sum fun k hk => log_div_mul_pred_le k (Finset.mem_Icc.mp hk).1
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
      1 - 1 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  calc ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := hle1.trans hle2
    _ = 8 * ∑ k ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 8 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [htel n hn]
          have : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
          linarith

private lemma log_factorial_eq_sum_padic (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial =
      ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) := by
    simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hfac_ne).symm
  have hpf : n.factorial.primeFactors = (Finset.Ioc 0 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Ioc, ne_eq, hfac_ne,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨⟨hp.pos, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hle⟩
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        ((p : ℝ) ^ (padicValNat p n.factorial)) := by
    conv_lhs => rw [hprod, hpf]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Nat.factorization_def n.factorial hp_prime]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

private lemma mertens_first (n : ℕ) (hn : 1 ≤ n) :
    |M n - Real.log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htheta_eq : Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have htheta_le : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
    rw [← htheta_eq]
    have h1 := Chebyshev.theta_le_log4_mul_x hn_pos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; linarith
    calc Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) := h1
      _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hlog4 hn_pos.le
  -- Upper bound on log(n!):
  have hlog_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * M n + 8 * (n : ℝ) := by
    rw [log_factorial_eq_sum_padic]
    have h1 : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hleg := sub_one_mul_padicValNat_factorial (p := p) n
      have hle_nat : (p - 1) * padicValNat p n.factorial ≤ n := by omega
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      have hle_real : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        rw [le_div_iff₀ hp1_pos]
        have hc : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hc
        linarith
      exact mul_le_mul_of_nonneg_right hle_real
        (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
    have hsplit : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) =
        (n : ℝ) * M n + (n : ℝ) * ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [M, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    have h8 := mul_le_mul_of_nonneg_left (sum_log_div_mul_pred_le n) hn_pos.le
    linarith
  -- Lower bound on log(n!):
  have hlog_lower : (n : ℝ) * M n - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_padic]
    have h1 : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
          (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hpad : n / p ≤ padicValNat p n.factorial := by
        rw [padicValNat_factorial (b := Nat.log p n + 2) (by omega)]
        have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := by simp
        have hle := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
        simpa using hle
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hdiv_le : (n : ℝ) / (p : ℝ) - 1 ≤ (n / p : ℕ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        have hnat : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hp_prime.pos
          nlinarith
        have hreal : (n : ℝ) < ((n / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hnat
        push_cast at hreal
        linarith
      have hle_real : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) :=
        hdiv_le.trans (by exact_mod_cast hpad)
      exact mul_le_mul_of_nonneg_right hle_real
        (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
    have hsplit : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * M n - ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [M, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    linarith
  have hfl_le := log_factorial_le n hn
  have hle_fl := le_log_factorial n hn
  have hdiff_le : (n : ℝ) * (M n - Real.log (n : ℝ)) ≤ 2 * (n : ℝ) := by linarith
  have hdiff_ge : -9 * (n : ℝ) ≤ (n : ℝ) * (M n - Real.log (n : ℝ)) := by linarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

private lemma abel_sum_S (N : ℕ) (hN : 2 ≤ N) :
    S N = M N / Real.log (N : ℝ) +
      ∑ k ∈ Finset.Ico 2 N, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hS2 : S 2 = (2 : ℝ)⁻¹ := by
      unfold S
      have : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [this]; simp
    have hM2 : M 2 = Real.log 2 / 2 := by
      unfold M
      have : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [this]; simp
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, hS2, hM2]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    field_simp [hlog2]
  | succ N hN ih =>
    have hlogN : Real.log ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))).ne'
    have hS_step : S (N + 1) = S N + if (N + 1).Prime then ((N + 1 : ℕ) : ℝ)⁻¹ else 0 := by
      unfold S
      have hIoc : Finset.Ioc 0 (N + 1) = insert (N + 1) (Finset.Ioc 0 N) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp), add_comm]
      · simp
    have hM_step : M (N + 1) = M N +
        if (N + 1).Prime then Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) else 0 := by
      unfold M
      have hIoc : Finset.Ioc 0 (N + 1) = insert (N + 1) (Finset.Ioc 0 N) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp), add_comm]
      · simp
    have hIco : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hS_step, ih, hM_step, hIco, Finset.sum_insert (by simp)]
    split_ifs with hp
    · field_simp [hlogN]; ring
    · ring

private lemma log_log_diff_bound (k : ℕ) (hk : 2 ≤ k) :
    let u := Real.log (k : ℝ)
    let v := Real.log ((k + 1 : ℕ) : ℝ)
    0 ≤ (Real.log v - Real.log u) - u * (1 / u - 1 / v) ∧
    (Real.log v - Real.log u) - u * (1 / u - 1 / v) ≤
      1 / ((Real.log 2) ^ 2 * (k : ℝ) ^ 2) := by
  intro u v
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hu_ge : Real.log 2 ≤ u := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos (by norm_num)) hu_ge
  have huv : u < v := Real.log_lt_log hk_pos (by exact_mod_cast Nat.lt_succ_self k)
  have hv_pos : 0 < v := hu_pos.trans huv
  have hlog_vu : Real.log v - Real.log u = Real.log (v / u) :=
    (Real.log_div hv_pos.ne' hu_pos.ne').symm
  have hlow : 1 - u / v ≤ Real.log (v / u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have h2 : Real.log (u / v) = -Real.log (v / u) := by
      rw [Real.log_div hu_pos.ne' hv_pos.ne', Real.log_div hv_pos.ne' hu_pos.ne']; ring
    linarith
  have hhi : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  have hterm : u * (1 / u - 1 / v) = 1 - u / v := by field_simp [hu_pos.ne', hv_pos.ne']
  rw [hlog_vu, hterm]
  constructor
  · linarith
  · have hstep1 : Real.log (v / u) - (1 - u / v) ≤ (v - u) ^ 2 / (u * v) := by
      have : (v / u - 1) - (1 - u / v) = (v - u) ^ 2 / (u * v) := by
        field_simp [hu_pos.ne', hv_pos.ne']
      linarith
    have hvmu : v - u ≤ 1 / (k : ℝ) := by
      have : v - u = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
        (Real.log_div hk1_pos.ne' hk_pos.ne').symm
      rw [this]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hvmu_nn : 0 ≤ v - u := by linarith
    have hsq : (v - u) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
      calc (v - u) ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by nlinarith
        _ = 1 / (k : ℝ) ^ 2 := by ring
    have huv_ge : (Real.log 2) ^ 2 ≤ u * v := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc Real.log (v / u) - (1 - u / v)
        ≤ (v - u) ^ 2 / (u * v) := hstep1
      _ ≤ (1 / (k : ℝ) ^ 2) / ((Real.log 2) ^ 2) := by
          apply div_le_div₀ (by positivity) hsq (by positivity) huv_ge
      _ = 1 / ((Real.log 2) ^ 2 * (k : ℝ) ^ 2) := by ring

private lemma mertens_second_nat :
    ∃ C : ℝ, Tendsto (fun N : ℕ => S N - Real.log (Real.log (N : ℝ))) atTop (nhds C) := by
  let R : ℕ → ℝ := fun k => M k - Real.log (k : ℝ)
  let f : ℕ → ℝ := fun k =>
    if 2 ≤ k then R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) else 0
  let g : ℕ → ℝ := fun k =>
    if 2 ≤ k then
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
    else 0
  -- Summability of f via telescoping bound on 9 * (1/log k - 1/log(k+1))
  have hf_sum : Summable f := by
    let b : ℕ → ℝ := fun k =>
      if 2 ≤ k then 9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) else 0
    have hb_nn : ∀ k, 0 ≤ b k := by
      intro k
      dsimp [b]
      split_ifs with hk
      · have hu_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have huv : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
        have hinv : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
          one_div_le_one_div_of_le hu_pos huv
        linarith
      · exact le_rfl
    have hb_sum : Summable b := by
      apply summable_of_sum_range_le hb_nn (c := 9 / Real.log 2)
      intro n
      have htel : ∀ m : ℕ, 2 ≤ m →
          ∑ k ∈ Finset.Ico 2 m, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 / Real.log 2 - 1 / Real.log (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]
          ring
      rcases lt_or_ge n 2 with hn | hn
      · have : ∑ k ∈ Finset.range n, b k = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have : k < n := Finset.mem_range.mp hk
          simp [b, show ¬ 2 ≤ k by omega]
        rw [this]
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      · have hsplit : ∑ k ∈ Finset.range n, b k =
            ∑ k ∈ Finset.Ico 2 n,
              9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          symm
          apply Finset.sum_subset_zero_on_sdiff
          · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          · intro k hk
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
            simp [b, show ¬ 2 ≤ k by omega]
          · intro k hk
            simp [b, (Finset.mem_Ico.mp hk).1]
        rw [hsplit, ← Finset.mul_sum, htel n hn, mul_sub, mul_one_div]
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have : 0 ≤ 1 / Real.log (n : ℝ) := by positivity
        linarith
    refine Summable.of_norm_bounded hb_sum fun k => ?_
    dsimp [f, b]
    split_ifs with hk
    · rw [abs_mul]
      have hR : |R k| ≤ 9 := mertens_first k (by omega)
      have hu_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have huv : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hu_pos huv; linarith
      rw [abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right hR hdiff_nn
    · simp
  -- Summability of g via 1 / ((log 2)^2 * k^2)
  have hg_sum : Summable g := by
    have hinv2 : Summable (fun k : ℕ => ((Real.log 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_norm_bounded hinv2 fun k => ?_
    dsimp [g]
    split_ifs with hk
    · have hb := log_log_diff_bound k hk
      rw [abs_of_nonneg hb.1]
      calc _ ≤ 1 / ((Real.log 2) ^ 2 * (k : ℝ) ^ 2) := hb.2
        _ = ((Real.log 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by ring
    · simp; positivity
  refine ⟨1 - Real.log (Real.log 2) + ∑' k, f k - ∑' k, g k, ?_⟩
  have hf_t : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k) atTop (nhds (∑' k, f k)) :=
    hf_sum.hasSum.tendsto_sum_nat
  have hg_t : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (nhds (∑' k, g k)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hR_t : Tendsto (fun N : ℕ => R N / Real.log (N : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => 9 / Real.log (N : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]
      exact div_le_div_of_nonneg_right (mertens_first N (by omega)) hlog_pos.le
    · have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop (a := (9 : ℝ)) hlog_top
  have hcomb : Tendsto (fun N : ℕ =>
      (1 - Real.log (Real.log 2)) + R N / Real.log (N : ℝ) +
        (∑ k ∈ Finset.range N, f k) - (∑ k ∈ Finset.range N, g k))
      atTop (nhds (1 - Real.log (Real.log 2) + ∑' k, f k - ∑' k, g k)) := by
    have h1 := (((tendsto_const_nhds (x := 1 - Real.log (Real.log 2))).add hR_t).add hf_t).sub hg_t
    simpa only [add_zero] using h1
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have htel_ll : ∑ k ∈ Finset.Ico 2 N,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      ring
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hf_eq : ∑ k ∈ Finset.range N, f k =
      ∑ k ∈ Finset.Ico 2 N, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
      simp [f, show ¬ 2 ≤ k by omega]
    · intro k hk; simp [f, (Finset.mem_Ico.mp hk).1]
  have hg_eq : ∑ k ∈ Finset.range N, g k =
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) -
      ∑ k ∈ Finset.Ico 2 N,
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ k ∈ Finset.range N, g k =
        ∑ k ∈ Finset.Ico 2 N,
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
            Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
      symm
      apply Finset.sum_subset_zero_on_sdiff
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        simp [g, show ¬ 2 ≤ k by omega]
      · intro k hk; simp [g, (Finset.mem_Ico.mp hk).1]
    rw [h1, Finset.sum_sub_distrib, htel_ll]
  have hM_split : M N / Real.log (N : ℝ) = 1 + R N / Real.log (N : ℝ) := by
    dsimp [R]; field_simp [hlogN_ne]; ring
  have hsum_split : ∑ k ∈ Finset.Ico 2 N,
        M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 2 N,
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Ico 2 N,
        R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [R]; ring
  rw [abel_sum_S N hN, hM_split, hsum_split, hf_eq, hg_eq]
  ring

theorem solution : OMA.R_Green59_green_59_variants_balog_R1.H1 := by
  obtain ⟨C, hC⟩ := mertens_second_nat
  refine ⟨C, ?_⟩
  have hfloor_top : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(b : ℝ), fun x hx => Nat.le_floor hx⟩
  have h1 : Tendsto (fun x : ℝ => S ⌊x⌋₊ - Real.log (Real.log (⌊x⌋₊ : ℝ))) atTop (nhds C) :=
    hC.comp hfloor_top
  have h2 : Tendsto (fun x : ℝ => Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => 1 / (Real.log 2 * (⌊x⌋₊ : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hfl2 : 2 ≤ ⌊x⌋₊ := by
        have : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
        exact this
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hx_pos : 0 < x := by linarith
      have hu_ge : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hfl2)
      have hu_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hu_ge
      have huv : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
      have hv_pos : 0 < Real.log x := lt_of_lt_of_le hu_pos huv
      have hdiff_nn : 0 ≤ Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)) :=
        sub_nonneg.mpr (Real.log_le_log hu_pos huv)
      rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn, ← Real.log_div hv_pos.ne' hu_pos.ne']
      have hlog1 : Real.log (Real.log x / Real.log (⌊x⌋₊ : ℝ)) ≤
          (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        have : Real.log x / Real.log (⌊x⌋₊ : ℝ) - 1 =
            (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := by
          field_simp [hu_pos.ne']
        linarith
      have hlog2 : Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 / (⌊x⌋₊ : ℝ) := by
        rw [← Real.log_div hx_pos.ne' hfl_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hx_pos hfl_pos)
        have hlt : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 / (⌊x⌋₊ : ℝ) := by
          rw [div_sub_one hfl_pos.ne', div_le_div_iff_of_pos_right hfl_pos]
          linarith
        linarith
      calc Real.log (Real.log x / Real.log (⌊x⌋₊ : ℝ))
          ≤ (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := hlog1
        _ ≤ (1 / (⌊x⌋₊ : ℝ)) / Real.log 2 := by
            apply div_le_div₀ (by positivity) hlog2 (Real.log_pos (by norm_num)) hu_ge
        _ = 1 / (Real.log 2 * (⌊x⌋₊ : ℝ)) := by ring
    · have hfl_real : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hfloor_top
      have hmul : Tendsto (fun x : ℝ => Real.log 2 * (⌊x⌋₊ : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) hfl_real
      simpa using tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hmul
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun x => ?_
  dsimp [S]
  ring

end OMA.Proof_Green59_green_59_variants_balog_R1_H1

theorem OMA.solution : OMA.R_Green59_green_59_variants_balog_R1.H1 :=
  OMA.Proof_Green59_green_59_variants_balog_R1_H1.solution
