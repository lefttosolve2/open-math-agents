import OMAReductions.R_Erdos396_erdos_396_R6_H2_R2

-- Step Erdos396.erdos_396.R6.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R2
-- Credit: @tarnhold

/-! Exact all-digit base-p Kummer criterion for `Nat.centralBinom`. -/

private lemma mod_pow_succ_eq (p n r : ℕ) (hp : 0 < p) :
    n % p ^ (r + 1) = (n / p ^ r) % p * p ^ r + n % p ^ r := by
  have hpr : 0 < p ^ r := pow_pos hp r
  have hdiv1 : n = (n / p ^ r) * p ^ r + n % p ^ r := (Nat.div_add_mod' n (p ^ r)).symm
  have hdiv2 : n / p ^ r = (n / p ^ r / p) * p + (n / p ^ r) % p := (Nat.div_add_mod' (n / p ^ r) p).symm
  have hlt1 : n % p ^ r < p ^ r := Nat.mod_lt n hpr
  have hlt2 : (n / p ^ r) % p < p := Nat.mod_lt _ hp
  have hlt : (n / p ^ r) % p * p ^ r + n % p ^ r < p ^ (r + 1) := by
    have h1 : ((n / p ^ r) % p + 1) * p ^ r ≤ p * p ^ r :=
      Nat.mul_le_mul_right (p ^ r) hlt2
    rw [pow_succ']
    nlinarith
  have hdecomp : n = ((n / p ^ r) % p * p ^ r + n % p ^ r) + p ^ (r + 1) * (n / p ^ r / p) := by
    rw [pow_succ']
    calc
      n = (n / p ^ r) * p ^ r + n % p ^ r := hdiv1
      _ = ((n / p ^ r / p) * p + (n / p ^ r) % p) * p ^ r + n % p ^ r := by rw [← hdiv2]
      _ = ((n / p ^ r) % p * p ^ r + n % p ^ r) + p * p ^ r * (n / p ^ r / p) := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R2.H1 := by
  classical
  intro p n hp
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : 1 < p := hp.one_lt
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  let b : ℕ := Nat.log p (n + n) + 1
  have hlt_b : n + n < p ^ b := Nat.lt_pow_succ_log_self hp_gt1 (n + n)
  have hfac : n.centralBinom.factorization p =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  constructor
  · intro hdvd
    have hne0 : n.centralBinom.factorization p ≠ 0 :=
      (hp.dvd_iff_one_le_factorization hcb_ne).mp hdvd |> Nat.pos_of_ne_zero ∘ Nat.ne_of_gt |> Nat.ne_of_gt
    rw [hfac, Finset.card_ne_zero] at hne0
    obtain ⟨i0, hi0⟩ := hne0
    have hex : ∃ i, 1 ≤ i ∧ p ^ i ≤ 2 * (n % p ^ i) := by
      refine ⟨i0, (Finset.mem_Ico.mp (Finset.mem_filter.mp hi0).1).1, ?_⟩
      have h := (Finset.mem_filter.mp hi0).2
      omega
    let m := Nat.find hex
    have hm : 1 ≤ m ∧ p ^ m ≤ 2 * (n % p ^ m) := Nat.find_spec hex
    let r := m - 1
    have hmr : m = r + 1 := by omega
    refine ⟨r, ?_⟩
    have hmod := mod_pow_succ_eq p n r hp_pos
    rw [hmr] at hm
    have hprev : 2 * (n % p ^ r) < p ^ r := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp [Nat.mod_one]
      · have hr_lt : r < m := by omega
        have hnot := Nat.find_min hex hr_lt
        push Not at hnot
        exact hnot (by omega)
    have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
    have hineq : p * p ^ r < (2 * ((n / p ^ r) % p) + 1) * p ^ r := by
      have hpow : p ^ (r + 1) = p * p ^ r := pow_succ' p r
      nlinarith [hm.2, hmod, hprev, hpow]
    have hlt' : p < 2 * ((n / p ^ r) % p) + 1 := Nat.lt_of_mul_lt_mul_right hineq
    omega
  · rintro ⟨r, hr⟩
    apply Nat.dvd_of_factorization_pos
    rw [hfac, Finset.card_ne_zero]
    have hmod := mod_pow_succ_eq p n r hp_pos
    have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
    have hge : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
      have hpow : p ^ (r + 1) = p * p ^ r := pow_succ' p r
      have hmul : p * p ^ r ≤ 2 * ((n / p ^ r) % p) * p ^ r := Nat.mul_le_mul_right (p ^ r) hr
      have hmul2 : (n / p ^ r) % p * p ^ r ≤ n % p ^ (r + 1) := by rw [hmod]; exact Nat.le_add_right _ _
      have hmul3 : 2 * ((n / p ^ r) % p) * p ^ r = 2 * ((n / p ^ r) % p * p ^ r) := by ring
      omega
    have hr1_lt : r + 1 < b := by
      have hle_2n : p ^ (r + 1) ≤ n + n := by
        have hmn : n % p ^ (r + 1) ≤ n := Nat.mod_le n _
        omega
      have hpow_lt : p ^ (r + 1) < p ^ b := lt_of_le_of_lt hle_2n hlt_b
      exact (Nat.pow_lt_pow_iff_right hp_gt1).mp hpow_lt
    exact ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hr1_lt⟩, hge⟩⟩
