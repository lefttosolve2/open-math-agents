import OMAReductions.R_Erdos396_erdos_396_R45

theorem OMA.aux_carry_ite (P n : ℕ) (hP : 0 < P) :
    (2 * n) / P - 2 * (n / P) = (if P ≤ 2 * (n % P) then 1 else 0) := by
  have h := Nat.div_add_mod n P
  have hr : n % P < P := Nat.mod_lt n hP
  split_ifs with hc
  · have e : (2 * n) / P = 2 * (n / P) + 1 := by
      apply Nat.div_eq_of_lt_le
      · have : (2 * (n / P) + 1) * P = 2 * (P * (n / P)) + P := by ring
        omega
      · have : (2 * (n / P) + 1 + 1) * P = 2 * (P * (n / P)) + 2 * P := by ring
        omega
    omega
  · have e : (2 * n) / P = 2 * (n / P) := by
      apply Nat.div_eq_of_lt_le
      · have : 2 * (n / P) * P = 2 * (P * (n / P)) := by ring
        omega
      · have : (2 * (n / P) + 1) * P = 2 * (P * (n / P)) + P := by ring
        omega
    omega

theorem OMA.aux_win_le (P n k : ℕ) (hk : k + 1 < P) : n / P - (n - (k + 1)) / P ≤ 1 := by
  have h1 : n / P ≤ ((n - (k + 1)) + P) / P := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ (by omega : 0 < P)] at h1
  omega

theorem OMA.aux_cb_sum (p n : ℕ) [hp : Fact p.Prime] :
    padicValNat p n.centralBinom =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have e1 : 2 * n - n = n := by omega
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self _), e1, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [OMA.aux_carry_ite (p ^ j) n (pow_pos hp.out.pos j), two_mul]

theorem OMA.aux_desc_sum (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) :
    padicValNat p (n.descFactorial (k + 1)) =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
  have hf := Nat.factorial_mul_descFactorial (n := n) (k := k + 1) (by omega)
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
    exact this
  have hv := congrArg (padicValNat p) hf
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hd0] at hv
  have l1 : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have l2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [padicValNat_factorial l1, padicValNat_factorial l2] at hv
  have hsplit : ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) +
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ j =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.sub_le _ _))
  omega

theorem OMA.aux_main : (∀ p k n : ℕ, p.Prime → k < n →
    (∀ j : ℕ, 1 ≤ j →
      (2 * n) / p ^ j - 2 * (n / p ^ j) = (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ∧
      (k + 1 < p ^ j → n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1)) ∧
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ∧
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)))) := by
  constructor
  · intro p k n hp hkn
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun j _ => ⟨OMA.aux_carry_ite (p ^ j) n (pow_pos hp.pos j), fun h => OMA.aux_win_le (p ^ j) n k h⟩, ?_, ?_⟩
    · rw [Nat.factorization_def _ hp]; exact OMA.aux_cb_sum p n
    · rw [Nat.factorization_def _ hp]; exact OMA.aux_desc_sum p k n hkn
  · intro k n hkn
    have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
      exact this
    rw [← Nat.factorization_prime_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    constructor
    · intro h p hp _
      have : Fact p.Prime := ⟨hp⟩
      have := h p hp
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, OMA.aux_cb_sum p n,
        OMA.aux_desc_sum p k n hkn] at this
      exact this
    · intro h p hp
      have : Fact p.Prime := ⟨hp⟩
      by_cases hd : p ∣ n.descFactorial (k + 1)
      · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, OMA.aux_cb_sum p n,
          OMA.aux_desc_sum p k n hkn]
        exact h p hp hd
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := OMA.aux_main
