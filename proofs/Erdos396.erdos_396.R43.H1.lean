import OMAReductions.R_Erdos396_erdos_396_R43

theorem OMA.aux_low_digits (p n L : ℕ) (hp : p.Prime) (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    ∀ j, j ≤ L → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 : 2 * (n / p ^ j % p) + 1 ≤ p := h2
    have h4 : p ^ j * (2 * (n / p ^ j % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h3
    have e : p ^ j * (2 * (n / p ^ j % p) + 1) = 2 * (p ^ j * (n / p ^ j % p)) + p ^ j := by ring
    omega

theorem OMA.aux_cb_le (p n L : ℕ) [hp : Fact p.Prime]
    (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    padicValNat p n.centralBinom ≤ Nat.log p (2 * n) - L := by
  have hlow := OMA.aux_low_digits p n L hp.out h
  have e1 : 2 * n - n = n := by omega
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one _), e1]
  have hsub : (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) ⊆ Finset.Ico (L + 1) (Nat.log p (2 * n) + 1) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    rw [Finset.mem_Ico]
    refine ⟨?_, hi.1.2⟩
    by_contra hcon
    have := hlow i (by omega)
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem OMA.aux_main : (∀ p n L : ℕ, p.Prime →
    (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
    (∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j) ∧
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L ∧
    (2 * n < p ^ L → ¬ p ∣ n.centralBinom)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p L : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) →
        p ^ (L + (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) ∧
      n.descFactorial (k + 1) ∣ n.centralBinom)) := by
  constructor
  · intro p n L hp h
    have : Fact p.Prime := ⟨hp⟩
    have hcb := OMA.aux_cb_le p n L h
    refine ⟨fun j hj => OMA.aux_low_digits p n L hp h j (by have := Finset.mem_Ico.mp hj; omega), ?_, ?_⟩
    · rw [Nat.factorization_def _ hp]; exact hcb
    · intro hlt hd
      have hpos := Nat.Prime.factorization_pos_of_dvd hp (Nat.centralBinom_ne_zero n) hd
      rw [Nat.factorization_def _ hp] at hpos
      have hlog : Nat.log p (2 * n) ≤ L := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0]; simp
        · by_contra hcon
          have h1 : p ^ L ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos (by omega)
          have h2 := Nat.pow_log_le_self p (by omega : 2 * n ≠ 0)
          omega
      omega
  · intro k n hkn
    refine ⟨fun hdvd => ⟨?_, hdvd⟩, fun h => h.2⟩
    intro p L hp hd h
    have : Fact p.Prime := ⟨hp⟩
    have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
      exact this
    have hpos := Nat.Prime.factorization_pos_of_dvd hp hd0 hd
    have hle : (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)).mpr hdvd p
    have hcb := OMA.aux_cb_le p n L h
    rw [← Nat.factorization_def _ hp] at hcb
    have h1 : p ^ (L + (n.descFactorial (k + 1)).factorization p) ≤ p ^ Nat.log p (2 * n) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    exact le_trans h1 (Nat.pow_log_le_self p (by omega))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := OMA.aux_main
