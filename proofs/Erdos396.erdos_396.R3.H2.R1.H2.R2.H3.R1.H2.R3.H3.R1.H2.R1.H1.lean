import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R1

open Finset

private lemma factorization_le_log {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    m.factorization p ≤ Nat.log p m := by
  apply Nat.le_log_of_pow_le hp.one_lt
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)

private lemma factorization_factorial_eq_sum {p : ℕ} (hp : p.Prime) :
    ∀ n b : ℕ, Nat.log p n ≤ b →
      (Nat.factorial n).factorization p = ∑ j ∈ Icc 1 b, n / p ^ j := by
  intro n
  induction n with
  | zero =>
    intro b _
    simp
  | succ n ih =>
    intro b hb
    have hlogn : Nat.log p n ≤ b := le_trans (Nat.log_mono_right (Nat.le_succ n)) hb
    have hfac : (Nat.factorial (n + 1)).factorization p =
        (n + 1).factorization p + (Nat.factorial n).factorization p := by
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
          Finsupp.add_apply]
    rw [hfac, ih b hlogn]
    have hstep : ∑ j ∈ Icc 1 b, (n + 1) / p ^ j =
        ∑ j ∈ Icc 1 b, (n / p ^ j + if p ^ j ∣ n + 1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.succ_div]
    rw [hstep, Finset.sum_add_distrib]
    have hcard : (∑ j ∈ Icc 1 b, if p ^ j ∣ n + 1 then 1 else 0) = (n + 1).factorization p := by
      rw [← Finset.card_filter]
      have hfilt : (Icc 1 b).filter (fun j => p ^ j ∣ n + 1) = Icc 1 ((n + 1).factorization p) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hdvd⟩
          exact ⟨hj1, (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hdvd⟩
        · rintro ⟨hj1, hjle⟩
          refine ⟨⟨hj1, le_trans hjle (le_trans (factorization_le_log hp (Nat.succ_ne_zero n)) hb)⟩, ?_⟩
          exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr hjle
      rw [hfilt, Nat.card_Icc]
      omega
    omega

private lemma centralBinom_factorization_eq {p X : ℕ} (hp : p.Prime) {b : ℕ}
    (hb : Nat.log p (2 * X) ≤ b) :
    (Nat.centralBinom X).factorization p =
      ∑ j ∈ Icc 1 b, ((2 * X) / p ^ j - 2 * (X / p ^ j)) := by
  have hcb_mul : Nat.centralBinom X * (Nat.factorial X * Nat.factorial X) = Nat.factorial (2 * X) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left X (by decide : 0 < 2))
    have hsub : 2 * X - X = X := by omega
    rw [hsub] at h1
    rw [Nat.centralBinom_eq_two_mul_choose]
    linarith
  have hcb_pos : Nat.centralBinom X ≠ 0 := (Nat.centralBinom_pos X).ne'
  have hff_pos : Nat.factorial X * Nat.factorial X ≠ 0 :=
    Nat.mul_ne_zero (Nat.factorial_ne_zero X) (Nat.factorial_ne_zero X)
  have hfac_eq : (Nat.centralBinom X).factorization p + 2 * (Nat.factorial X).factorization p =
      (Nat.factorial (2 * X)).factorization p := by
    have h := congrArg (fun m => m.factorization p) hcb_mul
    rw [Nat.factorization_mul hcb_pos hff_pos, Finsupp.add_apply,
        Nat.factorization_mul (Nat.factorial_ne_zero X) (Nat.factorial_ne_zero X),
        Finsupp.add_apply] at h
    omega
  have hlogX : Nat.log p X ≤ b := le_trans (Nat.log_mono_right (by omega)) hb
  rw [factorization_factorial_eq_sum hp (2 * X) b hb,
      factorization_factorial_eq_sum hp X b hlogX] at hfac_eq
  have hterm : ∀ j ∈ Icc 1 b, 2 * (X / p ^ j) ≤ (2 * X) / p ^ j := by
    intro j _
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    rw [Nat.le_div_iff_mul_le hpos]
    calc
      2 * (X / p ^ j) * p ^ j = 2 * (X / p ^ j * p ^ j) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X (p ^ j))
  have hsum_add : (∑ j ∈ Icc 1 b, ((2 * X) / p ^ j - 2 * (X / p ^ j))) +
      2 * (∑ j ∈ Icc 1 b, X / p ^ j) = ∑ j ∈ Icc 1 b, (2 * X) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (hterm j hj)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro p X hp
  have hlog_le : Nat.log p (2 * X) ≤ 2 * X := by
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    · apply Nat.le_of_lt
      apply Nat.log_lt_of_lt_pow (by omega)
      calc
        2 * X < 2 ^ (2 * X) := Nat.lt_two_pow_self
        _ ≤ p ^ (2 * X) := Nat.pow_le_pow_left hp.two_le (2 * X)
  rw [centralBinom_factorization_eq hp hlog_le]
  have hIco : Ico 1 (2 * X + 1) = Icc 1 (2 * X) := rfl
  rw [hIco, Finset.card_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hrem : X % p ^ j < p ^ j := Nat.mod_lt X hpos
  have hdiv : 2 * X = p ^ j * (2 * (X / p ^ j)) + 2 * (X % p ^ j) := by
    have := Nat.div_add_mod X (p ^ j)
    linarith
  have hq : (2 * X) / p ^ j = 2 * (X / p ^ j) + (2 * (X % p ^ j)) / p ^ j := by
    rw [hdiv, Nat.mul_add_div hpos]
  rw [hq, Nat.add_sub_cancel_left]
  split_ifs with h
  · have h1 : 1 ≤ (2 * (X % p ^ j)) / p ^ j := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have h2 : (2 * (X % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  · exact Nat.div_eq_of_lt (by omega)
