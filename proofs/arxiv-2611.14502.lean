import OMAStatements.S_arxiv_2611_14502
import Mathlib

open OMA.S_arxiv_2611_14502 PowerSeries

private lemma centralBinom_succ_mul (n : ℕ) :
    (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega, ← Nat.centralBinom_eq_two_mul_choose] at h1
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h2
  have h3 : (2 * (n + 1)).factorial = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h3, ← h2] at h1
  have h4 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  rw [h4] at h1
  have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
  have h5 : (n + 1) * (n + 1).centralBinom * ((n + 1) * n.factorial * n.factorial) =
      2 * (2 * n + 1) * n.centralBinom * ((n + 1) * n.factorial * n.factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos h5

private lemma centralBinom_mod_p_eq_choose (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ k : ℕ, k ≤ (p - 1) / 2 →
      ((k.centralBinom : ℕ) : ZMod p) = (-1 : ZMod p) ^ k * (4 : ZMod p) ^ k *
        ((((p - 1) / 2).choose k : ℕ) : ZMod p) := by
  have hp_odd : 2 * ((p - 1) / 2) + 1 = p := by
    have := (Fact.out : p.Prime).eq_two_or_odd
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
  intro k
  induction k with
  | zero => intro _; simp [Nat.centralBinom]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hcb : (((k + 1 : ℕ) : ZMod p)) * ((k + 1).centralBinom : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * (k.centralBinom : ZMod p) := by
      have h := congrArg (Nat.cast (R := ZMod p)) (centralBinom_succ_mul k)
      push_cast at h ⊢
      exact h
    have hch : (((k + 1 : ℕ) : ZMod p)) * ((((p - 1) / 2).choose (k + 1) : ℕ) : ZMod p) =
        ((((p - 1) / 2 - k : ℕ) : ZMod p)) * ((((p - 1) / 2).choose k : ℕ) : ZMod p) := by
      have hnat : ((p - 1) / 2).choose (k + 1) * (k + 1) =
          ((p - 1) / 2).choose k * ((p - 1) / 2 - k) := by
        have := Nat.choose_succ_right_eq ((p - 1) / 2) k
        linarith
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      push_cast at hcast ⊢
      linear_combination hcast
    have h2r : (2 : ZMod p) * (((p - 1) / 2 - k : ℕ) : ZMod p) = -(2 * (k : ZMod p) + 1) := by
      have hnat : 2 * ((p - 1) / 2 - k) + (2 * k + 1) = p := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      linear_combination hcast
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    apply mul_left_cancel₀ hk1_ne
    rw [hcb, ih', pow_succ (-1 : ZMod p) k, pow_succ (4 : ZMod p) k]
    calc 2 * (2 * (k : ZMod p) + 1) *
          ((-1 : ZMod p) ^ k * (4 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p))
        = (-1 : ZMod p) ^ k * (-1) * ((4 : ZMod p) ^ k * 4) *
          ((2 : ZMod p) * (((p - 1) / 2 - k : ℕ) : ZMod p) * (2 : ZMod p)⁻¹ *
            ((((p - 1) / 2).choose k : ℕ) : ZMod p)) := by
            rw [h2r]
            field_simp [h2ne]
            ring
      _ = ((k + 1 : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ k * (-1) * ((4 : ZMod p) ^ k * 4) *
            ((((p - 1) / 2).choose (k + 1) : ℕ) : ZMod p)) := by
            have h2inv : (2 : ZMod p) * (((p - 1) / 2 - k : ℕ) : ZMod p) * (2 : ZMod p)⁻¹ =
                (((p - 1) / 2 - k : ℕ) : ZMod p) := by
              rw [mul_right_comm, mul_inv_cancel₀ h2ne, one_mul]
            rw [h2inv]
            linear_combination -((-1 : ZMod p) ^ k * (-1) * ((4 : ZMod p) ^ k * 4)) * hch

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hp hp5
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = ((16 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h4] at hdvd
    have h2 := hp.dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by omega) h2
    omega
  ext n
  rw [F, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hHcoeff : ∀ j : ℕ, PowerSeries.coeff j (H p : PowerSeries (ZMod p)) =
      if j ≤ (p - 1) / 2 then ((((p - 1) / 2).choose j : ℕ) : ZMod p) ^ 2 else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    unfold H
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj'; exact absurd (Finset.mem_range.mpr (by omega)) hj'
    · apply Finset.sum_eq_zero
      intro b hb
      have hlt : b < (p - 1) / 2 + 1 := Finset.mem_range.mp hb
      have hne : j ≠ b := by omega
      simp [hne]
  set k := n % p
  set m := n / p
  have hk_lt : k < p := Nat.mod_lt n hp_pos
  have hnm : p * m + k = n := Nat.div_add_mod n p
  have hsum_eq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff x.1) (H p : PowerSeries (ZMod p)) * (PowerSeries.coeff x.2) (Fpow p) =
      if k ≤ (p - 1) / 2 then ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 * coeffF p m else 0 := by
    rw [Finset.sum_eq_single (k, p * m)]
    · rw [hHcoeff k, Fpow, PowerSeries.coeff_mk]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hp_pos]
      split_ifs <;> simp
    · intro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [hHcoeff a, Fpow, PowerSeries.coeff_mk]
      split_ifs with ha hb
      · exfalso
        obtain ⟨q, rfl⟩ := hb
        have ha_lt : a < p := by omega
        have hmod : a = k := by
          have : (a + p * q) % p = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
          rw [hab] at this; exact this.symm
        have hdiv : q = m := by
          have hpq : p * q = p * m := by omega
          exact Nat.eq_of_mul_eq_mul_left hp_pos hpq
        exact hne (by simp [hmod, hdiv])
      · simp
      · simp
      · simp
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  rw [hsum_eq]
  have hlucas : ((n.centralBinom : ℕ) : ZMod p) =
      ((((2 * n) % p).choose k : ℕ) : ZMod p) * ((((2 * n) / p).choose m : ℕ) : ZMod p) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
    have hcast : (((2 * n).choose n : ℕ) : ZMod p) =
        (((((2 * n) % p).choose (n % p) * ((2 * n) / p).choose (n / p)) : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    simpa [k, m] using hcast
  have h2n_eq : 2 * n = p * (2 * m) + 2 * k := by rw [← hnm]; ring
  split_ifs with hkr
  · have h2k_lt : 2 * k < p := by omega
    have h2n_mod : (2 * n) % p = 2 * k := by
      rw [h2n_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2k_lt]
    have h2n_div : (2 * n) / p = 2 * m := by
      rw [h2n_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h2k_lt, add_zero]
    rw [h2n_mod, h2n_div, ← Nat.centralBinom_eq_two_mul_choose,
        ← Nat.centralBinom_eq_two_mul_choose] at hlucas
    have hcb_k := centralBinom_mod_p_eq_choose p hp5 k hkr
    have h16p : (16 : ZMod p) ^ p = 16 := ZMod.pow_card (16 : ZMod p)
    have h16n : (16 : ZMod p) ^ n = (16 : ZMod p) ^ m * (16 : ZMod p) ^ k := by
      rw [← hnm, pow_add, pow_mul, h16p]
    unfold coeffF
    rw [hlucas, hcb_k, h16n, mul_inv, mul_pow, mul_pow, mul_pow]
    have hneg1 : ((-1 : ZMod p) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4pow : ((4 : ZMod p) ^ k) ^ 2 = (16 : ZMod p) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hneg1, h4pow]
    have h16k_ne : (16 : ZMod p) ^ k ≠ 0 := pow_ne_zero k h16_ne
    calc (1 * (16 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 *
            (m.centralBinom : ZMod p) ^ 2) * (((16 : ZMod p) ^ m)⁻¹ * ((16 : ZMod p) ^ k)⁻¹)
        = ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 *
            ((m.centralBinom : ZMod p) ^ 2 * ((16 : ZMod p) ^ m)⁻¹) *
            ((16 : ZMod p) ^ k * ((16 : ZMod p) ^ k)⁻¹) := by ring
      _ = ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 *
            ((m.centralBinom : ZMod p) ^ 2 * ((16 : ZMod p) ^ m)⁻¹) := by
            rw [mul_inv_cancel₀ h16k_ne, mul_one]
  · have h2k_ge : p ≤ 2 * k := by
      have := hp.eq_two_or_odd
      omega
    have h2n_eq' : 2 * n = p * (2 * m + 1) + (2 * k - p) := by
      have hmul : p * (2 * m + 1) = p * (2 * m) + p := by ring
      omega
    have h2n_mod : (2 * n) % p = 2 * k - p := by
      rw [h2n_eq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h2n_mod, Nat.choose_eq_zero_of_lt (by omega : 2 * k - p < k)] at hlucas
    simp only [Nat.cast_zero, zero_mul] at hlucas
    unfold coeffF
    rw [hlucas]
    simp
