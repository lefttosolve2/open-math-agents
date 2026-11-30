import OMAReductions.R_oeis_a049997_R1

-- Credit: @YevhenDiachenko0
-- Proof of oeis-a049997.R1.H1: for 0 < d < n with d | n, fib n / fib d = y^2 implies n <= 12.

open Nat (fib)

namespace OMA.Proof_oeis_a049997_R1_H1

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

private lemma lucas_zero : lucas 0 = 2 := rfl
private lemma lucas_one : lucas 1 = 1 := rfl
private lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

private lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [lucas_add_two]
      have h1 := ih (m + 1) (by omega)
      omega

private lemma lucas_eq_fib_add_two_mul (n : ℕ) :
    lucas (n + 1) = fib (n + 1) + 2 * fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hl : lucas (m + 2 + 1) = lucas (m + 1 + 1) + lucas (m + 1) := rfl
      have hf1 : fib (m + 2 + 1) = fib (m + 1 + 1) + fib (m + 1) := by
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two,
          show m + 1 + 1 = m + 2 by omega]
        omega
      have hf0 : fib (m + 2) = fib (m + 1) + fib m := by
        rw [Nat.fib_add_two]; omega
      omega

private lemma lucas_eq_fib_succ_add_fib (n : ℕ) :
    lucas (n + 1) = fib (n + 2) + fib n := by
  rw [lucas_eq_fib_add_two_mul, Nat.fib_add_two]
  omega

private lemma fib_add_sub_lucas : ∀ v u : ℕ, v ≤ u →
    (fib (u + v) : ℤ) + (-1 : ℤ) ^ v * (fib (u - v) : ℤ) = (fib u : ℤ) * (lucas v : ℤ) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro u hvu
    match v with
    | 0 =>
      simp [lucas_zero]
      ring
    | 1 =>
      rcases u with _ | m
      · omega
      · simp only [pow_one, neg_mul, one_mul, lucas_one, Nat.cast_one, mul_one]
        have h : fib (m + 1 + 1) = fib (m + 1) + fib m := by
          rw [show m + 1 + 1 = m + 2 by omega, Nat.fib_add_two]
          omega
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        omega
    | k + 2 =>
      have h1 := ih (k + 1) (by omega) u (by omega)
      have h0 := ih k (by omega) u (by omega)
      have hf1 : (fib (u + (k + 2)) : ℤ) = (fib (u + (k + 1)) : ℤ) + (fib (u + k) : ℤ) := by
        have : fib (u + (k + 2)) = fib (u + (k + 1)) + fib (u + k) := by
          rw [show u + (k + 2) = (u + k) + 2 by omega, Nat.fib_add_two,
            show u + (k + 1) = (u + k) + 1 by omega]
          omega
        exact_mod_cast this
      have hf2 : (fib (u - k) : ℤ) = (fib (u - (k + 1)) : ℤ) + (fib (u - (k + 2)) : ℤ) := by
        have : fib (u - k) = fib (u - (k + 1)) + fib (u - (k + 2)) := by
          rw [show u - k = (u - (k + 2)) + 2 by omega, Nat.fib_add_two,
            show u - (k + 1) = (u - (k + 2)) + 1 by omega]
          omega
        exact_mod_cast this
      have hl : (lucas (k + 2) : ℤ) = (lucas (k + 1) : ℤ) + (lucas k : ℤ) := by
        exact_mod_cast lucas_add_two k
      have hp1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      have hp2 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
      rw [hp1] at h1
      rw [hp2]
      linear_combination h1 + h0 + hf1 - (-1 : ℤ) ^ k * hf2 - (fib u : ℤ) * hl

private lemma fib_sub_add_lucas : ∀ v u : ℕ, v ≤ u →
    (fib (u + v) : ℤ) - (-1 : ℤ) ^ v * (fib (u - v) : ℤ) = (fib v : ℤ) * (lucas u : ℤ) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro u hvu
    match v with
    | 0 => simp
    | 1 =>
      rcases u with _ | m
      · omega
      · simp only [pow_one, neg_mul, one_mul, sub_neg_eq_add, Nat.fib_one, Nat.cast_one, one_mul]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, show m + 1 + 1 = m + 2 by omega]
        exact_mod_cast (lucas_eq_fib_succ_add_fib m).symm
    | k + 2 =>
      have h1 := ih (k + 1) (by omega) u (by omega)
      have h0 := ih k (by omega) u (by omega)
      have hf1 : (fib (u + (k + 2)) : ℤ) = (fib (u + (k + 1)) : ℤ) + (fib (u + k) : ℤ) := by
        have : fib (u + (k + 2)) = fib (u + (k + 1)) + fib (u + k) := by
          rw [show u + (k + 2) = (u + k) + 2 by omega, Nat.fib_add_two,
            show u + (k + 1) = (u + k) + 1 by omega]
          omega
        exact_mod_cast this
      have hf2 : (fib (u - k) : ℤ) = (fib (u - (k + 1)) : ℤ) + (fib (u - (k + 2)) : ℤ) := by
        have : fib (u - k) = fib (u - (k + 1)) + fib (u - (k + 2)) := by
          rw [show u - k = (u - (k + 2)) + 2 by omega, Nat.fib_add_two,
            show u - (k + 1) = (u - (k + 2)) + 1 by omega]
          omega
        exact_mod_cast this
      have hfk : (fib (k + 2) : ℤ) = (fib (k + 1) : ℤ) + (fib k : ℤ) := by
        have : fib (k + 2) = fib (k + 1) + fib k := by rw [Nat.fib_add_two]; omega
        exact_mod_cast this
      have hp1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      have hp2 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
      rw [hp1] at h1
      rw [hp2]
      linear_combination h1 + h0 + hf1 + (-1 : ℤ) ^ k * hf2 - (lucas u : ℤ) * hfk

private lemma lucas_add_sub_lucas : ∀ v u : ℕ, v ≤ u →
    (lucas (u + v) : ℤ) + (-1 : ℤ) ^ v * (lucas (u - v) : ℤ) = (lucas u : ℤ) * (lucas v : ℤ) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro u hvu
    match v with
    | 0 =>
      simp [lucas_zero]
      ring
    | 1 =>
      rcases u with _ | m
      · omega
      · simp only [pow_one, neg_mul, one_mul, lucas_one, Nat.cast_one, mul_one]
        have h : lucas (m + 1 + 1) = lucas (m + 1) + lucas m := rfl
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        omega
    | k + 2 =>
      have h1 := ih (k + 1) (by omega) u (by omega)
      have h0 := ih k (by omega) u (by omega)
      have hl1 : (lucas (u + (k + 2)) : ℤ) = (lucas (u + (k + 1)) : ℤ) + (lucas (u + k) : ℤ) := by
        have : lucas (u + (k + 2)) = lucas (u + (k + 1)) + lucas (u + k) := by
          rw [show u + (k + 2) = (u + k) + 2 by omega, lucas_add_two,
            show u + (k + 1) = (u + k) + 1 by omega]
        exact_mod_cast this
      have hl2 : (lucas (u - k) : ℤ) = (lucas (u - (k + 1)) : ℤ) + (lucas (u - (k + 2)) : ℤ) := by
        have : lucas (u - k) = lucas (u - (k + 1)) + lucas (u - (k + 2)) := by
          rw [show u - k = (u - (k + 2)) + 2 by omega, lucas_add_two,
            show u - (k + 1) = (u - (k + 2)) + 1 by omega]
        exact_mod_cast this
      have hlk : (lucas (k + 2) : ℤ) = (lucas (k + 1) : ℤ) + (lucas k : ℤ) := by
        exact_mod_cast lucas_add_two k
      have hp1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      have hp2 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
      rw [hp1] at h1
      rw [hp2]
      linear_combination h1 + h0 + hl1 - (-1 : ℤ) ^ k * hl2 - (lucas u : ℤ) * hlk

private lemma fib_two_mul (m : ℕ) : fib (2 * m) = fib m * lucas m := by
  have h := fib_add_sub_lucas m m le_rfl
  rw [show m + m = 2 * m by omega, Nat.sub_self, Nat.fib_zero] at h
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact_mod_cast h

private lemma lucas_two_mul_even (m : ℕ) (hm : Even m) :
    lucas (2 * m) + 2 = lucas m ^ 2 := by
  have h := lucas_add_sub_lucas m m le_rfl
  rw [show m + m = 2 * m by omega, Nat.sub_self, lucas_zero, hm.neg_one_pow, one_mul, ← sq] at h
  exact_mod_cast h

private lemma fib_shift_even (a k : ℕ) (hk : Even k) :
    fib (a + 2 * k) + fib a = fib (a + k) * lucas k := by
  have h := fib_add_sub_lucas k (a + k) (by omega)
  rw [show a + k + k = a + 2 * k by omega, Nat.add_sub_cancel, hk.neg_one_pow, one_mul] at h
  exact_mod_cast h

private lemma lucas_shift_even (a k : ℕ) (hk : Even k) :
    lucas (a + 2 * k) + lucas a = lucas (a + k) * lucas k := by
  have h := lucas_add_sub_lucas k (a + k) (by omega)
  rw [show a + k + k = a + 2 * k by omega, Nat.add_sub_cancel, hk.neg_one_pow, one_mul] at h
  exact_mod_cast h

private lemma lucas_dvd_lucas_mul_odd (k : ℕ) (hk : Even k) :
    ∀ m : ℕ, lucas k ∣ lucas (k * (2 * m + 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h := lucas_shift_even (k * (2 * m + 1)) k hk
    rw [show k * (2 * m + 1) + 2 * k = k * (2 * (m + 1) + 1) by ring] at h
    have hdvd : lucas k ∣ lucas (k * (2 * (m + 1) + 1)) + lucas (k * (2 * m + 1)) :=
      ⟨lucas (k * (2 * m + 1) + k), by rw [h, mul_comm]⟩
    exact (Nat.dvd_add_left ih).mp hdvd

private lemma lucas_pow_two_mod_four (j : ℕ) (hj : 1 ≤ j) :
    lucas (2 ^ j) % 4 = 3 := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ m =>
      have hih := ih (by omega)
      have hev : Even (2 ^ (m + 1)) := even_two.pow_of_ne_zero (by omega)
      have h2 := lucas_two_mul_even (2 ^ (m + 1)) hev
      rw [show 2 * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) by ring] at h2
      have hsq : lucas (2 ^ (m + 1)) ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod, hih]
      omega

private lemma lucas_pow_two_not_dvd_three (j : ℕ) (hj : 2 ≤ j) :
    ¬ 3 ∣ lucas (2 ^ j) := by
  have hmod : lucas (2 ^ j) % 3 ≠ 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero => decide
        | succ r =>
          have hih := ih (by omega)
          have hev : Even (2 ^ (r + 1 + 1)) := even_two.pow_of_ne_zero (by omega)
          have h2 := lucas_two_mul_even (2 ^ (r + 1 + 1)) hev
          rw [show 2 * 2 ^ (r + 1 + 1) = 2 ^ (r + 1 + 1 + 1) by ring] at h2
          have hsq : lucas (2 ^ (r + 1 + 1)) ^ 2 % 3 = 1 := by
            rw [Nat.pow_mod]
            have : lucas (2 ^ (r + 1 + 1)) % 3 = 1 ∨ lucas (2 ^ (r + 1 + 1)) % 3 = 2 := by omega
            rcases this with h | h <;> rw [h]
          omega
  omega

private lemma exists_prime_mod_four_eq_three {M : ℕ} (hM : M % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 4 = 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hM1 : M ≠ 1 := by omega
    let p := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpM : p ∣ M := Nat.minFac_dvd M
    have hp_odd : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ p := by omega
      have h2M : 2 ∣ M := h2.trans hpM
      omega
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hpM, hp3⟩
    · have hp1 : p % 4 = 1 := by omega
      obtain ⟨q, hq⟩ := hpM
      have hq_lt : q < M := by
        have hp2 : 2 ≤ p := hp.two_le
        have hMpos : 0 < M := by omega
        nlinarith
      have hq3 : q % 4 = 3 := by
        have hmul : (p * q) % 4 = 3 := hq ▸ hM
        rw [Nat.mul_mod, hp1] at hmul
        omega
      obtain ⟨r, hrp, hrq, hr3⟩ := ih q hq_lt hq3
      exact ⟨r, hrp, hrq.trans ⟨p, by rw [hq, mul_comm]⟩, hr3⟩

private lemma not_dvd_sq_add_sq_of_mod_four_eq_three {M u c : ℕ}
    (hM : M % 4 = 3) (hcop : c.Coprime M) (hdvd : M ∣ u ^ 2 + c ^ 2) : False := by
  obtain ⟨p, hp, hpM, hp3⟩ := exists_prime_mod_four_eq_three hM
  have : Fact p.Prime := ⟨hp⟩
  have hpc : ¬ p ∣ c := by
    intro h
    have h1 := Nat.dvd_gcd h hpM
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h
    exact hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
  have hsum : ((u ^ 2 + c ^ 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (hpM.trans hdvd)
  push_cast at hsum
  have hsq : ((u : ZMod p) * (c : ZMod p)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, inv_pow]
    have hsqc : (c : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    have hu2 : (u : ZMod p) ^ 2 = -((c : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsum
    rw [hu2, neg_mul, mul_inv_cancel₀ hsqc]
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨_, by rw [← sq, hsq]⟩
  exact hne hp3

private lemma gcd_fib_lucas_dvd_two (m : ℕ) : (fib m).gcd (lucas m) ∣ 2 := by
  cases m with
  | zero => decide
  | succ n =>
    rw [lucas_eq_fib_add_two_mul, add_comm (fib (n + 1)), Nat.gcd_add_self_right]
    have hcop : (fib n).Coprime (fib (n + 1)) := Nat.fib_coprime_fib_succ n
    rw [hcop.gcd_mul_right_cancel_right]
    exact Nat.gcd_dvd_right _ _

private lemma factor_two_pow {n : ℕ} (hn : 0 < n) :
    ∃ e r : ℕ, n = 2 ^ e * (2 * r + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨0, n / 2, by omega⟩
    · obtain ⟨e, r, her⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨e + 1, r, by rw [pow_succ', mul_assoc, ← her]; omega⟩

private lemma lucas_mod_four_period (m : ℕ) : lucas (m + 6) % 4 = lucas m % 4 := by
  have h2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
  have h3 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
  have h4 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := rfl
  have h5 : lucas (m + 5) = lucas (m + 4) + lucas (m + 3) := rfl
  have h6 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := rfl
  omega

private lemma lucas_mod_eight_period (m : ℕ) : lucas (m + 12) % 8 = lucas m % 8 := by
  have h2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
  have h3 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
  have h4 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := rfl
  have h5 : lucas (m + 5) = lucas (m + 4) + lucas (m + 3) := rfl
  have h6 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := rfl
  have h7 : lucas (m + 7) = lucas (m + 6) + lucas (m + 5) := rfl
  have h8 : lucas (m + 8) = lucas (m + 7) + lucas (m + 6) := rfl
  have h9 : lucas (m + 9) = lucas (m + 8) + lucas (m + 7) := rfl
  have h10 : lucas (m + 10) = lucas (m + 9) + lucas (m + 8) := rfl
  have h11 : lucas (m + 11) = lucas (m + 10) + lucas (m + 9) := rfl
  have h12 : lucas (m + 12) = lucas (m + 11) + lucas (m + 10) := rfl
  omega

private lemma lucas_even_not_sq (m u : ℕ) (hm : Even m) (h : lucas m = u ^ 2) : False := by
  have hmod_all : ∀ k : ℕ, lucas k % 4 = lucas (k % 6) % 4 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases h6 : k < 6
      · rw [Nat.mod_eq_of_lt h6]
      · have h1 := lucas_mod_four_period (k - 6)
        rw [show k - 6 + 6 = k by omega] at h1
        rw [h1, ih (k - 6) (by omega), show (k - 6) % 6 = k % 6 by omega]
  have hmod := hmod_all m
  have hsq : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
    have : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases this with r | r | r | r <;> simp [Nat.pow_mod, r]
  have hm6 : m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by
    obtain ⟨t, rfl⟩ := hm
    omega
  rw [h] at hmod
  rcases hm6 with h0 | h2 | h4
  · rw [h0] at hmod; change u ^ 2 % 4 = 2 % 4 at hmod; omega
  · rw [h2] at hmod; change u ^ 2 % 4 = 3 % 4 at hmod; omega
  · rw [h4] at hmod; change u ^ 2 % 4 = 7 % 4 at hmod; omega

private lemma lucas_eq_sq_imp {m u : ℕ} (h : lucas m = u ^ 2) : m = 1 ∨ m = 3 := by
  by_cases hm_ev : Even m
  · exact (lucas_even_not_sq m u hm_ev h).elim
  · by_cases h1 : m % 4 = 1
    · by_cases hm1 : m = 1
      · exact Or.inl hm1
      · obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < m - 1 by omega)
        have he2 : 2 ≤ e := by
          by_contra he
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl <;> simp at her <;> omega
        let k := 2 ^ (e - 1)
        have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
        have hkr_ev : Even (k * (2 * r + 1)) := hk_ev.mul_right _
        have hm_eq : m = 1 + 2 * (k * (2 * r + 1)) := by
          have hpow : 2 * k = 2 ^ e := by
            dsimp [k]; rw [← pow_succ', show e - 1 + 1 = e by omega]
          have hmul : 2 * (k * (2 * r + 1)) = 2 ^ e * (2 * r + 1) := by
            rw [← mul_assoc, hpow]
          omega
        have hshift := lucas_shift_even 1 (k * (2 * r + 1)) hkr_ev
        rw [← hm_eq, lucas_one, h] at hshift
        have hdvd1 : lucas (k * (2 * r + 1)) ∣ u ^ 2 + 1 ^ 2 :=
          ⟨lucas (1 + k * (2 * r + 1)), by simpa [mul_comm] using hshift⟩
        have hdvd2 : lucas k ∣ u ^ 2 + 1 ^ 2 :=
          (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
        have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
        exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 (Nat.coprime_one_left _) hdvd2).elim
    · have h3 : m % 4 = 3 := by
        rw [Nat.not_even_iff_odd] at hm_ev
        obtain ⟨t, rfl⟩ := hm_ev
        omega
      by_cases hm3 : m = 3
      · exact Or.inr hm3
      · obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < m - 3 by omega)
        have he2 : 2 ≤ e := by
          by_contra he
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl <;> simp at her <;> omega
        let k := 2 ^ (e - 1)
        have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
        have hkr_ev : Even (k * (2 * r + 1)) := hk_ev.mul_right _
        have hm_eq : m = 3 + 2 * (k * (2 * r + 1)) := by
          have hpow : 2 * k = 2 ^ e := by
            dsimp [k]; rw [← pow_succ', show e - 1 + 1 = e by omega]
          have hmul : 2 * (k * (2 * r + 1)) = 2 ^ e * (2 * r + 1) := by
            rw [← mul_assoc, hpow]
          omega
        have hshift := lucas_shift_even 3 (k * (2 * r + 1)) hkr_ev
        rw [← hm_eq, h] at hshift
        have hl3 : lucas 3 = 2 ^ 2 := by decide
        rw [hl3] at hshift
        have hdvd1 : lucas (k * (2 * r + 1)) ∣ u ^ 2 + 2 ^ 2 :=
          ⟨lucas (3 + k * (2 * r + 1)), by simpa [mul_comm] using hshift⟩
        have hdvd2 : lucas k ∣ u ^ 2 + 2 ^ 2 :=
          (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
        have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
        have hcop2 : (2 : ℕ).Coprime (lucas k) := by
          rw [Nat.coprime_two_left]
          exact Nat.odd_iff.mpr (by omega)
        exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 hcop2 hdvd2).elim

private lemma lucas_eq_two_mul_sq_imp {m u : ℕ} (h : lucas m = 2 * u ^ 2) : m = 0 ∨ m = 6 := by
  have h6 : m % 6 = 0 := by
    have hmod_all : ∀ k : ℕ, lucas k % 8 = lucas (k % 12) % 8 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases h12 : k < 12
        · rw [Nat.mod_eq_of_lt h12]
        · have h1 := lucas_mod_eight_period (k - 12)
          rw [show k - 12 + 12 = k by omega] at h1
          rw [h1, ih (k - 12) (by omega), show (k - 12) % 12 = k % 12 by omega]
    have hmod := hmod_all m
    have h2sq : (2 * u ^ 2) % 8 = 0 ∨ (2 * u ^ 2) % 8 = 2 := by
      have htab : ∀ x : Fin 8, (2 * x.val ^ 2) % 8 = 0 ∨ (2 * x.val ^ 2) % 8 = 2 := by decide
      have hx := htab ⟨u % 8, Nat.mod_lt _ (by decide)⟩
      simpa [Nat.mul_mod, Nat.pow_mod] using hx
    rw [h] at hmod
    have hcheck : ∀ r : Fin 12, (lucas r.val % 8 = 0 ∨ lucas r.val % 8 = 2) → r.val % 6 = 0 := by
      decide
    have hr := hcheck ⟨m % 12, Nat.mod_lt _ (by decide)⟩ (by simpa [← hmod] using h2sq)
    dsimp only at hr
    omega
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · by_cases hm6 : m = 6
    · exact Or.inr hm6
    · by_cases h12 : m % 12 = 0
      · obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < m by omega)
        have he2 : 2 ≤ e := by
          by_contra he
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl <;> simp at her <;> omega
        let k := 2 ^ (e - 1)
        have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
        have hkr_ev : Even (k * (2 * r + 1)) := hk_ev.mul_right _
        have hm_eq : m = 0 + 2 * (k * (2 * r + 1)) := by
          have hpow : 2 * k = 2 ^ e := by
            dsimp [k]; rw [← pow_succ', show e - 1 + 1 = e by omega]
          have hmul : 2 * (k * (2 * r + 1)) = 2 ^ e * (2 * r + 1) := by
            rw [← mul_assoc, hpow]
          omega
        have hshift := lucas_shift_even 0 (k * (2 * r + 1)) hkr_ev
        rw [← hm_eq, lucas_zero, h] at hshift
        have hdvd1 : lucas (k * (2 * r + 1)) ∣ 2 * (u ^ 2 + 1 ^ 2) :=
          ⟨lucas (0 + k * (2 * r + 1)), by rw [show 2 * (u ^ 2 + 1 ^ 2) = 2 * u ^ 2 + 2 by ring, hshift, mul_comm]⟩
        have hdvd2 : lucas k ∣ 2 * (u ^ 2 + 1 ^ 2) :=
          (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
        have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
        have hcop2 : (lucas k).Coprime 2 := by
          rw [Nat.coprime_two_right]
          exact Nat.odd_iff.mpr (by omega)
        have hdvd3 : lucas k ∣ u ^ 2 + 1 ^ 2 := hcop2.dvd_of_dvd_mul_left hdvd2
        exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 (Nat.coprime_one_left _) hdvd3).elim
      · have hm_ge : 18 ≤ m := by omega
        by_cases hsub8 : (m - 6) % 8 = 0
        · obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < m - 6 by omega)
          have he3 : 3 ≤ e := by
            by_contra he
            have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp at her <;> omega
          let k := 2 ^ (e - 1)
          have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
          have hkr_ev : Even (k * (2 * r + 1)) := hk_ev.mul_right _
          have hm_eq : m = 6 + 2 * (k * (2 * r + 1)) := by
            have hpow : 2 * k = 2 ^ e := by
              dsimp [k]; rw [← pow_succ', show e - 1 + 1 = e by omega]
            have hmul : 2 * (k * (2 * r + 1)) = 2 ^ e * (2 * r + 1) := by
              rw [← mul_assoc, hpow]
            omega
          have hshift := lucas_shift_even 6 (k * (2 * r + 1)) hkr_ev
          rw [← hm_eq, h] at hshift
          have hl6 : lucas 6 = 18 := by decide
          rw [hl6] at hshift
          have hdvd1 : lucas (k * (2 * r + 1)) ∣ 2 * (u ^ 2 + 3 ^ 2) :=
            ⟨lucas (6 + k * (2 * r + 1)), by rw [show 2 * (u ^ 2 + 3 ^ 2) = 2 * u ^ 2 + 18 by ring, hshift, mul_comm]⟩
          have hdvd2 : lucas k ∣ 2 * (u ^ 2 + 3 ^ 2) :=
            (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
          have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
          have hcop2 : (lucas k).Coprime 2 := by
            rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
          have hdvd3 : lucas k ∣ u ^ 2 + 3 ^ 2 := hcop2.dvd_of_dvd_mul_left hdvd2
          have hcop3 : (3 : ℕ).Coprime (lucas k) :=
            Nat.prime_three.coprime_iff_not_dvd.mpr (lucas_pow_two_not_dvd_three (e - 1) (by omega))
          exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 hcop3 hdvd3).elim
        · have hadd8 : (m + 6) % 8 = 0 := by omega
          obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < m + 6 by omega)
          have he3 : 3 ≤ e := by
            by_contra he
            have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp at her <;> omega
          let k := 2 ^ (e - 1)
          have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
          let u0 := k * (2 * r + 1)
          have hu0_eq : 2 * u0 = m + 6 := by
            dsimp [u0, k]
            have hpow : 2 * 2 ^ (e - 1) = 2 ^ e := by
              rw [← pow_succ', show e - 1 + 1 = e by omega]
            rw [← mul_assoc, hpow, ← her]
          have hu0_ge : 6 ≤ u0 := by omega
          have hv_ev : Even (u0 - 6) := by
            have hu0_ev : Even u0 := hk_ev.mul_right _
            obtain ⟨t, ht⟩ := hu0_ev
            exact ⟨t - 3, by omega⟩
          have hrefl := lucas_add_sub_lucas (u0 - 6) u0 (by omega)
          rw [show u0 + (u0 - 6) = m by omega, show u0 - (u0 - 6) = 6 by omega,
            hv_ev.neg_one_pow, one_mul] at hrefl
          have hreflN : lucas m + lucas 6 = lucas u0 * lucas (u0 - 6) := by exact_mod_cast hrefl
          have hl6 : lucas 6 = 18 := by decide
          rw [h, hl6] at hreflN
          have hdvd1 : lucas u0 ∣ 2 * (u ^ 2 + 3 ^ 2) :=
            ⟨lucas (u0 - 6), by rw [show 2 * (u ^ 2 + 3 ^ 2) = 2 * u ^ 2 + 18 by ring, hreflN]⟩
          have hdvd2 : lucas k ∣ 2 * (u ^ 2 + 3 ^ 2) :=
            (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
          have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
          have hcop2 : (lucas k).Coprime 2 := by
            rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
          have hdvd3 : lucas k ∣ u ^ 2 + 3 ^ 2 := hcop2.dvd_of_dvd_mul_left hdvd2
          have hcop3 : (3 : ℕ).Coprime (lucas k) :=
            Nat.prime_three.coprime_iff_not_dvd.mpr (lucas_pow_two_not_dvd_three (e - 1) (by omega))
          exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 hcop3 hdvd3).elim

private lemma coprime_fib_lucas_pow_two {d j : ℕ} (hj : 1 ≤ j)
    (hd : ¬ 2 ^ (j + 1) ∣ d) : (fib d).Coprime (lucas (2 ^ j)) := by
  let k := 2 ^ j
  have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four j hj
  have hLk_odd : Odd (lucas k) := Nat.odd_iff.mpr (by omega)
  have hgcd_idx : d.gcd (2 * k) ∣ k := by
    have hdvd_pow : d.gcd (2 ^ (j + 1)) ∣ 2 ^ (j + 1) := Nat.gcd_dvd_right _ _
    obtain ⟨i, hi, hval⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
    have hilt : i ≤ j := by
      by_contra h
      have hie : i = j + 1 := by omega
      rw [hie] at hval
      exact hd (hval ▸ Nat.gcd_dvd_left _ _)
    rw [show 2 * k = 2 ^ (j + 1) by dsimp [k]; ring, hval]
    exact Nat.pow_dvd_pow 2 hilt
  have hg1 : (fib d).gcd (lucas k) ∣ (fib d).gcd (fib (2 * k)) := by
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (Nat.gcd_dvd_right _ _).trans ⟨fib k, by rw [fib_two_mul, mul_comm]⟩
  rw [← Nat.fib_gcd] at hg1
  have hg2 : (fib d).gcd (lucas k) ∣ fib k := hg1.trans (Nat.fib_dvd _ _ hgcd_idx)
  have hg3 : (fib d).gcd (lucas k) ∣ (fib k).gcd (lucas k) :=
    Nat.dvd_gcd hg2 (Nat.gcd_dvd_right _ _)
  have hg4 : (fib d).gcd (lucas k) ∣ 2 := hg3.trans (gcd_fib_lucas_dvd_two k)
  have hg_odd : Odd ((fib d).gcd (lucas k)) := hLk_odd.of_dvd_nat (Nat.gcd_dvd_right _ _)
  change (fib d).gcd (lucas k) = 1
  have : (fib d).gcd (lucas k) = 1 ∨ (fib d).gcd (lucas k) = 2 := by
    have hpos : 0 < (fib d).gcd (lucas k) := Nat.gcd_pos_of_pos_right _ (lucas_pos k)
    have hle := Nat.le_of_dvd (by decide) hg4
    omega
  rcases this with h | h
  · exact h
  · rw [h] at hg_odd; exact absurd hg_odd (by decide)

private lemma mul_eq_sq_of_gcd_dvd_two {a b y : ℕ} (hg : a.gcd b ∣ 2) (h : a * b = y ^ 2) :
    (∃ u, b = u ^ 2) ∨ (∃ u, b = 2 * u ^ 2) := by
  by_cases hg1 : a.gcd b = 1
  · left
    exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (Nat.coprime_comm.mp hg1))
      (by rw [mul_comm, h])
  · have hg2 : a.gcd b = 2 := by
      have hpos : 0 < a.gcd b := by
        by_contra h0
        have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp (by omega : a.gcd b = 0)).1
        have hb0 : b = 0 := (Nat.gcd_eq_zero_iff.mp (by omega : a.gcd b = 0)).2
        rw [ha0, hb0] at hg
        simp at hg
      have hle := Nat.le_of_dvd (by decide) hg
      omega
    obtain ⟨a', ha'⟩ := hg2 ▸ Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := hg2 ▸ Nat.gcd_dvd_right a b
    have hcop : a'.Coprime b' := by
      have hpos : 0 < a.gcd b := by omega
      have := Nat.coprime_div_gcd_div_gcd hpos
      rw [hg2, ha', hb', Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide)] at this
      exact this
    have hy2 : 2 ∣ y := by
      have h2sq : 2 ^ 2 ∣ y ^ 2 := ⟨a' * b', by rw [← h, ha', hb']; ring⟩
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2sq
    obtain ⟨y', rfl⟩ := hy2
    have hmul : a' * b' = y' ^ 2 := by
      have : 4 * (a' * b') = 4 * y' ^ 2 := by
        calc 4 * (a' * b') = (2 * a') * (2 * b') := by ring
        _ = a * b := by rw [← ha', ← hb']
        _ = (2 * y') ^ 2 := h
        _ = 4 * y' ^ 2 := by ring
      omega
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
      (by rw [mul_comm, hmul])
    exact Or.inr ⟨u, by rw [hb', hu]⟩

private lemma solve_H1 : OMA.R_oeis_a049997_R1.H1 := by
  intro d n y hd hlt hdn hsq
  obtain ⟨t, rfl⟩ := hdn
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hfn : fib (d * t) = fib d * y ^ 2 := by
    have hmul := Nat.mul_div_cancel' (Nat.fib_dvd d (d * t) (dvd_mul_right d t))
    rw [hsq] at hmul
    exact hmul.symm
  by_cases ht_ev : Even t
  · obtain ⟨s, hs⟩ := ht_ev
    let m := d * s
    have hdt : d * t = 2 * m := by dsimp [m]; rw [hs]; ring
    have hdm : d ∣ m := dvd_mul_right d s
    have hm_pos : 0 < m := by dsimp [m]; nlinarith
    have hfm_eq : fib d * (fib m / fib d) = fib m :=
      Nat.mul_div_cancel' (Nat.fib_dvd d m hdm)
    have hprod : (fib m / fib d) * lucas m = y ^ 2 := by
      have h1 : fib d * ((fib m / fib d) * lucas m) = fib d * y ^ 2 := by
        calc fib d * ((fib m / fib d) * lucas m)
            = (fib d * (fib m / fib d)) * lucas m := by ring
          _ = fib m * lucas m := by rw [hfm_eq]
          _ = fib (2 * m) := (fib_two_mul m).symm
          _ = fib (d * t) := by rw [hdt]
          _ = fib d * y ^ 2 := hfn
      exact Nat.mul_left_cancel (Nat.fib_pos.mpr hd) h1
    have hgcd : (fib m / fib d).gcd (lucas m) ∣ 2 := by
      have h1 : (fib m / fib d).gcd (lucas m) ∣ (fib m).gcd (lucas m) := by
        apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        exact (Nat.gcd_dvd_left _ _).trans ⟨fib d, by rw [mul_comm, hfm_eq]⟩
      exact h1.trans (gcd_fib_lucas_dvd_two m)
    rcases mul_eq_sq_of_gcd_dvd_two hgcd hprod with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases lucas_eq_sq_imp hu with hm1 | hm3 <;> omega
    · rcases lucas_eq_two_mul_sq_imp hu with hm0 | hm6 <;> omega
  · have ht_odd : t % 2 = 1 := by
      rw [Nat.not_even_iff_odd] at ht_ev
      obtain ⟨s, rfl⟩ := ht_ev
      omega
    have ht3 : 3 ≤ t := by omega
    by_cases h4 : (d * t - d) % 4 = 0
    · obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < d * t - d by omega)
      have he2 : 2 ≤ e := by
        by_contra he
        have : e = 0 ∨ e = 1 := by omega
        rcases this with rfl | rfl <;> simp at her <;> omega
      let k := 2 ^ (e - 1)
      have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
      have hkr_ev : Even (k * (2 * r + 1)) := hk_ev.mul_right _
      have hdt_eq : d * t = d + 2 * (k * (2 * r + 1)) := by
        have hpow : 2 * k = 2 ^ e := by
          dsimp [k]; rw [← pow_succ', show e - 1 + 1 = e by omega]
        have hmul : 2 * (k * (2 * r + 1)) = 2 ^ e * (2 * r + 1) := by
          rw [← mul_assoc, hpow]
        have hle : d ≤ d * t := Nat.le_mul_of_pos_right d (by omega)
        omega
      have hshift := fib_shift_even d (k * (2 * r + 1)) hkr_ev
      rw [← hdt_eq, hfn] at hshift
      have hdvd1 : lucas (k * (2 * r + 1)) ∣ fib d * (y ^ 2 + 1 ^ 2) :=
        ⟨fib (d + k * (2 * r + 1)), by
          rw [show fib d * (y ^ 2 + 1 ^ 2) = fib d * y ^ 2 + fib d by ring, hshift, mul_comm]⟩
      have hdvd2 : lucas k ∣ fib d * (y ^ 2 + 1 ^ 2) :=
        (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
      have hndvd : ¬ 2 ^ (e - 1 + 1) ∣ d := by
        rw [show e - 1 + 1 = e by omega]
        rintro ⟨q, hq⟩
        obtain ⟨s, hs⟩ : ∃ s, t - 1 = 2 * s := ⟨(t - 1) / 2, by omega⟩
        have hmul : d * t - d = 2 ^ e * (2 * (q * s)) := by
          have : d * t - d = d * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, hq, hs]; ring
        rw [her] at hmul
        have hcancel := Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) e) hmul
        omega
      have hcop := coprime_fib_lucas_pow_two (j := e - 1) (by omega) hndvd
      have hdvd3 : lucas k ∣ y ^ 2 + 1 ^ 2 := hcop.symm.dvd_of_dvd_mul_left hdvd2
      have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
      exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 (Nat.coprime_one_left _) hdvd3).elim
    · have hd_odd : d % 2 = 1 := by
        by_contra h
        have h1 : 2 ∣ d := by omega
        have h2 : 2 ∣ t - 1 := by omega
        obtain ⟨a, rfl⟩ := h1
        obtain ⟨b, hb⟩ := h2
        have : 2 * a * t - 2 * a = 4 * (a * b) := by
          have : 2 * a * t - 2 * a = 2 * a * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, hb]; ring
        omega
      have ht4 : t % 4 = 3 := by
        by_contra h
        have h1 : 4 ∣ t - 1 := by omega
        obtain ⟨b, hb⟩ := h1
        have : d * t - d = 4 * (d * b) := by
          have : d * t - d = d * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, hb]; ring
        omega
      have hsum4 : (d * t + d) % 4 = 0 := by
        have : d * t + d = d * (t + 1) := by ring
        rw [this, Nat.mul_mod]
        have : (t + 1) % 4 = 0 := by omega
        simp [this]
      obtain ⟨e, r, her⟩ := factor_two_pow (show 0 < d * t + d by nlinarith)
      have he2 : 2 ≤ e := by
        by_contra he
        have : e = 0 ∨ e = 1 := by omega
        rcases this with rfl | rfl <;> simp at her <;> omega
      let k := 2 ^ (e - 1)
      have hk_ev : Even k := even_two.pow_of_ne_zero (by omega)
      let u0 := k * (2 * r + 1)
      have hu0_eq : 2 * u0 = d * t + d := by
        dsimp [u0, k]
        have hpow : 2 * 2 ^ (e - 1) = 2 ^ e := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
        rw [← mul_assoc, hpow, ← her]
      have hu0_gt : d < u0 := by nlinarith
      have hv_odd : Odd (u0 - d) := by
        have hu0_ev : Even u0 := hk_ev.mul_right _
        obtain ⟨a, ha⟩ := hu0_ev
        exact ⟨a - d / 2 - 1, by omega⟩
      have hrefl := fib_sub_add_lucas (u0 - d) u0 (by omega)
      rw [show u0 + (u0 - d) = d * t by omega, show u0 - (u0 - d) = d by omega,
        hv_odd.neg_one_pow, neg_mul, one_mul, sub_neg_eq_add] at hrefl
      have hreflN : fib (d * t) + fib d = fib (u0 - d) * lucas u0 := by exact_mod_cast hrefl
      rw [hfn] at hreflN
      have hdvd1 : lucas u0 ∣ fib d * (y ^ 2 + 1 ^ 2) :=
        ⟨fib (u0 - d), by
          rw [show fib d * (y ^ 2 + 1 ^ 2) = fib d * y ^ 2 + fib d by ring, hreflN, mul_comm]⟩
      have hdvd2 : lucas k ∣ fib d * (y ^ 2 + 1 ^ 2) :=
        (lucas_dvd_lucas_mul_odd k hk_ev r).trans hdvd1
      have hndvd : ¬ 2 ^ (e - 1 + 1) ∣ d := by
        rintro ⟨q, hq⟩
        have h2d : 2 ∣ d := (dvd_pow_self 2 (by omega : e - 1 + 1 ≠ 0)).trans ⟨q, hq⟩
        omega
      have hcop := coprime_fib_lucas_pow_two (j := e - 1) (by omega) hndvd
      have hdvd3 : lucas k ∣ y ^ 2 + 1 ^ 2 := hcop.symm.dvd_of_dvd_mul_left hdvd2
      have hLk3 : lucas k % 4 = 3 := lucas_pow_two_mod_four (e - 1) (by omega)
      exact (not_dvd_sq_add_sq_of_mod_four_eq_three hLk3 (Nat.coprime_one_left _) hdvd3).elim

end OMA.Proof_oeis_a049997_R1_H1

theorem OMA.solution : OMA.R_oeis_a049997_R1.H1 := by
  exact OMA.Proof_oeis_a049997_R1_H1.solve_H1
