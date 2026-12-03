import OMAStatements.S_arxiv_2611_14502

namespace OMA.X_arxiv_2611_14502
open OMA.S_arxiv_2611_14502

section
variable (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p)
include h5

theorem p_eq : p = 2 * ((p - 1) / 2) + 1 := by
  have := hp.out.eq_one_or_self_of_dvd 2
  rcases hp.out.eq_two_or_odd with h | h
  · omega
  · omega

theorem lucasCB (n : ℕ) :
    ((Nat.centralBinom n : ℕ) : ZMod p) =
      (if n % p ≤ (p - 1) / 2 then ((Nat.centralBinom (n % p) : ℕ) : ZMod p) else 0) *
        ((Nat.centralBinom (n / p) : ℕ) : ZMod p) := by
  have hpe := p_eq p h5
  have hpos : 0 < p := by omega
  have hl := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div (n := 2 * n) (k := n) (p := p))
  push_cast at hl
  rw [Nat.centralBinom_eq_two_mul_choose, hl]
  obtain ⟨a, m, ha, rfl⟩ : ∃ a m, a < p ∧ n = a + p * m :=
    ⟨n % p, n / p, Nat.mod_lt _ hpos, (Nat.mod_add_div n p).symm⟩
  have hmod : (a + p * m) % p = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + p * m) / p = m := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add]
  rw [hmod, hdiv]
  have e0 : 2 * (a + p * m) = 2 * a + p * (2 * m) := by ring
  split_ifs with h
  · have e1 : 2 * (a + p * m) % p = 2 * a := by
      rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have e2 : 2 * (a + p * m) / p = 2 * m := by
      rw [e0, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [e1, e2, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  · have e1 : 2 * (a + p * m) % p = 2 * a - p := by
      have : 2 * (a + p * m) = (2 * a - p) + p * (2 * m + 1) := by
        rw [e0, Nat.mul_add, mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem cbr (a : ℕ) (ha : a ≤ (p - 1) / 2) :
    ((Nat.centralBinom a : ℕ) : ZMod p) = (-4) ^ a * (((p - 1) / 2).choose a : ZMod p) := by
  have hpe := p_eq p h5
  have hp2 : 2 * (((p - 1) / 2 : ℕ) : ZMod p) + 1 = 0 := by
    have : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hpe]; exact ZMod.natCast_self p
    push_cast at this; exact this
  induction a with
  | zero => simp
  | succ a ih =>
    have ih := ih (by omega)
    have hne : ((a + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have e1 : ((a + 1 : ℕ) : ZMod p) * ((Nat.centralBinom (a + 1) : ℕ) : ZMod p) =
        2 * (2 * (a : ZMod p) + 1) * ((Nat.centralBinom a : ℕ) : ZMod p) := by
      have := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.succ_mul_centralBinom_succ a)
      push_cast at this ⊢; exact this
    have e2 : (((p - 1) / 2).choose (a + 1) : ZMod p) * ((a + 1 : ℕ) : ZMod p) =
        (((p - 1) / 2).choose a : ZMod p) * ((((p - 1) / 2 : ℕ) : ZMod p) - a) := by
      have := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq ((p - 1) / 2) a)
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : a ≤ (p - 1) / 2)] at this
      push_cast at this ⊢; exact this
    apply mul_left_cancel₀ hne
    rw [e1, ih]
    push_cast at e2 ⊢
    linear_combination (-((-4 : ZMod p) ^ (a + 1))) * e2 +
      (2 * (-4 : ZMod p) ^ a * (((p - 1) / 2).choose a : ZMod p)) * hp2

theorem lucasF (n : ℕ) :
    coeffF p n = ((((p - 1) / 2).choose (n % p) : ℕ) : ZMod p) ^ 2 * coeffF p (n / p) := by
  have hpos : 0 < p := by omega
  have h16 : (16 : ZMod p) ≠ 0 := by
    have : ((16 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h2 : p ∣ 2 ^ 4 := by norm_num; exact hd
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2)
      omega
    exact_mod_cast this
  unfold coeffF
  rw [lucasCB p h5 n]
  have hn : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
  have h16n : (16 : ZMod p) ^ n = 16 ^ (n % p) * 16 ^ (n / p) := by
    conv_lhs => rw [hn]
    rw [pow_add, pow_mul, ZMod.pow_card]
  rw [h16n]
  split_ifs with h
  · rw [cbr p h5 _ h]
    have e : ((-4 : ZMod p) ^ (n % p)) ^ 2 = 16 ^ (n % p) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : (16 : ZMod p) ^ (n % p) ≠ 0 := pow_ne_zero _ h16
    have h2 : (16 : ZMod p) ^ (n / p) ≠ 0 := pow_ne_zero _ h16
    rw [mul_pow, mul_pow, e]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end

end OMA.X_arxiv_2611_14502

open OMA.S_arxiv_2611_14502 OMA.X_arxiv_2611_14502 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hpr h5
  have : Fact p.Prime := ⟨hpr⟩
  have hpos : 0 < p := by omega
  have hpe := p_eq p h5
  have hH : (H p : PowerSeries (ZMod p)) = ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
      PowerSeries.C (((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2) * PowerSeries.X ^ k := by
    unfold H
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
  ext n
  rw [hH, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Fpow, F,
    PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single (n % p)]
  · have h1 : n % p ≤ n := Nat.mod_le n p
    have h2 : p ∣ n - n % p := Nat.dvd_sub_mod n
    have h3 : (n - n % p) / p = n / p := by
      have : n - n % p = p * (n / p) := by
        have := Nat.mod_add_div n p; omega
      rw [this, Nat.mul_div_cancel_left _ hpos]
    rw [if_pos h1, if_pos h2, h3]
    exact lucasF p h5 n
  · intro k hk hne
    rw [Finset.mem_range] at hk
    split_ifs with h1 h2
    · exfalso; apply hne
      obtain ⟨q, hq⟩ := h2
      have : n = k + p * q := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp
    · simp
  · intro hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
