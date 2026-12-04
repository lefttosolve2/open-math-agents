import OMAStatements.S_arxiv_2611_14502
import Mathlib

namespace DwAux
open OMA.S_arxiv_2611_14502

theorem lucasZ (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) = ((n % p).choose (k % p) : ℕ) * ((n / p).choose (k / p) : ℕ) := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [← ZMod.natCast_eq_natCast_iff] at this
  push_cast at this
  exact this

theorem cb_zero (p : ℕ) [hp : Fact p.Prime] (a : ℕ) (h1 : p ≤ 2 * a) (h2 : a < p) :
    ((a.centralBinom : ℕ) : ZMod p) = 0 := by
  have ppos := hp.out.pos
  rw [Nat.centralBinom_eq_two_mul_choose, lucasZ]
  have e : 2 * a = (2 * a - p) + p * 1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * a - p < p),
    Nat.mod_eq_of_lt h2, Nat.choose_eq_zero_of_lt (by omega : 2 * a - p < a)]
  simp

theorem cb_lucas (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((n.centralBinom : ℕ) : ZMod p) =
      ((n % p).centralBinom : ℕ) * ((n / p).centralBinom : ℕ) := by
  have ppos := hp.out.pos
  set r := n % p with hr
  set q := n / p with hq
  have hrp : r < p := Nat.mod_lt _ ppos
  have hn : n = r + p * q := (Nat.mod_add_div n p).symm
  by_cases h : 2 * r < p
  · rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      Nat.centralBinom_eq_two_mul_choose, lucasZ]
    have e : 2 * n = 2 * r + p * (2 * q) := by rw [hn]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ ppos,
      Nat.div_eq_of_lt h, ← hr, ← hq]
    simp
  · rw [cb_zero p r (by omega) hrp, zero_mul, Nat.centralBinom_eq_two_mul_choose, lucasZ]
    have e : 2 * n = (2 * r - p) + p * (2 * q + 1) := by
      have h3 : p * (2 * q + 1) = 2 * (p * q) + p := by ring
      rw [h3]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * r - p < p), ← hr,
      Nat.choose_eq_zero_of_lt (by omega : 2 * r - p < r)]
    simp

theorem coeffF_mul (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    coeffF p n = coeffF p (n % p) * coeffF p (n / p) := by
  have hn : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
  have h16 : (16 : ZMod p) ^ n = 16 ^ (n % p) * 16 ^ (n / p) := by
    conv_lhs => rw [hn]
    rw [pow_add, pow_mul, ZMod.pow_card]
  unfold coeffF
  rw [cb_lucas p n, h16, mul_inv]
  ring

theorem two_m (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : 2 * ((p - 1) / 2) + 1 = p := by
  have hodd := hp.out.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hodd
  omega

theorem quarter (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ∀ k, k ≤ (p - 1) / 2 → (4 : ZMod p) ^ k * (((p - 1) / 2).choose k : ℕ) =
      (-1) ^ k * (k.centralBinom : ℕ) := by
  set m := (p - 1) / 2 with hm
  have hm2 := two_m p h5
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have h1 := Nat.choose_succ_right_eq m k
    have h2 := Nat.succ_mul_centralBinom_succ k
    have h1' := congrArg (fun x : ℕ => (x : ZMod p)) h1
    have h2' := congrArg (fun x : ℕ => (x : ZMod p)) h2
    push_cast [Nat.cast_sub (show k ≤ m by omega)] at h1' h2'
    have hp0 : 2 * (m : ZMod p) + 1 = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [hm2]; exact ZMod.natCast_self p
      exact_mod_cast this
    apply mul_right_cancel₀ hk0
    push_cast
    linear_combination (4 : ZMod p) ^ (k + 1) * h1' - (-1 : ZMod p) ^ (k + 1) * h2' +
      4 * ((m : ZMod p) - k) * IH + 2 * (-1 : ZMod p) ^ k * ((k.centralBinom : ℕ) : ZMod p) * hp0

theorem sixteen_ne (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : (16 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have : p ∣ 2 ^ 4 := by norm_num; exact h'
  have := Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow this)
  omega

theorem Hcoeff_eq (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (a : ℕ) (ha : a < p) :
    (H p).coeff a = coeffF p a := by
  unfold H
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  have hm2 := two_m p h5
  split_ifs with h
  · rw [Finset.mem_range] at h
    have q := quarter p h5 a (by omega)
    have q2 := congrArg (· ^ 2) q
    simp only [mul_pow, ← pow_mul] at q2
    rw [show (-1 : ZMod p) ^ (a * 2) = 1 by rw [mul_comm, pow_mul]; norm_num, one_mul] at q2
    unfold coeffF
    have h16 : (16 : ZMod p) ^ a ≠ 0 := pow_ne_zero _ (sixteen_ne p h5)
    rw [show (4 : ZMod p) ^ (a * 2) = 16 ^ a by rw [mul_comm, pow_mul]; norm_num] at q2
    rw [← q2, mul_comm ((16 : ZMod p) ^ a) _, mul_assoc, mul_inv_cancel₀ h16, mul_one]
  · rw [Finset.mem_range] at h
    unfold coeffF
    rw [cb_zero p a (by omega) ha]
    simp

theorem Hcoeff_big (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (a : ℕ) (ha : p ≤ a) :
    (H p).coeff a = 0 := by
  unfold H
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  have hm2 := two_m p h5
  rw [if_neg]
  rw [Finset.mem_range]; omega

end DwAux

open OMA.S_arxiv_2611_14502 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  have ppos := hp.pos
  ext n
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single_of_mem (n % p, p * (n / p))
    (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact Nat.mod_add_div n p)]
  · simp only [F, Fpow, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rw [if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ ppos,
      DwAux.Hcoeff_eq p h5 _ (Nat.mod_lt _ ppos)]
    exact DwAux.coeffF_mul p n
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only [Fpow, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    by_cases hb : p ∣ b
    · rw [if_pos hb]
      by_cases ha : a < p
      · exfalso
        obtain ⟨t, rfl⟩ := hb
        apply hne
        have h1 : n % p = a := by
          rw [← hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have h2 : n / p = t := by
          rw [← hab, Nat.add_mul_div_left _ _ ppos, Nat.div_eq_of_lt ha, zero_add]
        rw [h1, h2]
      · rw [DwAux.Hcoeff_big p h5 a (by omega), zero_mul]
    · rw [if_neg hb, mul_zero]
