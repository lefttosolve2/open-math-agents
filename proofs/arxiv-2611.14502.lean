import OMAStatements.S_arxiv_2611_14502
import Mathlib

/-!
Proposition 6.2 of arXiv:2611.14502: `F(λ) = H_p(λ) F(λ^p)` over `ZMod p`, where
`F = ∑ a_n λ^n` with `a_n = C(2n, n)² / 16^n` and `H_p = ∑_{k ≤ r} C(r, k)² λ^k`, `r = (p - 1) / 2`.

Comparing coefficients of `λ^n` with `n = p m + k`, `k < p`, the claim is
`a_n = C(r, k)² a_m` (`coeff_congr`). By Lucas' theorem `C(2n, n) = C(2n mod p, k) C(2n div p, m)`.
If `2k < p` this is `C(2k, k) C(2m, m)`, and `C(2k, k) = (-4)^k C(r, k)` in `ZMod p`
(`centralBinom_eq`, by induction on `k`, using `2r = -1`); moreover `16^n = 16^m 16^k` since
`16^p = 16`. If `2k ≥ p` then `2n mod p = 2k - p < k`, so both sides vanish.
-/

namespace AX261114502

open OMA.S_arxiv_2611_14502

/-- `C(2k, k) = (-4)^k C(r, k)` in `ZMod p`, where `p = 2r + 1` and `k ≤ r`. -/
theorem centralBinom_eq (p r : ℕ) [Fact p.Prime] (hp : p = 2 * r + 1) :
    ∀ k : ℕ, k ≤ r →
      ((k.centralBinom : ℕ) : ZMod p) = (-4) ^ k * ((r.choose k : ℕ) : ZMod p) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hk1 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have h1 := Nat.le_of_dvd (by omega) h0
      omega
    have h1 : ((k + 1 : ℕ) : ZMod p) * (((k + 1).centralBinom : ℕ) : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * ((k.centralBinom : ℕ) : ZMod p) := by
      have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.succ_mul_centralBinom_succ k)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
      simp only [Nat.cast_add, Nat.cast_one]
      exact h
    have h2 : ((r.choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        ((r.choose k : ℕ) : ZMod p) * ((r : ZMod p) - (k : ZMod p)) := by
      have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq r k)
      simp only [Nat.cast_mul] at h
      rw [h, Nat.cast_sub (by omega)]
    have hr : (2 : ZMod p) * (r : ZMod p) = -1 := by
      have h : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
      push_cast at h
      linear_combination h
    apply mul_left_cancel₀ hk1
    rw [h1, ih']
    have h3 : ((k + 1 : ℕ) : ZMod p) * ((-4) ^ (k + 1) * ((r.choose (k + 1) : ℕ) : ZMod p)) =
        (-4) ^ (k + 1) * (((r.choose k : ℕ) : ZMod p) * ((r : ZMod p) - (k : ZMod p))) := by
      rw [← h2]; ring
    rw [h3]
    linear_combination ((2 : ZMod p) * (-4) ^ k * ((r.choose k : ℕ) : ZMod p)) * hr

/-- The coefficient congruence behind `F(λ) = H_p(λ) F(λ^p)`. -/
theorem coeff_congr (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) :
    coeffF p n = ((((p - 1) / 2).choose (n % p) : ℕ) : ZMod p) ^ 2 * coeffF p (n / p) := by
  have hprime : p.Prime := Fact.out
  have hp0 : 0 < p := hprime.pos
  obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := by
    have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
    exact ⟨p / 2, by omega⟩
  have hr' : (p - 1) / 2 = r := by omega
  rw [hr']
  obtain ⟨m, k, hkp, rfl⟩ : ∃ m k, k < p ∧ n = p * m + k :=
    ⟨n / p, n % p, Nat.mod_lt _ hp0, (Nat.div_add_mod n p).symm⟩
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkp, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkp, add_zero]
  unfold coeffF
  have hluc : (((p * m + k).centralBinom : ℕ) : ZMod p) =
      (((2 * (p * m + k) % p).choose k : ℕ) : ZMod p) *
        (((2 * (p * m + k) / p).choose m : ℕ) : ZMod p) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * (p * m + k))
        (k := p * m + k) (p := p))
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkp, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkp,
      add_zero] at h
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa only [Nat.cast_mul] using h
  have h16 : (16 : ZMod p) ^ (p * m + k) = (16 : ZMod p) ^ m * (16 : ZMod p) ^ k := by
    rw [pow_add, pow_mul, ZMod.pow_card]
  have h16ne : (16 : ZMod p) ≠ 0 := by
    have h : (16 : ZMod p) = ((16 : ℕ) : ZMod p) := by norm_num
    rw [h, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h2 : p ∣ 2 := hprime.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by norm_num; exact hdvd)
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega
  have h2n : 2 * (p * m + k) = p * (2 * m) + 2 * k := by ring
  by_cases hk2 : 2 * k < p
  · have hkr : k ≤ r := by omega
    have hmod : 2 * (p * m + k) % p = 2 * k := by
      rw [h2n, Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
    have hdiv : 2 * (p * m + k) / p = 2 * m := by
      rw [h2n, Nat.mul_add_div hp0, Nat.div_eq_of_lt hk2, add_zero]
    have hc := centralBinom_eq p r hr k hkr
    rw [hluc, hmod, hdiv, h16, ← Nat.centralBinom_eq_two_mul_choose k,
      ← Nat.centralBinom_eq_two_mul_choose m, hc]
    have h16k : (16 : ZMod p) ^ k ≠ 0 := pow_ne_zero _ h16ne
    have h16m : (16 : ZMod p) ^ m ≠ 0 := pow_ne_zero _ h16ne
    have h4 : ((-4 : ZMod p) ^ k) ^ 2 = 16 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_inv]
    field_simp
    rw [h4]
    ring
  · have hkr : r < k := by omega
    have h2n' : 2 * (p * m + k) = p * (2 * m + 1) + (2 * k - p) := by
      have h5 : p * (2 * m + 1) + (2 * k - p) = p * (2 * m) + (p + (2 * k - p)) := by ring
      rw [h5, h2n]
      congr 1
      omega
    have hmod : 2 * (p * m + k) % p = 2 * k - p := by
      rw [h2n', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hzero : (2 * (p * m + k) % p).choose k = 0 := by
      rw [hmod]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hluc, hzero, Nat.choose_eq_zero_of_lt hkr]
    simp

theorem coeff_H (p i : ℕ) :
    (H p).coeff i = ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 := by
  unfold H
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem main_eq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    F p = (H p : PowerSeries (ZMod p)) * Fpow p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  ext n
  rw [PowerSeries.coeff_mul]
  have hL : PowerSeries.coeff n (F p) = coeffF p n := by
    unfold F
    rw [PowerSeries.coeff_mk]
  rw [hL, Finset.sum_eq_single (n % p, p * (n / p))]
  · rw [Polynomial.coeff_coe, coeff_H]
    unfold Fpow
    rw [PowerSeries.coeff_mk, if_pos (dvd_mul_right p (n / p)), Nat.mul_div_cancel_left _ hp0]
    exact coeff_congr p hp5 n
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij
    rw [Polynomial.coeff_coe, coeff_H]
    unfold Fpow
    rw [PowerSeries.coeff_mk]
    split_ifs with hdvd
    · obtain ⟨m', rfl⟩ := hdvd
      have hi : (p - 1) / 2 < i := by
        by_contra hle
        apply hne
        have hip : i < p := by omega
        have h1 : n % p = i := by
          rw [← hij, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
        have h2 : n / p = m' := by
          rw [← hij, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hip, zero_add]
        rw [h1, h2]
      rw [Nat.choose_eq_zero_of_lt hi]
      simp
    · simp
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.mod_add_div n p)) hnot

end AX261114502

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hp hp5
  exact AX261114502.main_eq p hp hp5
