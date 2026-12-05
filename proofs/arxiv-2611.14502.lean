import OMAStatements.S_arxiv_2611_14502
import Mathlib

namespace OMA.S_arxiv_2611_14502

open PowerSeries

/-- `C(r,s) * 4^s = (-1)^s * C(2s,s)` in `ZMod p` for `s ≤ r = (p-1)/2`. -/
theorem choose_half (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∀ s : ℕ, s ≤ (p - 1) / 2 →
      ((((p - 1) / 2).choose s : ℕ) : ZMod p) * 4 ^ s
        = (-1) ^ s * ((s.centralBinom : ℕ) : ZMod p) := by
  have hpr : p.Prime := Fact.out
  have hodd : 2 * ((p - 1) / 2) + 1 = p := by
    rcases Nat.even_or_odd p with he | ho
    · exfalso
      have := (Nat.Prime.even_iff hpr).mp he
      omega
    · obtain ⟨k, hk⟩ := ho
      omega
  have h2r : (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) = -1 := by
    have h0 : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by
      rw [hodd]; exact ZMod.natCast_self p
    push_cast at h0
    linear_combination h0
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih' := ih (by omega)
    have h1 : ((((p - 1) / 2).choose (s + 1) : ℕ) : ZMod p) * ((s : ZMod p) + 1)
        = ((((p - 1) / 2).choose s : ℕ) : ZMod p) * ((((p - 1) / 2 : ℕ) : ZMod p) - s) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq ((p - 1) / 2) s)
      push_cast [Nat.cast_sub (show s ≤ (p - 1) / 2 by omega)] at h
      exact h
    have h2 : ((s : ZMod p) + 1) * (((s + 1).centralBinom : ℕ) : ZMod p)
        = 2 * (2 * (s : ZMod p) + 1) * ((s.centralBinom : ℕ) : ZMod p) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ s)
      push_cast at h
      exact h
    have hne : ((s : ZMod p) + 1) ≠ 0 := by
      have h3 : ((s + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact_mod_cast h3
    apply mul_left_cancel₀ hne
    rw [pow_succ, pow_succ]
    linear_combination (4 * (4 : ZMod p) ^ s) * h1
      + (4 * ((((p - 1) / 2 : ℕ) : ZMod p) - s)) * ih'
      + (2 * (-1 : ZMod p) ^ s * ((s.centralBinom : ℕ) : ZMod p)) * h2r
      + (-1 : ZMod p) ^ s * h2

theorem sixteen_ne (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : (16 : ZMod p) ≠ 0 := by
  have hpr : p.Prime := Fact.out
  have h : ((16 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h2 : p ∣ 2 := hpr.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using hd)
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  exact_mod_cast h

theorem choose_half_sq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s : ℕ) (hs : s ≤ (p - 1) / 2) :
    ((s.centralBinom : ℕ) : ZMod p) ^ 2 * ((16 : ZMod p) ^ s)⁻¹
      = ((((p - 1) / 2).choose s : ℕ) : ZMod p) ^ 2 := by
  have h := choose_half p hp s hs
  have h16s : (16 : ZMod p) ^ s ≠ 0 := pow_ne_zero _ (sixteen_ne p hp)
  rw [mul_inv_eq_iff_eq_mul₀ h16s]
  have e16 : (16 : ZMod p) ^ s = (4 ^ s) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : ((-1 : ZMod p) ^ s) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e16, ← mul_pow, h, mul_pow, e1, one_mul]

theorem key (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (m s : ℕ) (hs : s < p) :
    coeffF p (p * m + s)
      = ((((p - 1) / 2).choose s : ℕ) : ZMod p) ^ 2 * coeffF p m := by
  have hpr : p.Prime := Fact.out
  have hpos : 0 < p := hpr.pos
  have L := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (p * m + s)) (k := p * m + s) (p := p)
  have hk1 : (p * m + s) % p = s := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hs
  have hk2 : (p * m + s) / p = m := by
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hs, add_zero]
  rw [hk1, hk2] at L
  unfold coeffF
  by_cases hsr : s ≤ (p - 1) / 2
  · have h2s : 2 * s < p := by omega
    have e : 2 * (p * m + s) = p * (2 * m) + 2 * s := by ring
    have hn1 : (2 * (p * m + s)) % p = 2 * s := by
      rw [e, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h2s
    have hn2 : (2 * (p * m + s)) / p = 2 * m := by
      rw [e, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2s, add_zero]
    rw [hn1, hn2, ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose,
      ← Nat.centralBinom_eq_two_mul_choose] at L
    have L' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr L
    push_cast at L'
    rw [L', ← choose_half_sq p hp s hsr]
    have e16 : (16 : ZMod p) ^ (p * m + s) = 16 ^ m * 16 ^ s := by
      rw [pow_add, pow_mul, ZMod.pow_card]
    rw [e16, mul_inv]
    ring
  · have e : 2 * (p * m + s) = p * (2 * m + 1) + (2 * s - p) := by
      have : p * (2 * m + 1) = 2 * (p * m) + p := by ring
      omega
    have hn1 : (2 * (p * m + s)) % p = 2 * s - p := by
      rw [e, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [hn1, Nat.choose_eq_zero_of_lt (show 2 * s - p < s by omega), zero_mul,
      ← Nat.centralBinom_eq_two_mul_choose] at L
    have L' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr L
    rw [L', Nat.choose_eq_zero_of_lt (show (p - 1) / 2 < s by omega)]
    simp

end OMA.S_arxiv_2611_14502

open OMA.S_arxiv_2611_14502

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  have hH : ∀ i, PowerSeries.coeff i ((H p : Polynomial (ZMod p)) : PowerSeries (ZMod p))
      = ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 := by
    intro i
    rw [Polynomial.coeff_coe, H, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ≤ (p - 1) / 2
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
      · simp
      · intro b hb
        have := Finset.mem_range.mp hb
        simp [show i ≠ b by omega]
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [hH, F, Fpow, PowerSeries.coeff_mk]
  have hn : p * (n / p) + n % p = n := Nat.div_add_mod n p
  rw [Finset.sum_eq_single (n % p, p * (n / p))]
  · simp only [dvd_mul_right, if_true]
    rw [Nat.mul_div_cancel_left _ hp.pos]
    conv_lhs => rw [← hn]
    exact key p h5 (n / p) (n % p) (Nat.mod_lt _ hp.pos)
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij ⊢
    by_cases hd : p ∣ j
    · obtain ⟨t, rfl⟩ := hd
      by_cases hi : i ≤ (p - 1) / 2
      · exfalso
        apply hne
        have hip : i < p := by omega
        have h1 : n % p = i := by
          rw [← hij, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hip
        have h2 : n / p = t := by
          rw [← hij, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hip, zero_add]
        rw [h1, h2]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · simp [hd]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
