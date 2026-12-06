import OMAStatements.S_mse_209470
import Mathlib.Tactic

/-!
# Proof for MSE 209470 (Asymptotic Fermat bound from epsilon=1 abc)

We prove `OMA.S_mse_209470.main`: applying the assumed bound `c ≤ K * rad(a * b * c)^2` to
`a = x ^ n`, `b = y ^ n`, `c = z ^ n` yields `z ^ n ≤ K * rad(x * y * z)^2 ≤ K * (x * y * z)^2 ≤ K * z ^ 6`.
Since `2 ≤ z` and `K < 2 ^ K ≤ z ^ K`, having `K + 6 ≤ n` forces `K * z ^ 6 < z ^ (K + 6) ≤ z ^ n`,
a contradiction.
-/

private lemma rad_pow_eq (m n : ℕ) (hn : 0 < n) :
    OMA.S_mse_209470.rad (m ^ n) = OMA.S_mse_209470.rad m := by
  unfold OMA.S_mse_209470.rad
  rw [Nat.primeFactors_pow m (by omega)]

private lemma rad_le_self (m : ℕ) (hm : 0 < m) :
    OMA.S_mse_209470.rad m ≤ m := by
  unfold OMA.S_mse_209470.rad
  have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
  conv_rhs => rw [← hfac]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpos : 0 < m.factorization p := by
    rw [Nat.mem_primeFactors] at hp
    exact hp.1.factorization_pos_of_dvd (by omega) hp.2.1
  exact Nat.le_self_pow (by omega) p

/-- Proves `OMA.S_mse_209470.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  by_contra hge
  have hn_ge : K + 6 ≤ n := by omega
  have hx_pow_pos : 0 < x ^ n := Nat.pow_pos hx
  have hy_pow_pos : 0 < y ^ n := Nat.pow_pos hy
  have hz_ge2 : 2 ≤ z := by
    by_contra hz1
    have : z = 1 := by omega
    subst this
    simp only [one_pow] at h
    omega
  have hxz_pow : x ^ n < z ^ n := by omega
  have hyz_pow : y ^ n < z ^ n := by omega
  have hxz : x < z := by
    by_contra hle
    have : z ≤ x := by omega
    have : z ^ n ≤ x ^ n := Nat.pow_le_pow_left this n
    omega
  have hyz : y < z := by
    by_contra hle
    have : z ≤ y := by omega
    have : z ^ n ≤ y ^ n := Nat.pow_le_pow_left this n
    omega
  have habc := abc (x ^ n) (y ^ n) (z ^ n) hx_pow_pos hy_pow_pos (hc.pow n n) h
  have hmul_pow : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by ring
  rw [hmul_pow, rad_pow_eq (x * y * z) n hn] at habc
  have hrad_le : OMA.S_mse_209470.rad (x * y * z) ≤ x * y * z :=
    rad_le_self (x * y * z) (by positivity)
  have hxyz_le : x * y * z ≤ z ^ 3 := by
    calc x * y * z ≤ z * z * z := Nat.mul_le_mul (Nat.mul_le_mul hxz.le hyz.le) le_rfl
      _ = z ^ 3 := by ring
  have hrad_le_z3 : OMA.S_mse_209470.rad (x * y * z) ≤ z ^ 3 := le_trans hrad_le hxyz_le
  have hrad_sq : OMA.S_mse_209470.rad (x * y * z) ^ 2 ≤ z ^ 6 := by
    calc OMA.S_mse_209470.rad (x * y * z) ^ 2
        ≤ (z ^ 3) ^ 2 := Nat.pow_le_pow_left hrad_le_z3 2
      _ = z ^ 6 := by ring
  have hzn_le : z ^ n ≤ K * z ^ 6 :=
    le_trans habc (Nat.mul_le_mul_left K hrad_sq)
  have hK_lt : K < z ^ K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hz_ge2 K)
  have hz6_pos : 0 < z ^ 6 := Nat.pow_pos hz
  have hKz6_lt : K * z ^ 6 < z ^ (K + 6) := by
    calc K * z ^ 6 < z ^ K * z ^ 6 := Nat.mul_lt_mul_of_pos_right hK_lt hz6_pos
      _ = z ^ (K + 6) := by rw [← pow_add]
  have hzK6_le : z ^ (K + 6) ≤ z ^ n := Nat.pow_le_pow_right (by omega) hn_ge
  omega
