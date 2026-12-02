import OMAStatements.S_mo_395437
import Mathlib
namespace OMA.W247

open OMA.S_mo_395437

lemma A_ge (M q n : ℕ) (hM : M ≠ 0) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (h : (q:ℝ) ≤ (((q:ℝ)^n-1)/((q:ℝ)^n-q))^M) :
    (q:ℝ)^n ≤ ((q:ℝ) ^ (1 + (M:ℝ)⁻¹) - 1) / ((q:ℝ) ^ (M:ℝ)⁻¹ - 1) := by
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0:ℝ) < q := by linarith
  set x := (q:ℝ) ^ (M:ℝ)⁻¹ with hx
  have hx1 : 1 < x := Real.one_lt_rpow hQ (by positivity)
  have hxM : x ^ M = q := Real.rpow_inv_natCast_pow hQ0.le hM
  have hadd : (q:ℝ) ^ (1 + (M:ℝ)⁻¹) = q * x := by
    rw [Real.rpow_add hQ0, Real.rpow_one]
  rw [hadd]
  have hQn : (q:ℝ) < (q:ℝ)^n := by
    calc (q:ℝ) = (q:ℝ)^1 := (pow_one _).symm
      _ < (q:ℝ)^n := pow_lt_pow_right₀ hQ (by omega)
  have hden : 0 < (q:ℝ)^n - q := by linarith
  have hc : 0 < ((q:ℝ)^n-1)/((q:ℝ)^n-q) := div_pos (by linarith) hden
  have hxc : x ≤ ((q:ℝ)^n-1)/((q:ℝ)^n-q) := by
    by_contra hcon
    push Not at hcon
    have := pow_lt_pow_left₀ hcon hc.le hM
    rw [hxM] at this
    linarith
  rw [le_div_iff₀ hden] at hxc
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma A_lt (M q n : ℕ) (hM : M ≠ 0) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (h : (((q:ℝ)^n-1)/((q:ℝ)^n-q))^M < q) :
    ((q:ℝ) ^ (1 + (M:ℝ)⁻¹) - 1) / ((q:ℝ) ^ (M:ℝ)⁻¹ - 1) < (q:ℝ)^n := by
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0:ℝ) < q := by linarith
  set x := (q:ℝ) ^ (M:ℝ)⁻¹ with hx
  have hx1 : 1 < x := Real.one_lt_rpow hQ (by positivity)
  have hxM : x ^ M = q := Real.rpow_inv_natCast_pow hQ0.le hM
  have hadd : (q:ℝ) ^ (1 + (M:ℝ)⁻¹) = q * x := by
    rw [Real.rpow_add hQ0, Real.rpow_one]
  rw [hadd]
  have hQn : (q:ℝ) < (q:ℝ)^n := by
    calc (q:ℝ) = (q:ℝ)^1 := (pow_one _).symm
      _ < (q:ℝ)^n := pow_lt_pow_right₀ hQ (by omega)
  have hden : 0 < (q:ℝ)^n - q := by linarith
  have hxc : ((q:ℝ)^n-1)/((q:ℝ)^n-q) < x := by
    by_contra hcon
    push Not at hcon
    have := pow_le_pow_left₀ (by positivity) hcon M
    rw [hxM] at this
    linarith
  rw [div_lt_iff₀ hden] at hxc
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

lemma A_pos (M q : ℕ) (hM : M ≠ 0) (hq : 2 ≤ q) :
    0 < ((q:ℝ) ^ (1 + (M:ℝ)⁻¹) - 1) / ((q:ℝ) ^ (M:ℝ)⁻¹ - 1) := by
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0:ℝ) < q := by linarith
  have hx1 : 1 < (q:ℝ) ^ (M:ℝ)⁻¹ := Real.one_lt_rpow hQ (by positivity)
  have hadd : (q:ℝ) ^ (1 + (M:ℝ)⁻¹) = q * (q:ℝ) ^ (M:ℝ)⁻¹ := by
    rw [Real.rpow_add hQ0, Real.rpow_one]
  rw [hadd]
  apply div_pos _ (by linarith)
  nlinarith

lemma kq_eq (M q j : ℕ) (hM : M ≠ 0) (hq : 2 ≤ q)
    (h1 : (q:ℝ) ≤ (((q:ℝ)^(j+1)-1)/((q:ℝ)^(j+1)-q))^M)
    (h2 : (((q:ℝ)^(j+2)-1)/((q:ℝ)^(j+2)-q))^M < q) (hj : 1 ≤ j) :
    kq (M:ℝ)⁻¹ q = j := by
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0:ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hQ
  have hA := A_pos M q hM hq
  have g1 := A_ge M q (j+1) hM hq (by omega) h1
  have g2 := A_lt M q (j+2) hM hq (by omega) h2
  unfold kq
  have hfl : ⌊Real.log (((q:ℝ) ^ (1 + (M:ℝ)⁻¹) - 1) / ((q:ℝ) ^ (M:ℝ)⁻¹ - 1)) / Real.log q⌋
      = ((j:ℤ) + 1) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hlq]
      have := Real.log_le_log (by positivity) g1
      rw [Real.log_pow] at this
      push_cast at this ⊢
      linarith
    · rw [div_lt_iff₀ hlq]
      have := Real.log_lt_log hA g2
      rw [Real.log_pow] at this
      push_cast at this ⊢
      linarith
  rw [hfl]
  simp

lemma kq_zero (M q : ℕ) (hM : M ≠ 0) (hq : 2 ≤ q)
    (h2 : (((q:ℝ)^2-1)/((q:ℝ)^2-q))^M < q) :
    kq (M:ℝ)⁻¹ q = 0 := by
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have hlq : 0 < Real.log q := Real.log_pos hQ
  have hA := A_pos M q hM hq
  have g2 := A_lt M q 2 hM hq le_rfl h2
  unfold kq
  have hfl : ⌊Real.log (((q:ℝ) ^ (1 + (M:ℝ)⁻¹) - 1) / ((q:ℝ) ^ (M:ℝ)⁻¹ - 1)) / Real.log q⌋
      ≤ 1 := by
    rw [Int.floor_le_iff]
    rw [div_lt_iff₀ hlq]
    have := Real.log_lt_log hA g2
    rw [Real.log_pow] at this
    push_cast at this ⊢
    linarith
  simp only [Int.toNat_eq_zero]
  linarith

lemma big (q M : ℕ) (hq : 37 ≤ q) (hM : M ≤ 133) :
    (((q:ℝ)^2-1)/((q:ℝ)^2-q))^M < q := by
  have hQ : (37:ℝ) ≤ q := by exact_mod_cast hq
  have heq : ((q:ℝ)^2-1)/((q:ℝ)^2-q) = 1 + 1/(q:ℝ) := by
    have hne : (q:ℝ)^2 - q ≠ 0 := by nlinarith
    have hq0 : (q:ℝ) ≠ 0 := by intro h; rw [h] at hQ; norm_num at hQ
    rw [div_eq_iff hne]
    field_simp
    ring
  rw [heq]
  have h1 : (1:ℝ) ≤ 1 + 1/(q:ℝ) := by
    have : (0:ℝ) ≤ 1/(q:ℝ) := by positivity
    linarith
  calc (1 + 1/(q:ℝ))^M ≤ (1 + 1/(q:ℝ))^133 := pow_le_pow_right₀ h1 hM
    _ < q := by
      by_cases hq2 : q < 133
      · interval_cases q <;> norm_num
      · push Not at hq2
        have hQ' : (133:ℝ) ≤ q := by exact_mod_cast hq2
        have hq0 : (0:ℝ) < q := by linarith
        calc (1 + 1/(q:ℝ))^133 ≤ (1 + 1/(q:ℝ))^q := pow_le_pow_right₀ h1 hq2
          _ ≤ (Real.exp (1/(q:ℝ)))^q := by
              apply pow_le_pow_left₀ (by positivity)
              have := Real.add_one_le_exp (1/(q:ℝ))
              linarith
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]
              congr 1
              field_simp
          _ < q := by
              have := Real.exp_one_lt_d9
              linarith


lemma N_eq (M : ℕ) (hM : M ≠ 0) (hM2 : M ≤ 133) :
    N (M:ℝ)⁻¹ = ∏ q ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ), q ^ kq (M:ℝ)⁻¹ q := by
  unfold N
  apply finprod_cond_eq_prod_of_cond_iff
  intro x hx
  constructor
  · intro hp
    by_contra hnot
    apply hx
    have h37 : 37 ≤ x := by
      by_contra hlt
      push Not at hlt
      interval_cases x <;> (revert hp hnot; norm_num)
    rw [kq_zero M x hM (by omega) (big x M h37 hM2), pow_zero]
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma N1 : N (133:ℝ)⁻¹ = 81 * 74875916315200 := by
  rw [show (133:ℝ) = ((133:ℕ):ℝ) by norm_num, N_eq 133 (by norm_num) le_rfl]
  have k2 : kq ((133:ℕ):ℝ)⁻¹ 2 = 6 := kq_eq 133 2 6 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have k3 : kq ((133:ℕ):ℝ)⁻¹ 3 = 4 := kq_eq 133 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k5 : kq ((133:ℕ):ℝ)⁻¹ 5 = 2 := kq_eq 133 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k7 : kq ((133:ℕ):ℝ)⁻¹ 7 = 2 := kq_eq 133 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k11 : kq ((133:ℕ):ℝ)⁻¹ 11 = 1 := kq_eq 133 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k13 : kq ((133:ℕ):ℝ)⁻¹ 13 = 1 := kq_eq 133 13 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k17 : kq ((133:ℕ):ℝ)⁻¹ 17 = 1 := kq_eq 133 17 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k19 : kq ((133:ℕ):ℝ)⁻¹ 19 = 1 := kq_eq 133 19 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k23 : kq ((133:ℕ):ℝ)⁻¹ 23 = 1 := kq_eq 133 23 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k29 : kq ((133:ℕ):ℝ)⁻¹ 29 = 1 := kq_eq 133 29 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k31 : kq ((133:ℕ):ℝ)⁻¹ 31 = 1 := kq_eq 133 31 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at k2 k3 k5 k7 k11 k13 k17 k19 k23 k29 k31 ⊢
  simp [k2, k3, k5, k7, k11, k13, k17, k19, k23, k29, k31]

lemma N2 : N (125:ℝ)⁻¹ = 27 * 74875916315200 := by
  rw [show (125:ℝ) = ((125:ℕ):ℝ) by norm_num, N_eq 125 (by norm_num) (by norm_num)]
  have k2 : kq ((125:ℕ):ℝ)⁻¹ 2 = 6 := kq_eq 125 2 6 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have k3 : kq ((125:ℕ):ℝ)⁻¹ 3 = 3 := kq_eq 125 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k5 : kq ((125:ℕ):ℝ)⁻¹ 5 = 2 := kq_eq 125 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k7 : kq ((125:ℕ):ℝ)⁻¹ 7 = 2 := kq_eq 125 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k11 : kq ((125:ℕ):ℝ)⁻¹ 11 = 1 := kq_eq 125 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k13 : kq ((125:ℕ):ℝ)⁻¹ 13 = 1 := kq_eq 125 13 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k17 : kq ((125:ℕ):ℝ)⁻¹ 17 = 1 := kq_eq 125 17 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k19 : kq ((125:ℕ):ℝ)⁻¹ 19 = 1 := kq_eq 125 19 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k23 : kq ((125:ℕ):ℝ)⁻¹ 23 = 1 := kq_eq 125 23 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k29 : kq ((125:ℕ):ℝ)⁻¹ 29 = 1 := kq_eq 125 29 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k31 : kq ((125:ℕ):ℝ)⁻¹ 31 = 1 := kq_eq 125 31 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at k2 k3 k5 k7 k11 k13 k17 k19 k23 k29 k31 ⊢
  simp [k2, k3, k5, k7, k11, k13, k17, k19, k23, k29, k31]

lemma key (S R : ℝ) (hS : 0 < S) (h1 : Real.exp 1 < 27 * R) (h2 : 27 * R ≤ Real.exp 35.5) :
    Real.log (121 * S / (81 * R * Real.log (Real.log (81 * R))))
      < Real.log (40 * S / (27 * R * Real.log (Real.log (27 * R)))) := by
  have hR : 0 < R := by have := Real.exp_pos 1; linarith
  set L2 := Real.log (27 * R) with hL2def
  have hL1 : Real.log (81 * R) = Real.log 3 + L2 := by
    rw [show (81:ℝ) * R = 3 * (27 * R) by ring, Real.log_mul (by norm_num) (by positivity)]
  rw [hL1]
  have hL2 : 1 < L2 := by
    rw [hL2def, Real.lt_log_iff_exp_lt (by positivity)]; exact h1
  have hL2' : L2 ≤ 35.5 := by
    rw [hL2def, Real.log_le_iff_le_exp (by positivity)]; exact h2
  have hl3 : 1.09 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have e1 := Real.exp_one_lt_d9
    have e2 := Real.exp_bound_div_one_sub_of_interval' (x := 0.09) (by norm_num) (by norm_num)
    have : Real.exp 1.09 = Real.exp 1 * Real.exp 0.09 := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    calc Real.exp 1 * Real.exp 0.09 ≤ 2.7182818286 * (1 / (1 - 0.09)) := by
          apply mul_le_mul e1.le e2.le (Real.exp_pos _).le (by norm_num)
      _ ≤ 3 := by norm_num
  have hL2pos : 0 < L2 := by linarith
  have hrat : 1 + 1.09/35.5 ≤ 1 + Real.log 3 / L2 := by
    have : 1.09/35.5 ≤ Real.log 3 / L2 := by
      calc (1.09:ℝ)/35.5 ≤ 1.09 / L2 := div_le_div_of_nonneg_left (by norm_num) hL2pos hL2'
        _ ≤ Real.log 3 / L2 := div_le_div_of_nonneg_right hl3 hL2pos.le
    linarith
  have hnum : (35.5:ℝ) < (1 + 1.09/35.5)^120 := by norm_num
  have hpow : L2^121 < (Real.log 3 + L2)^120 := by
    have e : Real.log 3 + L2 = L2 * (1 + Real.log 3 / L2) := by field_simp; ring
    rw [e, mul_pow]
    have : L2 < (1 + Real.log 3 / L2)^120 :=
      lt_of_le_of_lt hL2' (lt_of_lt_of_le hnum (pow_le_pow_left₀ (by norm_num) hrat 120))
    calc L2^121 = L2^120 * L2 := by ring
      _ < L2^120 * (1 + Real.log 3 / L2)^120 := mul_lt_mul_of_pos_left this (by positivity)
  have hLL : 121 * Real.log L2 < 120 * Real.log (Real.log 3 + L2) := by
    have := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hLL2 : 0 < Real.log L2 := Real.log_pos hL2
  have hLL1 : 0 < Real.log (Real.log 3 + L2) := Real.log_pos (by linarith)
  apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < 27 * S * R := by positivity
  nlinarith [mul_lt_mul_of_pos_left hLL hp]

end OMA.W247

open OMA.W247 OMA.S_mo_395437 in
lemma OMA.W247.final (R : ℕ) (hR : R = 74875916315200) : s (81 * R) < s (27 * R) := by
  have hcop0 : Nat.Coprime 81 R := by rw [hR]; unfold Nat.Coprime; rfl
  have hcop20 : Nat.Coprime 27 R := by rw [hR]; unfold Nat.Coprime; rfl
  have hRval : (R:ℝ) = 74875916315200 := by rw [hR]; norm_num
  have hs81 : ArithmeticFunction.sigma 1 81 = 121 := by
    rw [show (81:ℕ) = 3^4 by norm_num, ArithmeticFunction.sigma_apply_prime_pow Nat.prime_three]
    simp [Finset.sum_range_succ]
  have hs27 : ArithmeticFunction.sigma 1 27 = 40 := by
    rw [show (27:ℕ) = 3^3 by norm_num, ArithmeticFunction.sigma_apply_prime_pow Nat.prime_three]
    simp [Finset.sum_range_succ]
  have m1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop0
  have m2 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop20
  have hSpos : (0:ℝ) < (ArithmeticFunction.sigma 1 R : ℕ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (by rw [hR]; norm_num)
  have hk := key _ (R:ℝ) hSpos
    (by rw [hRval]; have := Real.exp_one_lt_d9; linarith)
    (by
      rw [hRval]
      have e : Real.exp 35.5 = Real.exp 1 ^ 35 * Real.exp 0.5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [e]
      have e1 := Real.exp_one_gt_d9
      have e2 := Real.add_one_le_exp (0.5:ℝ)
      calc (27:ℝ) * 74875916315200 ≤ 2.7182818283 ^ 35 * (0.5 + 1) := by norm_num
        _ ≤ Real.exp 1 ^ 35 * Real.exp 0.5 :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) e1.le 35) e2 (by norm_num) (by positivity))
  unfold s
  rw [m1, m2, hs81, hs27]
  push_cast
  exact hk

open OMA.W247 OMA.S_mo_395437 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395437.main) := by
  intro h
  have hs := h (133:ℝ)⁻¹ (125:ℝ)⁻¹ (by norm_num) (by norm_num) (by norm_num)
  rw [N1, N2] at hs
  exact absurd hs (not_le.mpr (OMA.W247.final _ rfl))

