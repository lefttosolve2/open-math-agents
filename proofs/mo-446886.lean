import OMAStatements.S_mo_446886
import Mathlib
open OMA.S_mo_446886 PowerSeries
private theorem kr (r : ℝ) (m k : ℕ) :
  ((m:ℝ)+1-k)*K r (m+1) k = 2*(2*(m:ℝ)+1)*r*K r m k := by
  by_cases h : k ≤ m
  · have h₁ : ((m:ℝ)+1)*(Nat.centralBinom (m+1):ℝ) = 2*(2*(m:ℝ)+1)*(Nat.centralBinom m:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have h₂ : (m.choose k:ℝ)*((m:ℝ)+1) = ((m+1).choose k:ℝ)*((m:ℝ)+1-k) := by
      simpa only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m+1), Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq m k)
    unfold K
    rw [show m+1-k = m-k+1 by omega, pow_succ]
    linear_combination (norm := ring_nf) ((Nat.centralBinom (m+1):ℝ)*r^(m-k)*r/(k.centralBinom:ℝ)) * (-h₂) + ((m.choose k:ℝ)*r^(m-k)*r/(k.centralBinom:ℝ))*h₁
  · rw [K, K, Nat.choose_eq_zero_of_lt (by omega : m < k)]
    rcases eq_or_lt_of_le (by omega : m+1 ≤ k) with e|e
    · subst k; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt e]; ring
private theorem kc (r : ℝ) (k j : ℕ) : K r (k+j) k = negPowCoeff ((k:ℝ)+1/2) (4*r) j := by
  induction j with
  | zero => simp [K, negPowCoeff, (Nat.centralBinom_pos k).ne']
  | succ j ih =>
    rw [negPowCoeff, ← ih]
    have h := kr r (k+j) k
    push_cast at h
    field_simp
    linear_combination 2*h
private theorem ek (r : ℝ) (m k : ℕ) : (if k ≤ m then negPowCoeff ((k:ℝ)+1/2) (4*r) (m-k) else 0) = K r m k := by
  split_ifs with h
  · simpa [Nat.add_sub_of_le h] using (kc r k (m-k)).symm
  · simp [K, Nat.choose_eq_zero_of_lt (by omega : m < k)]
private theorem euler (f : PowerSeries ℝ) (n : ℕ) : coeff n (X * derivative ℝ f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
 theorem OMA.solution : type_of% @OMA.S_mo_446886.main := by
  intro p hp r A B s
  dsimp only
  have hp' : (p:ℝ) ≠ 0 := by positivity
  ext m
  simp_rw [← ite_zero_mul, ek]
  cases m with
  | zero => simp [T, K]
  | succ m =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, euler, coeff_derivative, T, coeff_mk]
    have h0 : K r m (p*(m+1)) = 0 := by
      have : m < p*(m+1) := by nlinarith
      simp [K, Nat.choose_eq_zero_of_lt this]
    have extendSum : (∑ n ∈ Finset.range (m+1), K r m (p*n)*s n) = ∑ n ∈ Finset.range (m+1+1), K r m (p*n)*s n := by rw [Finset.sum_range_succ _ (m+1), h0]; ring
    rw [extendSum]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have h := kr r m (p*n)
    push_cast at h
    field_simp
    linear_combination (A*s n)*h
