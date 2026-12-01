import OMAReductions.R_Erdos396_erdos_396_R24
import Mathlib

/-!
# Step Erdos396.erdos_396.R24.H1: 2-adic valuations of central binomials and factorials

Everything follows from Legendre's formula v2(m!) = m - s(m), where s is the binary digit sum,
which gives v2(C(2n, n)) = s(n) (Kummer). The remaining facts are digit-sum identities:
s(2y + b) = s(y) + b, s(2^e A + x) = s(A) + s(x) and s(x) + s(2^e - 1 - x) = e for x < 2^e.
-/

namespace OMA.Erdos396R24Step

/-- Binary digit sum. -/
def ds (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem ds_le (n : ℕ) : ds n ≤ n := Nat.digit_sum_le 2 n

theorem ds2 (y b : ℕ) (hb : b < 2) : ds (2 * y + b) = ds y + b := by
  rcases Nat.eq_zero_or_pos (2 * y + b) with h | h
  · have hy : y = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hy hb0
    simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]
    have e1 : (2 * y + b) % 2 = b := by omega
    have e2 : (2 * y + b) / 2 = y := by omega
    rw [e1, e2]
    ring

theorem ds_low : ∀ (e A x : ℕ), x < 2 ^ e → ds (2 ^ e * A + x) = ds A + ds x
  | 0, A, x, hx => by
    have : x = 0 := by simpa using hx
    subst this
    simp [ds]
  | e + 1, A, x, hx => by
    have hy : x / 2 < 2 ^ e := by rw [pow_succ] at hx; omega
    have e1 : 2 ^ (e + 1) * A + x = 2 * (2 ^ e * A + x / 2) + x % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod x 2; nlinarith
    have e2 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
    rw [e1, ds2 _ _ (Nat.mod_lt _ (by norm_num)), ds_low e A (x / 2) hy]
    conv_rhs => rw [e2, ds2 _ _ (Nat.mod_lt _ (by norm_num))]
    ring

theorem ds_compl : ∀ (e x : ℕ), x < 2 ^ e → ds x + ds (2 ^ e - 1 - x) = e
  | 0, x, hx => by
    have : x = 0 := by simpa using hx
    subst this
    simp [ds]
  | e + 1, x, hx => by
    obtain ⟨y, b, hb, rfl⟩ : ∃ y b, b < 2 ∧ x = 2 * y + b :=
      ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod x 2).symm⟩
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
    have hy : y < 2 ^ e := by omega
    have e1 : 2 ^ (e + 1) - 1 - (2 * y + b) = 2 * (2 ^ e - 1 - y) + (1 - b) := by omega
    rw [e1, ds2 (2 ^ e - 1 - y) (1 - b) (by omega), ds2 y b hb]
    have ih := ds_compl e y hy
    omega

theorem vfact (m : ℕ) : (m.factorial).factorization 2 = m - ds m := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have := sub_one_mul_padicValNat_factorial (p := 2) m
  simpa [ds] using this

theorem vC (n : ℕ) : (n.centralBinom).factorization 2 = ds n := by
  have e : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  have h : (n.centralBinom * n.factorial * n.factorial).factorization 2 =
      ((2 * n).factorial).factorization 2 := by rw [e]
  rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_pos n).ne')
      (Nat.factorial_pos n).ne',
    Nat.factorization_mul (Nat.centralBinom_pos n).ne' (Nat.factorial_pos n).ne'] at h
  simp only [Finsupp.add_apply] at h
  rw [vfact, vfact, show 2 * n = 2 * n + 0 by ring, ds2 n 0 (by norm_num)] at h
  have := ds_le n
  omega

theorem ds_mersenne (q : ℕ) (hq : 0 < q) : ∀ r : ℕ, ds (2 ^ r * q - 1) = r + ds (q - 1)
  | 0 => by simp
  | r + 1 => by
    have hpos : 0 < 2 ^ r * q := by positivity
    have e : 2 ^ (r + 1) * q - 1 = 2 * (2 ^ r * q - 1) + 1 := by
      have : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by ring
      omega
    rw [e, ds2 _ _ (by norm_num), ds_mersenne q hq r]
    ring

end OMA.Erdos396R24Step

open OMA.Erdos396R24Step in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R24.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [vC, vfact]
    have := ds_le n
    omega
  · intro u
    rw [vC, vC, vC, show 2 * u = 2 * u + 0 by ring, ds2 u 0 (by norm_num), ds2 u 1 (by norm_num)]
    simp
  · intro m hm
    rw [vC]
    have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have h1 := Nat.getLast_digit_ne_zero 2 (show m ≠ 0 by omega)
    have h2 := List.le_sum_of_mem (List.getLast_mem hne)
    unfold ds
    omega
  · intro r q hq
    rw [vC, vC, ds_mersenne q hq r]
  · intro k n hkn hdvd
    obtain ⟨M, hM⟩ := hdvd
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h] at hM; omega
      · exact h
    have hk2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    -- n! = (n - (k+1))! * descFactorial
    have e := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
    have h : ((n - (k + 1)).factorial * n.descFactorial (k + 1)).factorization 2 =
        (n.factorial).factorization 2 := by rw [e]
    rw [Nat.factorization_mul (Nat.factorial_pos _).ne'
      (fun h0 => by rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega)] at h
    simp only [Finsupp.add_apply] at h
    rw [vfact, vfact] at h
    rw [vfact]
    -- digit sums
    have hn : n = 2 ^ (k + 1) * M - 1 := by omega
    have s1 : ds n = (k + 1) + ds (M - 1) := by rw [hn, ds_mersenne M hM0]
    have hlow : n - (k + 1) = 2 ^ (k + 1) * (M - 1) + (2 ^ (k + 1) - 1 - (k + 1)) := by
      have : 2 ^ (k + 1) * M = 2 ^ (k + 1) * (M - 1) + 2 ^ (k + 1) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have s2 : ds (n - (k + 1)) = ds (M - 1) + ds (2 ^ (k + 1) - 1 - (k + 1)) := by
      rw [hlow, ds_low _ _ _ (by omega)]
    have s3 := ds_compl (k + 1) (k + 1) hk2
    have l1 := ds_le n
    have l2 := ds_le (n - (k + 1))
    have l3 := ds_le (k + 1)
    omega
