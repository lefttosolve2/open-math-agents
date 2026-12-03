import OMAStatements.S_mo_196087
import Mathlib

/-!
Summability of F(x) = sum of x^(2^i) follows by comparison with the geometric series in |x|,
since 2^i ≥ i. F(x^2) is the tail of F(x) after its first term x. For the last identity,
(m, i) ↦ (2m+1) 2^i - 1 is a bijection from ℕ × ℕ onto ℕ (every positive integer is uniquely
an odd number times a power of two), so the family x^((2m+1) 2^i) has sum
x + x^2 + ... = x/(1-x); summing fiberwise over i for each m gives the iterated sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hs : Summable (fun i : ℕ => x ^ (2 ^ i)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) (fun i => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.lt_two_pow_self (n := i)).le)
  have h2 : (∑' i : ℕ, (x ^ 2) ^ (2 ^ i)) = (∑' i : ℕ, x ^ (2 ^ i)) - x := by
    have e : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
      rw [← pow_mul, pow_succ']
    rw [hs.tsum_eq_zero_add]
    simp only [e, pow_zero, pow_one]
    ring
  have inj : ∀ i j a b : ℕ, (2 * a + 1) * 2 ^ i = (2 * b + 1) * 2 ^ j → i = j ∧ a = b := by
    intro i
    induction i with
    | zero =>
      intro j a b h
      cases j with
      | zero =>
        rw [pow_zero, mul_one, mul_one] at h
        omega
      | succ k =>
        rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
        generalize (2 * b + 1) * 2 ^ k = t at h
        omega
    | succ k ih =>
      intro j a b h
      cases j with
      | zero =>
        rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
        generalize (2 * a + 1) * 2 ^ k = t at h
        omega
      | succ l =>
        rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
        have := ih l a b (Nat.eq_of_mul_eq_mul_right (by norm_num) h)
        omega
  have bij : Function.Bijective (fun q : ℕ × ℕ => (2 * q.1 + 1) * 2 ^ q.2 - 1) := by
    constructor
    · intro q r h
      have hq : 0 < (2 * q.1 + 1) * 2 ^ q.2 := by positivity
      have hr : 0 < (2 * r.1 + 1) * 2 ^ r.2 := by positivity
      have h' : (2 * q.1 + 1) * 2 ^ q.2 = (2 * r.1 + 1) * 2 ^ r.2 := by
        simp only at h
        omega
      obtain ⟨h1, h2⟩ := inj _ _ _ _ h'
      exact Prod.ext h2 h1
    · intro n
      obtain ⟨k, m, ⟨c, hc⟩, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
      refine ⟨(c, k), ?_⟩
      have : (2 * c + 1) * 2 ^ k = n + 1 := by rw [hn, hc, mul_comm]
      simp only
      omega
  have hG : HasSum (fun q : ℕ × ℕ => x ^ ((2 * q.1 + 1) * 2 ^ q.2)) (x / (1 - x)) := by
    have hgeo : HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
      have h0 := (hasSum_geometric_of_abs_lt_one hx).mul_left x
      rw [← div_eq_mul_inv] at h0
      exact h0.congr_fun (fun n => by ring)
    have h1 := (Equiv.ofBijective _ bij).hasSum_iff.mpr hgeo
    refine h1.congr_fun (fun q => ?_)
    simp only [Function.comp_apply, Equiv.ofBijective_apply]
    have hq : 0 < (2 * q.1 + 1) * 2 ^ q.2 := by positivity
    rw [Nat.sub_add_cancel hq]
  have hfib : ∀ m : ℕ, HasSum (fun i : ℕ => x ^ ((2 * m + 1) * 2 ^ i))
      (∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) := fun m => by
    simp only [← pow_mul]
    exact (hG.summable.prod_factor m).hasSum
  have hsum := hG.prod_fiberwise hfib
  exact ⟨hs, h2, hsum.summable, hsum.tsum_eq⟩
