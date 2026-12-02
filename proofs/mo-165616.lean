import OMAStatements.S_mo_165616
import Mathlib

/-!
Proof of mo-165616 (Sylvester's two-coin theorem). If `x m + y n = m n - m - n` then
`(x + 1) m + (y + 1) n = m n`, so `n ∣ x + 1` and `m ∣ y + 1`, giving `(x+1) m + (y+1) n ≥ 2 m n`.
For `k > m n - m - n`, pick `x < n` with `x m ≡ k (mod n)` (as `m` is invertible mod `n`);
then `k - x m` is a multiple of `n` larger than `-n`, hence `k - x m = y n` with `y ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro m n hcop hm hn
  have hmn : m + n ≤ m * n := by nlinarith
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, h⟩
    have e : (x + 1) * m + (y + 1) * n = m * n := by
      rw [Nat.sub_sub] at h
      have h3 := Nat.sub_add_cancel hmn
      rw [add_mul, add_mul, one_mul, one_mul]
      omega
    have hn1 : n ∣ x + 1 := by
      have : n ∣ (x + 1) * m := ⟨m - (y + 1), by
        have := mul_comm n (y + 1); have := mul_comm n m
        rw [Nat.mul_sub]; omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_right (hcop.symm) this)
    have hm1 : m ∣ y + 1 := by
      have : m ∣ (y + 1) * n := ⟨n - (x + 1), by
        have := mul_comm m (x + 1); have := mul_comm m n
        rw [Nat.mul_sub]; omega⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_right hcop this)
    have h1 := Nat.le_of_dvd (by omega) hn1
    have h2 := Nat.le_of_dvd (by omega) hm1
    nlinarith
  · intro k hk
    obtain ⟨x, hxn, hx⟩ := Nat.exists_mul_mod_eq_of_coprime k hcop (by omega : n ≠ 0)
    have hmod : x * m ≡ k [MOD n] := by
      unfold Nat.ModEq; rw [mul_comm]; exact hx
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1 hmod)
    have hk' : (m * n : ℤ) - m - n < k := by
      have : (m * n - m - n : ℕ) < k := hk
      have e : ((m * n - m - n : ℕ) : ℤ) = (m * n : ℤ) - m - n := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      have := (Nat.cast_lt (α := ℤ)).2 this
      linarith
    have hxm : (x : ℤ) * m ≤ ((n : ℤ) - 1) * m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (x : ℤ) < n := by exact_mod_cast hxn
      linarith
    have ht0 : 0 ≤ t := by
      by_contra h
      push_neg at h
      have : (n : ℤ) * t ≤ -n := by nlinarith
      push_cast at ht
      nlinarith
    refine ⟨x, t.toNat, ?_⟩
    have : ((x * m + t.toNat * n : ℕ) : ℤ) = k := by
      push_cast
      rw [Int.toNat_of_nonneg ht0]
      push_cast at ht
      linarith
    exact_mod_cast this
