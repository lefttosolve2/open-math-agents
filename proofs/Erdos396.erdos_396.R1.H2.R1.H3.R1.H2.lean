import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H2

Write `F = L !`. Since `F ^ 2 ∣ n + 1`, every factor `n - m` of `n.descFactorial L` is
`≡ -(m + 1) [ZMOD F ^ 2]`, so `n.descFactorial L ≡ (-1) ^ L * F [ZMOD F ^ 2]`.
As `n.descFactorial L = F * n.choose L`, cancelling one factor `F` gives
`n.choose L ≡ (-1) ^ L [ZMOD F]`, hence `n.choose L` is coprime to `F`.
-/

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1
-- Credit: @SulkBash

namespace Erdos396R1H2R1H3R1H2

/-- Modulo any `M ∣ n + 1`, the falling factorial `n (n-1) ⋯ (n-m+1)` is `(-1)^m m!`. -/
lemma descFactorial_modEq (n M : ℕ) (hM : (M : ℤ) ∣ (n : ℤ) + 1) :
    ∀ m ≤ n, (n.descFactorial m : ℤ) ≡ (-1) ^ m * (m.factorial : ℤ) [ZMOD M] := by
  intro m
  induction m with
  | zero => intro _; simp [Int.ModEq.refl]
  | succ m ih =>
    intro hm
    rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    have h1 : ((n - m : ℕ) : ℤ) ≡ -((m : ℤ) + 1) [ZMOD M] := by
      apply Int.modEq_iff_dvd.mpr
      rw [Nat.cast_sub (by omega)]
      have e : -((m : ℤ) + 1) - ((n : ℤ) - m) = -((n : ℤ) + 1) := by ring
      rw [e]
      exact (dvd_neg).mpr hM
    calc ((n - m : ℕ) : ℤ) * (n.descFactorial m : ℤ)
        ≡ (-((m : ℤ) + 1)) * ((-1) ^ m * (m.factorial : ℤ)) [ZMOD M] := h1.mul (ih (by omega))
      _ = (-1) ^ (m + 1) * (((m + 1 : ℕ) : ℤ) * (m.factorial : ℤ)) := by push_cast; ring

end Erdos396R1H2R1H3R1H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hLn hdvd
  have hFpos : 0 < L.factorial := Nat.factorial_pos L
  have hM : ((L.factorial ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) + 1 := by exact_mod_cast hdvd
  have key := Erdos396R1H2R1H3R1H2.descFactorial_modEq n (L.factorial ^ 2) hM L hLn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at key
  have h2 : (L.factorial : ℤ) * (L.factorial : ℤ) ∣
      (L.factorial : ℤ) * ((-1) ^ L - (n.choose L : ℤ)) := by
    have h := Int.modEq_iff_dvd.mp key
    push_cast at h
    rw [sq] at h
    have e : (-1) ^ L * (L.factorial : ℤ) - (L.factorial : ℤ) * (n.choose L : ℤ) =
        (L.factorial : ℤ) * ((-1) ^ L - (n.choose L : ℤ)) := by ring
    rwa [e] at h
  have h3 : (L.factorial : ℤ) ∣ (-1) ^ L - (n.choose L : ℤ) :=
    (mul_dvd_mul_iff_left (by exact_mod_cast hFpos.ne')).mp h2
  obtain ⟨k, hk⟩ := h3
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨(-1) ^ L, (-1) ^ L * k, ?_⟩
  have h1 : ((-1 : ℤ) ^ L) * (-1) ^ L = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(-1 : ℤ) ^ L) * hk + h1
