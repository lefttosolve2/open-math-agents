import OMAStatements.S_mo_227924
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈(|C| + 2) ^ 2⌉₊ + 2)
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcard : ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    push_cast [hp1]; ring
  have hKl : OMA.S_mo_227924.Kl p 0 0 Finset.univ = (((Finset.univ : Finset (ZMod p)ˣ).card : ℕ) : ℂ) := by
    unfold OMA.S_mo_227924.Kl
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro q _
      unfold OMA.S_mo_227924.e
      have h0 : ((q : ZMod p) * ((0 : ℤ) : ZMod p) + ((0 : ℤ) : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
      rw [h0, ZMod.val_zero]
      simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  have hpge' : ((|C| + 2) ^ 2 : ℝ) + 2 ≤ p := by
    have h1 : ((|C| + 2) ^ 2 : ℝ) ≤ ⌈(|C| + 2) ^ 2⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(|C| + 2) ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpge
    push_cast at h2; linarith
  have hsC : |C| + 2 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg (|C| + 2)]
  have key := hC p hp1 0 0 Finset.univ ⟨0, fun q _ hu => ⟨hu.unit, Finset.mem_univ _, rfl⟩⟩ (by
    rw [hcard]; nlinarith [abs_nonneg C])
  rw [hKl, Complex.norm_natCast, hcard] at key
  have hCa : C ≤ |C| := le_abs_self C
  nlinarith [mul_le_mul_of_nonneg_right hCa hs]
