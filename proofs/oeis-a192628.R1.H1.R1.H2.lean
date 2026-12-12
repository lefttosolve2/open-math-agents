import OMAReductions.R_oeis_a192628_R1_H1_R1

-- Credit: @chaselario

open PowerSeries Finset
open OMA.S_oeis_a192628 (S)
open OMA.S_oeis_a192628 renaming Sigma → σ₀

-- Frobenius doubles exponents without changing the coefficients over F₂.
private lemma square_coeff (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (σ := Unit) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  have hh : f ^ 2 = PowerSeries.expand 2 (by decide) f := h.symm
  rw [hh, coeff_expand]

-- Every new divisor after doubling the index is even.
private lemma double_sigma (m : ℕ) : coeff (2 * m) σ₀ = coeff m σ₀ := by
  by_cases hm : m = 0
  · subst m
    rfl
  simp only [σ₀, coeff_mk, if_neg hm, if_neg (show 2 * m ≠ 0 by omega),
    ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hd).1 _, by omega⟩
  · intro d hd hnot
    apply (ZMod.natCast_eq_zero_iff d 2).mpr
    by_contra h2
    have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    exact hnot (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1, hm⟩)

-- At an odd index each divisor contributes one. Pair complementary divisors
-- by swapping the factors; only a square can have a fixed point.
private lemma odd_square (n : ℕ) (ho : ¬ 2 ∣ n) (hn : coeff n σ₀ ≠ 0) :
    ∃ b : ℕ, n = b ^ 2 := by
  by_contra hsq
  apply hn
  rw [σ₀, coeff_mk, if_neg (show n ≠ 0 by omega),
    ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  calc
    _ = ∑ _d ∈ n.divisors, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      apply (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide)
      exact fun he => ho (dvd_trans ((ZMod.natCast_eq_zero_iff d 2).mp he)
        (Nat.mem_divisors.mp hd).1)
    _ = ∑ _p ∈ n.divisorsAntidiagonal, (1 : ZMod 2) := by
      rw [← Nat.map_div_right_divisors, Finset.sum_map]
    _ = 0 := by
      refine Finset.sum_involution (fun p _ => p.swap) (fun _ _ => by decide) ?_
        (fun _ hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp) (fun _ _ => rfl)
      intro p hp _ he
      have h : p.1 = p.2 := congrArg Prod.snd he
      exact hsq ⟨p.2, by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h, pow_two]⟩

private lemma odd_residue (b : ℕ) (ho : ¬ 2 ∣ b ^ 2) : b ^ 2 % 8 = 1 := by
  have hb : ¬ 2 ∣ b := fun hd => ho (by rw [pow_two]; exact dvd_mul_of_dvd_left hd _)
  have h : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h]

-- Write F = 1/σ. The identity F - 1 = (σ - σ²) F² strips one
-- odd square from each positive support exponent and halves the remainder.
private lemma descend_support (k : ℕ) (hk : k ≠ 0) (hs : k ∈ S) :
    ∃ b m : ℕ, k = b ^ 2 + 2 * m ∧ b ^ 2 % 8 = 1 ∧ m ∈ S := by
  have hinv : σ₀ * σ₀⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff_apply, σ₀, coeff_mk]
    simp
  have hid : (σ₀ - σ₀ ^ 2) * (σ₀⁻¹) ^ 2 = σ₀⁻¹ - 1 := by
    rw [sub_mul, ← mul_pow, hinv, one_pow, pow_two, ← mul_assoc, hinv, one_mul]
  have h : coeff k ((σ₀ - σ₀ ^ 2) * (σ₀⁻¹) ^ 2) ≠ 0 := by
    rw [hid, map_sub, coeff_one, if_neg hk, sub_zero]
    exact hs
  rw [coeff_mul] at h
  obtain ⟨⟨i, j⟩, hij, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he : i + j = k := by simpa using hij
  dsimp only at hnz
  rw [map_sub, square_coeff, square_coeff] at hnz
  have hi : ¬ 2 ∣ i := by
    intro hd
    rw [if_pos hd] at hnz
    obtain ⟨u, rfl⟩ := hd
    simp [double_sigma] at hnz
  have hj : 2 ∣ j := by
    by_contra hd
    rw [if_neg hd, mul_zero] at hnz
    exact hnz rfl
  rw [if_neg hi, sub_zero, if_pos hj] at hnz
  obtain ⟨b, rfl⟩ := odd_square i hi (left_ne_zero_of_mul hnz)
  exact ⟨b, j / 2, by omega, odd_residue b hi, right_ne_zero_of_mul hnz⟩

theorem OMA.solution : OMA.R_oeis_a192628_R1_H1_R1.H2 := by
  intro k hk h3
  obtain ⟨b, m, he, hb, hm⟩ := descend_support k (by omega) hk
  obtain ⟨a, u, hf, ha, hu⟩ := descend_support m (by omega) hm
  -- The second remainder is even, and no positive support exponent is even.
  have hu0 : u = 0 := by
    by_contra h
    obtain ⟨z, w, hg, hz, _⟩ := descend_support u h hu
    omega
  exact ⟨a, b, by omega⟩
