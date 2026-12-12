import OMAReductions.R_oeis_a192628_R1_H1_R1

-- Credit: @chaselario
-- Direct dissection modulo four: for D = σ - σ² and F = 1/σ,
-- F = 1 + D + D³F⁴. The last summand lives in the 3 mod 4 class.
open PowerSeries Finset
open OMA.S_oeis_a192628 renaming Sigma → σ₀

private lemma remove_two_part (e m : ℕ) (hm : ¬ 2 ∣ m) :
    coeff (2 ^ e * m) σ₀ = coeff m σ₀ := by
  have hm0 : m ≠ 0 := by omega
  have h : Nat.Coprime (2 ^ e) m := (Nat.prime_two.coprime_iff_not_dvd.mpr hm).pow_left e
  have hs : ((ArithmeticFunction.sigma 1 (2 ^ e) : ℕ) : ZMod 2) = 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.cast_sum]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos e))]
    · simp
    · intro i _ hi
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_pow hi]
  simp only [σ₀, coeff_mk, if_neg hm0, if_neg (show 2 ^ e * m ≠ 0 by positivity),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, hs, one_mul]

-- At an odd index the Euler factor for p is the parity of vₚ(n)+1.
-- Thus every prime exponent of a nonzero coefficient must be even.
private lemma square_at_odd (n : ℕ) (hn : ¬ 2 ∣ n) (hc : coeff n σ₀ ≠ 0) :
    n % 8 = 1 ∧ IsSquare n := by
  have hn0 : n ≠ 0 := by omega
  rw [σ₀, coeff_mk, if_neg hn0,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0,
    Nat.cast_prod] at hc
  have he : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p := by
    intro p hp
    have hp1 : (p : ZMod 2) = 1 := by
      apply (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide)
      intro h
      exact hn (dvd_trans ((ZMod.natCast_eq_zero_iff p 2).mp h)
        (Nat.mem_primeFactors.mp hp).2.1)
    have hterm := (Finset.prod_ne_zero_iff.mp hc) p hp
    simp only [Nat.cast_sum, Nat.cast_pow, hp1, one_pow, Finset.sum_const, card_range,
      nsmul_eq_mul, mul_one] at hterm
    have ho : ¬ 2 ∣ n.factorization p + 1 :=
      fun h => hterm ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    omega
  let b := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hb : n = b ^ 2 := by
    refine (Nat.prod_primeFactors_pow_factorization hn0).trans ?_
    unfold b
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (he p hp)]
  have hodd : ¬ 2 ∣ b := fun h => hn (by rw [hb, pow_two]; exact dvd_mul_of_dvd_left h _)
  refine ⟨?_, b, by rw [hb, pow_two]⟩
  have h : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rw [hb, Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h]

private lemma frob (f : PowerSeries (ZMod 2)) :
    f ^ 2 = PowerSeries.expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (σ := Unit) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  exact h.symm

private noncomputable def D : PowerSeries (ZMod 2) := σ₀ - σ₀ ^ 2

private lemma first_class (n : ℕ) (hc : coeff n D ≠ 0) : n % 8 = 1 ∧ IsSquare n := by
  rw [D, map_sub, frob, coeff_expand] at hc
  by_cases hn : 2 ∣ n
  · obtain ⟨u, rfl⟩ := hn
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)] at hc
    by_cases h : u = 0
    · subst u
      exact (hc (sub_self _)).elim
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h 2 (by decide)
    rw [← mul_assoc, ← pow_succ', remove_two_part _ _ hm, remove_two_part _ _ hm] at hc
    exact (hc (sub_self _)).elim
  rw [if_neg hn, sub_zero] at hc
  exact square_at_odd n hn hc

-- A product of series supported in fixed residue classes has support
-- in their sum. We only need the modulus four case.
private def supported (f : PowerSeries (ZMod 2)) (r : ℕ) : Prop :=
  ∀ n : ℕ, coeff n f ≠ 0 → n % 4 = r % 4

private lemma supported_mul {f g : PowerSeries (ZMod 2)} {i j : ℕ}
    (hf : supported f i) (hg : supported g j) : supported (f * g) (i + j) := by
  intro n h
  rw [coeff_mul] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he : p.1 + p.2 = n := by simpa using hp
  rw [← he, Nat.add_mod, hf _ (left_ne_zero_of_mul hne), hg _ (right_ne_zero_of_mul hne),
    ← Nat.add_mod]

private lemma tail_class : supported (D ^ 3 * (σ₀⁻¹) ^ 4) 3 := by
  have hd : supported D 1 := by
    intro n h
    have := (first_class n h).1
    omega
  have hf : supported ((σ₀⁻¹) ^ 4) 0 := by
    intro n h
    rw [show (σ₀⁻¹) ^ 4 = ((σ₀⁻¹) ^ 2) ^ 2 by ring, frob, frob, coeff_expand,
      coeff_expand] at h
    split_ifs at h <;> first | contradiction | omega
  rw [pow_succ, pow_two]
  exact supported_mul (supported_mul (supported_mul hd hd) hd) hf

private lemma dissect : σ₀⁻¹ = 1 + D + D ^ 3 * (σ₀⁻¹) ^ 4 := by
  have hinv : σ₀ * σ₀⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff_apply, σ₀, coeff_mk]
    simp
  have h : σ₀⁻¹ = 1 + D * (σ₀⁻¹) ^ 2 := by
    rw [D, sub_mul, ← mul_pow, hinv, one_pow, pow_two, ← mul_assoc, hinv, one_mul]
    ring
  have hsq : (σ₀⁻¹) ^ 2 = 1 + D ^ 2 * (σ₀⁻¹) ^ 4 := by
    calc
      _ = PowerSeries.expand 2 (by decide) (1 + D * (σ₀⁻¹) ^ 2) := by
        exact (frob _).trans (congrArg _ h)
      _ = _ := by rw [map_add, map_one, map_mul, ← frob, ← frob, ← pow_mul]
  exact h.trans (by rw [hsq]; ring)

theorem OMA.solution : OMA.R_oeis_a192628_R1_H1_R1.H1 := by
  intro n hn
  by_cases h0 : n = 0
  · exact Or.inl h0
  by_cases h3 : n % 4 = 3
  · exact Or.inr (Or.inr h3)
  have htail : coeff n (D ^ 3 * (σ₀⁻¹) ^ 4) = 0 := by
    by_contra h
    exact h3 (tail_class n h)
  apply Or.inr
  apply Or.inl
  apply first_class
  change coeff n (σ₀⁻¹) ≠ 0 at hn
  rw [dissect, map_add, map_add, coeff_one, if_neg h0, htail, zero_add, add_zero] at hn
  exact hn
