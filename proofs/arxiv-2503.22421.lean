import OMAStatements.S_arxiv_2503_22421

-- Problem: On a property of the polynomials x^n + (1 - x)^n + a^n (arXiv:2503.22421),
-- Theorem 4.3.
-- Credit: @marcusbuffett
--
-- Following the paper: L = x^n + (2 - x)^n + (+-1)^n is in Z[x] and 2^n K(x) = L(2x).
-- Every coefficient of L except the constant one is even and the constant is odd, so L = 1
-- modulo 2; the leading coefficient of L is 2 (n even) or 2n (n odd), which is 2 mod 4.
-- After removing the (odd) content, a factorization A B over Z has a factor with odd leading
-- coefficient whose reduction mod 2 is a unit, hence it is a constant dividing a primitive
-- polynomial, hence a unit. Gauss's lemma gives irreducibility over Q, and the substitution
-- x -> 2x transfers it to K.

namespace OMA.P_arxiv_2503_22421
open Polynomial OMA.S_arxiv_2503_22421

/-- `L = X^n + (2 - X)^n + s` over `ℤ`. -/
noncomputable def L (s : ℤ) (n : ℕ) : ℤ[X] := X ^ n + (C 2 - X) ^ n + C s

theorem coeff_L (s : ℤ) (n k : ℕ) :
    (L s n).coeff k = (if k = n then 1 else 0) + (-1) ^ n * (-2) ^ (n - k) * (n.choose k : ℤ)
      + (if k = 0 then s else 0) := by
  have h : (C 2 - X : ℤ[X]) ^ n = C ((-1) ^ n) * (X + C (-2)) ^ n := by
    rw [C_pow, ← mul_pow]; congr 1; simp only [map_neg, C_1]; ring
  simp only [L, coeff_add, coeff_X_pow, h, coeff_C_mul, coeff_X_add_C_pow, coeff_C]
  ring_nf

/-- The general criterion: an integer polynomial that is `1` mod `2` and whose leading coefficient
is exactly divisible by `2` is irreducible over `ℚ`. -/
theorem odd_factor_unit (Q A B : ℤ[X]) (hQprim : Q.IsPrimitive) (hAB : Q = A * B)
    (hQ : IsUnit (Q.map (Int.castRingHom (ZMod 2))))
    (hA : ¬ (2 : ℤ) ∣ A.leadingCoeff) : IsUnit A := by
  have hmap : Q.map (Int.castRingHom (ZMod 2)) =
      A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) := by
    rw [hAB, Polynomial.map_mul]
  have hAu : IsUnit (A.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap] at hQ; exact isUnit_of_mul_isUnit_left hQ
  have hne : (Int.castRingHom (ZMod 2)) A.leadingCoeff ≠ 0 := by
    rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hA
  have hd : A.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero _ hne]
    exact natDegree_eq_zero_of_isUnit hAu
  rw [eq_C_of_natDegree_eq_zero hd] at hAB ⊢
  exact isUnit_C.mpr (hQprim _ ⟨B, hAB⟩)

/-- The general criterion: an integer polynomial that is `1` mod `2` and whose leading coefficient
is `2` mod `4` is irreducible over `ℚ`. -/
theorem crit (P : ℤ[X]) (hP : P.map (Int.castRingHom (ZMod 2)) = 1)
    (hdeg : 1 ≤ P.natDegree) (hlead : P.leadingCoeff % 4 = 2) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  have hQprim := P.isPrimitive_primPart
  have hPQ := P.eq_C_content_mul_primPart
  generalize P.content = c at hPQ
  generalize P.primPart = Q at hPQ hQprim
  subst hPQ
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hdeg
  have hdegQ : 1 ≤ Q.natDegree := by rwa [natDegree_C_mul hc0] at hdeg
  have hleadQ : (C c * Q).leadingCoeff = c * Q.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
  have hQu : IsUnit (Q.map (Int.castRingHom (ZMod 2))) := by
    rw [Polynomial.map_mul, Polynomial.map_C] at hP
    exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hP⟩
  have hQirr : Irreducible Q := by
    refine irreducible_iff.mpr ⟨fun h => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit h; omega
    · by_cases hA : (2 : ℤ) ∣ A.leadingCoeff
      · by_cases hB : (2 : ℤ) ∣ B.leadingCoeff
        · exfalso
          obtain ⟨a, ha⟩ := hA
          obtain ⟨b, hb⟩ := hB
          have : (C c * Q).leadingCoeff = 4 * (c * a * b) := by
            rw [hleadQ, hAB, leadingCoeff_mul, ha, hb]; ring
          rw [this] at hlead
          omega
        · exact Or.inr (odd_factor_unit Q B A hQprim (by rw [hAB, mul_comm]) hQu hB)
      · exact Or.inl (odd_factor_unit Q A B hQprim hAB hQu hA)
  rw [Polynomial.map_mul, Polynomial.map_C, irreducible_isUnit_mul]
  · rw [← algebraMap_int_eq]
    exact (hQprim.irreducible_iff_irreducible_map_fraction_map).mp hQirr
  · exact isUnit_C.mpr (Ne.isUnit (by simpa using hc0))

theorem L_mod2 (s : ℤ) (hs : s % 2 = 1) (n : ℕ) (hn : 1 ≤ n) :
    (L s n).map (Int.castRingHom (ZMod 2)) = 1 := by
  have hs' : (Int.castRingHom (ZMod 2)) s = 1 := by
    rw [eq_intCast, ← ZMod.intCast_mod]; norm_num [hs]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  simp only [L, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  rw [h2, hs', map_zero, zero_sub, CharTwo.neg_eq, CharTwo.add_self_eq_zero, zero_add, map_one]

theorem L_deg_lead (s : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (L s n).natDegree ∧ (L s n).leadingCoeff % 4 = 2 := by
  have hzero : ∀ N, n < N → (L s n).coeff N = 0 := by
    intro N hN
    rw [coeff_L, if_neg (by omega), if_neg (by omega), Nat.choose_eq_zero_of_lt hN]
    simp
  rcases Nat.even_or_odd n with he | ho
  · have hc : (L s n).coeff n = 2 := by
      rw [coeff_L, if_pos rfl, if_neg (by omega), Nat.sub_self, Nat.choose_self, he.neg_one_pow]
      norm_num
    have hd : (L s n).natDegree = n :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hzero)
        (by rw [hc]; norm_num)
    refine ⟨by omega, ?_⟩
    rw [leadingCoeff, hd, hc]; norm_num
  · have hcn : (L s n).coeff n = 0 := by
      rw [coeff_L, if_pos rfl, if_neg (by omega), Nat.sub_self, Nat.choose_self, ho.neg_one_pow]
      norm_num
    have hc : (L s n).coeff (n - 1) = 2 * n := by
      rw [coeff_L, if_neg (by omega), if_neg (by omega), ho.neg_one_pow,
        show n - (n - 1) = 1 by omega, Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
      ring
    have hle : (L s n).natDegree ≤ n - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge n N with h | h
      · exact hzero N h
      · rw [show N = n by omega]; exact hcn
    have hd : (L s n).natDegree = n - 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; positivity)
    refine ⟨by omega, ?_⟩
    rw [leadingCoeff, hd, hc]
    obtain ⟨m, rfl⟩ := ho
    push_cast; omega

theorem neg_one_pow_mod (n : ℕ) : ((-1 : ℤ) ^ n) % 2 = 1 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]; rfl
  · rw [ho.neg_one_pow]; rfl

theorem K_irr (s : ℤ) (hs : s % 2 = 1) (a : ℚ) (n : ℕ) (hn : 2 ≤ n)
    (ha : (s : ℚ) = 2 ^ n * a ^ n) : Irreducible (K a n) := by
  have h1 := crit (L s n) (L_mod2 s hs n (by omega)) (L_deg_lead s n hn).1 (L_deg_lead s n hn).2
  haveI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  rw [← MulEquiv.irreducible_iff (algEquivCMulXAddC (2 : ℚ) 0)] at h1
  have e : algEquivCMulXAddC (2 : ℚ) 0 ((L s n).map (Int.castRingHom ℚ)) =
      C ((2 : ℚ) ^ n) * K a n := by
    have hm : (L s n).map (Int.castRingHom ℚ) = X ^ n + (C (2 : ℚ) - X) ^ n + C (s : ℚ) := by
      simp only [L, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      simp only [eq_intCast, Int.cast_ofNat]
    rw [algEquivCMulXAddC_apply, hm]
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, map_zero, add_zero, algebraMap_eq]
    rw [ha, map_mul, map_pow, map_pow]
    simp only [K, map_pow]
    rw [show (C 2 - C 2 * X : ℚ[X]) = C 2 * (1 - X) by ring]
    simp only [mul_pow]
    ring
  rw [e, irreducible_isUnit_mul] at h1
  · exact h1
  · exact isUnit_C.mpr (Ne.isUnit (by positivity))

theorem main_proof :
    ∀ n : ℕ, 2 ≤ n → Irreducible (K (1 / 2) n) ∧ Irreducible (K (-1 / 2) n) := by
  intro n hn
  refine ⟨K_irr 1 rfl (1 / 2) n hn ?_, K_irr ((-1) ^ n) (neg_one_pow_mod n) (-1 / 2) n hn ?_⟩
  · rw [← mul_pow]; norm_num
  · rw [← mul_pow]; push_cast; norm_num

end OMA.P_arxiv_2503_22421


theorem OMA.solution : type_of% @OMA.S_arxiv_2503_22421.main :=
  OMA.P_arxiv_2503_22421.main_proof
