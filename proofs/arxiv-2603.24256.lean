import OMAStatements.S_arxiv_2603_24256

open Complex OMA.S_arxiv_2603_24256
open scoped BigOperators Real

private lemma gammaOpposite (z : ℂ) (hz : z ≠ 0) :
    Gamma z * Gamma (-z) = (π / sin (π * z)) / (-z) := by
  apply (eq_div_iff (neg_ne_zero.mpr hz)).2
  calc
    Gamma z * Gamma (-z) * (-z) = Gamma z * Gamma (-z + 1) := by
      rw [Gamma_add_one (-z) (neg_ne_zero.mpr hz)]
      ring
    _ = π / sin (π * z) := by
      rw [show -z + 1 = 1 - z by ring, Gamma_mul_Gamma_one_sub]

private lemma gammaShifted (z : ℂ) (hz : z ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = z * (π / sin (π * z)) := by
  rw [Gamma_add_one z hz, mul_assoc, show -z + 1 = 1 - z by ring,
    Gamma_mul_Gamma_one_sub]

private lemma sineSign (z : ℂ) (p : ℤ) :
    sin ((-1 : ℂ) ^ p * z) = (-1 : ℂ) ^ p * sin z := by
  rw [neg_one_zpow_eq_ite]
  split <;> simp [Complex.sin_neg]

private lemma sineWeight (m : ℕ) {e : ℂ} (he : e ≠ 0) {x y : ℂ}
    (p f : ℤ) (h : x = (-1 : ℂ) ^ p * y + (f : ℂ) * e) :
    sin (π * ((m : ℂ) / e * x)) =
      (-1 : ℂ) ^ (p + f * (m : ℤ)) * sin (π * ((m : ℂ) / e * y)) := by
  rw [show (π : ℂ) * ((m : ℂ) / e * x) =
      (-1 : ℂ) ^ p * (π * ((m : ℂ) / e * y)) + ((f * (m : ℤ) : ℤ) : ℂ) * π by
    rw [h]
    push_cast
    field_simp [he]]
  rw [Complex.sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow, sineSign,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

private lemma gammaFactor (t a b c d : ℂ) (ht : t ≠ 0)
    (ha : sin (π * (t * a)) ≠ 0) (hb : sin (π * (t * b)) ≠ 0)
    (hc : sin (π * (t * c)) ≠ 0) (hd : sin (π * (t * d)) ≠ 0) :
    t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
      ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
        (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) =
      (sin (π * (t * a)) * sin (π * (t * b))) /
        (sin (π * (t * c)) * sin (π * (t * d))) * (a * b * c * d)⁻¹ := by
  have nonzero (x : ℂ) (hx : sin (π * (t * x)) ≠ 0) : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [gammaOpposite _ (mul_ne_zero ht (nonzero c hc)),
    gammaOpposite _ (mul_ne_zero ht (nonzero d hd)),
    gammaShifted _ (mul_ne_zero ht (nonzero a ha)),
    gammaShifted _ (mul_ne_zero ht (nonzero b hb))]
  field_simp [ht, ha, hb, hc, hd, hpi, nonzero a ha, nonzero b hb, nonzero c hc, nonzero d hd]

private lemma signProduct {ι : Type*} (s : Finset ι) (k : ι → ℤ) :
    (∏ i ∈ s, (-1 : ℂ) ^ k i) = (-1 : ℂ) ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hparts he hpair hs
  let k (i : Fin n) : ℤ := p + q + (f + g) * (parts i : ℤ)
  have pairSign (i : Fin n) :
      sin (π * ((parts i : ℂ) / e * a)) * sin (π * ((parts i : ℂ) / e * b)) =
      (-1 : ℂ) ^ k i *
        (sin (π * ((parts i : ℂ) / e * c)) * sin (π * ((parts i : ℂ) / e * d))) := by
    have hk : k i = (p + f * (parts i : ℤ)) + (q + g * (parts i : ℤ)) := by
      dsimp [k]
      ring
    rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rcases hpair with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [sineWeight (parts i) he p f hp, sineWeight (parts i) he q g hq]
      ring
    · rw [sineWeight (parts i) he p f hp, sineWeight (parts i) he q g hq]
      ring
  have hprod : (∑ i, k i) = (p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ)) := by
    simp [k, Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm]
  unfold edgeFactor
  rw [show (∏ i : Fin n, let t := (parts i : ℂ) / e
      t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1)))) =
      ∏ i : Fin n, (-1 : ℂ) ^ k i * (a * b * c * d)⁻¹ by
    apply Finset.prod_congr rfl
    intro i _
    dsimp
    have ht : (parts i : ℂ) / e ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hparts i))) he
    have ha := hs i a (by simp)
    have hb := hs i b (by simp)
    have hc := hs i c (by simp)
    have hd := hs i d (by simp)
    rw [gammaFactor _ _ _ _ _ ht ha hb hc hd, pairSign i,
      mul_div_cancel_right₀ _ (mul_ne_zero hc hd)]]
  rw [Finset.prod_mul_distrib, signProduct, hprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg,
    zpow_natCast, inv_pow, div_eq_mul_inv]
  ring
