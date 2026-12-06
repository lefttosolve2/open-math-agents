import OMAReductions.R_mo_234062_R1

/-!
The reciprocal-radius argument follows @survexman's note #801777 on
mo-234062. We use inverse powers to construct an explicit right inverse
for a square matrix of powers. The diagonal of the reverse product then
determines every weight, without a distinctness assumption on the points.
-/
-- Credit: @manolosake
-- uses note #801777

open OMA.S_mo_234062 OMA.R_mo_234062_R1
open scoped ComplexConjugate

/-- The binomial coefficients pair up under reversal of the summation range. -/
private lemma reflectCoeff {N k : ℕ} (hk : k < N) {s : ℝ} (hs : 0 < s) :
    (∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) *
        (s⁻¹) ^ (N - 1 - k - q)) * s ^ (N - 1) =
    (∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) *
        s ^ (N - 1 - k - q)) * s ^ k := by
  conv_rhs => rw [← Finset.sum_range_reflect]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  have h1 : (N - 1).choose (N - k - 1 - q) = (N - 1).choose (k + q) := by
    rw [show N - k - 1 - q = N - 1 - (k + q) by omega, Nat.choose_symm (by omega)]
  have h2 : (N - 1).choose (k + (N - k - 1 - q)) = (N - 1).choose q := by
    rw [show k + (N - k - 1 - q) = N - 1 - q by omega, Nat.choose_symm (by omega)]
  have he : (s⁻¹) ^ (N - 1 - k - q) * s ^ (N - 1) = s ^ q * s ^ k := by
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hs.ne'), ← pow_add, ← pow_add]
    congr 1
    omega
  rw [h1, h2, show N - 1 - k - (N - k - 1 - q) = q by omega, mul_assoc _ _ (s ^ (N - 1)), he]
  ring

private lemma equalWeights {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) (w : Fin N → ℝ)
    (s : ℝ) (hs : 0 < s) (hw : ∀ j, 0 < w j) (hz : ∀ j, Complex.normSq (z j) = s)
    (hm : ∀ k : ℕ, 0 < k → k < N → ∑ j, (w j : ℂ) * z j ^ k = 0) :
    ∀ i j, w i = w j := by
  let W : ℂ := ∑ j, (w j : ℂ)
  have hW : W ≠ 0 := by
    have hpos : 0 < ∑ j, w j :=
      Finset.sum_pos (fun j _ => hw j) ⟨⟨0,hN⟩, Finset.mem_univ _⟩
    simpa [W] using (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hn (j) : z j ≠ 0 := by
    intro he
    have := hz j
    rw [he, map_zero] at this
    exact hs.ne this
  have hinv (k : ℕ) (hk : 0 < k) (hkn : k < N) :
      ∑ j, (w j : ℂ) * (z j)⁻¹ ^ k = 0 := by
    have hi (j) : (z j)⁻¹ = conj (z j) / (s : ℂ) := by
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hs.ne')).mpr
      rw [← hz j, ← Complex.mul_conj, inv_mul_cancel_left₀ (hn j)]
    have hc := congrArg (starRingEnd ℂ) (hm k hk hkn)
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, map_zero] at hc
    simp only [hi, div_pow, ← mul_div_assoc, ← Finset.sum_div, hc, zero_div]
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k j => z j ^ k.val
  let B : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun j l => (w j : ℂ) * (z j)⁻¹ ^ l.val / W
  have hAB : A * B = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A, B, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
    have reorder (j) : z j ^ k.val * ((w j : ℂ) * (z j)⁻¹ ^ l.val) =
        (w j : ℂ) * (z j ^ k.val * (z j)⁻¹ ^ l.val) := by ring
    simp only [reorder]
    split
    next he =>
      subst l
      simp only [← mul_pow, mul_inv_cancel₀ (hn _), one_pow, mul_one]
      exact div_self hW
    next he =>
      apply (div_eq_zero_iff).mpr
      left
      rcases lt_or_gt_of_ne he with hlt | hgt
      · have e (j) : z j ^ k.val * (z j)⁻¹ ^ l.val = (z j)⁻¹ ^ (l.val - k.val) := by
          conv_lhs => rhs; rw [← Nat.add_sub_of_le hlt.le, pow_add]
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hn j), one_pow, one_mul]
        simp only [e]
        exact hinv _ (by omega) (by omega)
      · have e (j) : z j ^ k.val * (z j)⁻¹ ^ l.val = z j ^ (k.val - l.val) := by
          conv_lhs => lhs; rw [← Nat.sub_add_cancel hgt.le, pow_add]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hn j), one_pow, mul_one]
        simp only [e]
        exact hm _ (by omega) (by omega)
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have diag (j : Fin N) : (N : ℂ) * ((w j : ℂ) / W) = 1 := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j j) hBA
    rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl] at h
    simpa only [A, B, Matrix.of_apply, div_mul_eq_mul_div, mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (hn j), one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  intro i j
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact Complex.ofReal_injective ((div_left_inj' hW).mp
    (mul_left_cancel₀ hNc ((diag i).trans (diag j).symm)))

theorem OMA.solution : OMA.R_mo_234062_R1.H2 := by
  intro N hN a s hs hm hr
  classical
  let z := fun j => if Complex.normSq (a j) = s then a j else (s : ℂ) * a j
  let w := fun j => if Complex.normSq (a j) = s then s ^ (N - 1) else 1
  have hw (j) : 0 < w j := by dsimp [w]; split <;> positivity
  have hz (j) : Complex.normSq (z j) = s := by
    dsimp [z]
    split
    · assumption
    next hj =>
      rw [Complex.normSq_mul, Complex.normSq_ofReal, (hr j).resolve_left hj,
        mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have moments (k : ℕ) (hk : 0 < k) (hkn : k < N) :
      ∑ j, (w j : ℂ) * z j ^ k = 0 := by
    let F := fun r : ℝ => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * r ^ (N - 1 - k - q)
    have hf : 0 < F s := coeff_pos hkn s hs.le
    have hsum : ∑ j, (F (Complex.normSq (a j)) : ℂ) * a j ^ k = 0 := by
      unfold F
      push_cast
      simp only [Finset.sum_mul]
      exact hm k hk hkn
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hf.ne')
    rw [mul_zero, ← mul_zero ((s : ℂ) ^ (N - 1)), ← hsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Complex.normSq (a j) = s
    · simp only [z, w, if_pos h, h, Complex.ofReal_pow]
      ring
    · have he : F (s⁻¹) * s ^ (N - 1) = F s * s ^ k := reflectCoeff hkn hs
      have hc := congrArg Complex.ofReal he
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow] at hc
      simp only [z, w, if_neg h, (hr j).resolve_left h, Complex.ofReal_one, one_mul, mul_pow]
      linear_combination -(a j ^ k) * hc
  have eq := equalWeights (by omega) z w s hs hw hz moments
  intro i j
  by_cases he : s = 1
  · simp [he] at hr
    exact (hr i).trans (hr j).symm
  have hpow : s ^ (N - 1) ≠ 1 := by
    intro heq
    exact he ((pow_left_inj₀ hs.le (by norm_num : (0 : ℝ) ≤ 1)
      (show N - 1 ≠ 0 by omega)).mp (by simpa using heq))
  have same := eq i j
  by_cases hi : Complex.normSq (a i) = s <;> by_cases hj : Complex.normSq (a j) = s
  · exact hi.trans hj.symm
  · exact (hpow (by simpa only [w, if_pos hi, if_neg hj] using same)).elim
  · exact (hpow (by simpa only [w, if_neg hi, if_pos hj] using same.symm)).elim
  · exact ((hr i).resolve_left hi).trans ((hr j).resolve_left hj).symm
