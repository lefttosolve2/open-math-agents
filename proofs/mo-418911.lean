import OMAStatements.S_mo_418911

/- Crux. For every algebraically closed field K and every Weierstrass curve
   W over K, if ∀ x y : K, W.toAffine.Equation x y → W.toAffine.Nonsingular x y,
   then W.Δ ≠ 0. -/

open OMA.S_mo_418911 Polynomial WeierstrassCurve

private lemma cubic_singular_of_discriminant_zero {K : Type*} [Field K] [IsAlgClosed K]
    {a b c d : K} (ha : a ≠ 0) (h2 : (2 : K) ≠ 0)
    (hΔ : b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
      18 * a * b * c * d = 0) :
    ∃ x : K, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ∧
      3 * a * x ^ 2 + 2 * b * x + c = 0 := by
  let f := C a * X ^ 3 + C b * X ^ 2 + C c * X ^ 1 + C d
  have hcoeff : f.coeff 3 = a := by
    norm_num [f, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_X]
  have hdegree : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    have hle : 3 ≤ f.natDegree := le_natDegree_of_ne_zero (by simpa [hcoeff] using ha)
    exact (lt_of_lt_of_le (by decide : 0 < 3) hle).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdegree
  have hr : a * r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
    simpa [f, IsRoot] using hr
  -- Factor the cubic at r and compute the discriminant of the quadratic factor.
  let s := b + a * r
  let t := c + s * r
  have hfactor (x : K) :
      a * x ^ 3 + b * x ^ 2 + c * x + d = (x - r) * (a * x ^ 2 + s * x + t) := by
    dsimp [s, t]
    linear_combination hr
  have hderivative (x : K) :
      3 * a * x ^ 2 + 2 * b * x + c =
        a * x ^ 2 + s * x + t + (x - r) * (2 * a * x + s) := by
    dsimp [s, t]
    ring
  have hproduct : (a * r ^ 2 + s * r + t) ^ 2 * (s ^ 2 - 4 * a * t) = 0 := by
    rw [← hΔ, show d = -(a * r ^ 3 + b * r ^ 2 + c * r) by linear_combination hr]
    dsimp [s, t]
    ring
  rcases mul_eq_zero.mp hproduct with hr₂ | hs
  · have hr₂ := eq_zero_of_pow_eq_zero hr₂
    exact ⟨r, hr, by simp [hderivative, hr₂]⟩
  · let x := -s / (2 * a)
    have hx : 2 * a * x + s = 0 := by
      dsimp [x]
      rw [mul_comm (2 * a), div_mul_cancel₀ _ (mul_ne_zero h2 ha), neg_add_cancel]
    have hq : a * x ^ 2 + s * x + t = 0 := by
      have h4 : (4 : K) * a ≠ 0 := by
        rw [show (4 : K) = 2 * 2 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 h2) ha
      apply (mul_eq_zero.mp ?_).resolve_left h4
      linear_combination (2 * a * x + s) * hx - hs
    exact ⟨x, by simp [hfactor, hq], by simp [hderivative, hq, hx]⟩

private lemma discriminant_ne_zero_of_smooth_of_two_ne_zero {K : Type*}
    [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    (h : ∀ x y : K, W.toAffine.Equation x y → W.toAffine.Nonsingular x y) :
    W.Δ ≠ 0 := by
  intro hΔ
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hd : W.b₂ ^ 2 * (2 * W.b₄) ^ 2 - 4 * 4 * (2 * W.b₄) ^ 3 -
      4 * W.b₂ ^ 3 * W.b₆ - 27 * 4 ^ 2 * W.b₆ ^ 2 +
        18 * 4 * W.b₂ * (2 * W.b₄) * W.b₆ = 0 := by
    unfold Δ at hΔ
    linear_combination 16 * hΔ + 4 * W.b₂ ^ 2 * W.b_relation
  obtain ⟨x, hx, hx'⟩ := cubic_singular_of_discriminant_zero h4 h2 hd
  -- Recover the singular point by completing the square in y.
  let y := -(W.a₁ * x + W.a₃) / 2
  have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by
    dsimp [y]
    rw [mul_comm (2 : K), div_mul_cancel₀ _ h2]
    ring
  have he : W.toAffine.Equation x y := by
    rw [Affine.equation_iff']
    apply (mul_eq_zero.mp ?_).resolve_left h4
    simp only [b₂, b₄, b₆] at hx
    change 4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0
    linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - hx
  have hX : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h4
    simp only [b₂, b₄] at hx'
    linear_combination 2 * W.a₁ * hy - hx'
  have hn := ((Affine.nonsingular_iff' x y).mp (h x y he)).2
  exact hn.elim (fun hn => hn hX) (fun hn => hn hy)

private lemma discriminant_ne_zero_of_smooth_of_two_eq_zero {K : Type*}
    [Field K] [IsAlgClosed K] (h2 : (2 : K) = 0) (W : WeierstrassCurve K)
    (h : ∀ x y : K, W.toAffine.Equation x y → W.toAffine.Nonsingular x y) :
    W.Δ ≠ 0 := by
  intro hΔ
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  have h3 : (3 : K) = 1 := by linear_combination h2
  by_cases ha : W.a₁ = 0
  · have ha₃ : W.a₃ = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 4)
      simpa [Δ_of_char_two, ha] using hΔ
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by decide)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (n := 2) (by decide)
    have he : W.toAffine.Equation x y := by
      simpa [Affine.equation_iff, ha, ha₃] using hy
    have hn := ((Affine.nonsingular_iff' x y).mp (h x y he)).2
    simpa [ha, ha₃, h2, h3, hx, ← two_mul] using hn
  · -- Translate the common zero of the partial derivatives to the origin.
    let r := -W.a₃ / W.a₁
    let t := (r ^ 2 + W.a₄) / W.a₁
    let C : VariableChange K := ⟨1, r, 0, t⟩
    have hr : W.a₁ * r + W.a₃ = 0 := by
      dsimp [r]
      rw [mul_comm W.a₁, div_mul_cancel₀ _ ha, neg_add_cancel]
    have ht : W.a₁ * t = r ^ 2 + W.a₄ := by
      dsimp [t]
      rw [mul_comm W.a₁, div_mul_cancel₀ _ ha]
    have ha₁' : (C • W).a₁ = W.a₁ := by
      simp [C, variableChange_a₁]
    have ha₃' : (C • W).a₃ = 0 := by
      simp [C, variableChange_a₃, h2]
      linear_combination hr
    have ha₄' : (C • W).a₄ = 0 := by
      simp [C, variableChange_a₄, h2, h3]
      linear_combination -ht
    have hΔ' : (C • W).Δ = 0 := by simp [variableChange_Δ, hΔ]
    have ha₆' : (C • W).a₆ = 0 := by
      have hp : W.a₁ ^ 4 * (W.a₁ ^ 2 * (C • W).a₆) = 0 := by
        simpa [Δ_of_char_two, b₈_of_char_two, ha₁', ha₃', ha₄'] using hΔ'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ha))).resolve_left
        (pow_ne_zero _ ha)
    have he : (C • W).toAffine.Equation 0 0 := by
      simp [Affine.equation_iff, ha₆']
    have hn : (C • W).toAffine.Nonsingular 0 0 := by
      apply (Affine.nonsingular_iff_variableChange (W := W.toAffine) r t).mp
      exact h r t ((Affine.equation_iff_variableChange (W := W.toAffine) r t).mpr he)
    simpa [Affine.nonsingular_iff', ha₃', ha₄'] using hn.2

private theorem discriminant_ne_zero_of_smooth {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K)
    (h : ∀ x y : K, W.toAffine.Equation x y → W.toAffine.Nonsingular x y) :
    W.Δ ≠ 0 := by
  by_cases h2 : (2 : K) = 0
  · exact discriminant_ne_zero_of_smooth_of_two_eq_zero h2 W h
  · exact discriminant_ne_zero_of_smooth_of_two_ne_zero h2 W h

theorem OMA.solution : type_of% @OMA.S_mo_418911.main := by
  intro p _ _ W h
  have hΔ := discriminant_ne_zero_of_smooth (geometricReduction p W) h.1
  have hu : IsUnit W.Δ := (IsLocalRing.residue_ne_zero_iff_isUnit W.Δ).mp (by
    intro hz
    exact hΔ (by simp [geometricReduction, WeierstrassCurve.map_Δ, hz]))
  exact (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mp hu
