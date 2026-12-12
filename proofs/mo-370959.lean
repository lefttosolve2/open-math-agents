import OMAStatements.S_mo_370959

/-!
# Proof of MO 370959: Toric GIT Quotient of A^6 by (C*)^3

Proves `OMA.S_mo_370959.main`, completely determining the affine GIT quotient `𝔸^6 //_0 G ≅ 𝔸^1`,
the positive-chamber semistable locus `𝔸^6 \ Z` and its 7-monomial cover, exact finite stabilizer
orders `(1, 2, 3)` on `𝔸^6 \ Z`, exact `ℂ`-algebra isomorphisms for all 7 affine GIT charts
(`𝔸^3`, three copies of `𝔸^3 / μ_2`, and three copies of `{u v = w^3} × 𝔸^1`), the simplicial
toric fan `Σ` in `ℤ^3` with exact half-space support `{v_0 + v_1 + v_2 ≥ 0}`, and the general
fiber `ℙ^2 / μ_3` of `y_0 y_1 y_2 : (𝔸^6 \ Z) / G → 𝔸^1`.
-/

namespace OMA.P_mo_370959

open OMA.S_mo_370959

private abbrev R6 := MvPolynomial (Fin 6) ℂ

/-! ### Section 1: Basic helpers, group action, and semi-invariant weights -/

@[local simp]
private lemma aeval_varX (p : A6) (i : Fin 3) :
    MvPolynomial.aeval (coordA6 p) (varX i) = p.1 i := by
  fin_cases i <;> simp [varX, coordA6]

@[local simp]
private lemma aeval_varY (p : A6) (i : Fin 3) :
    MvPolynomial.aeval (coordA6 p) (varY i) = p.2 i := by
  fin_cases i <;> simp [varY, coordA6]

@[local simp]
private lemma eval_varX (p : A6) (i : Fin 3) :
    MvPolynomial.eval (coordA6 p) (varX i) = p.1 i :=
  aeval_varX p i

@[local simp]
private lemma eval_varY (p : A6) (i : Fin 3) :
    MvPolynomial.eval (coordA6 p) (varY i) = p.2 i :=
  aeval_varY p i

private noncomputable def mkExp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma mkExp3_0 (a b c : ℕ) : mkExp3 a b c 0 = a := by simp [mkExp3]
private lemma mkExp3_1 (a b c : ℕ) : mkExp3 a b c 1 = b := by simp [mkExp3]
private lemma mkExp3_2 (a b c : ℕ) : mkExp3 a b c 2 = c := by simp [mkExp3]

private noncomputable def mkExp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

private lemma mkExp4_0 (a b c d : ℕ) : mkExp4 a b c d 0 = a := by simp [mkExp4]
private lemma mkExp4_1 (a b c d : ℕ) : mkExp4 a b c d 1 = b := by simp [mkExp4]
private lemma mkExp4_2 (a b c d : ℕ) : mkExp4 a b c d 2 = c := by simp [mkExp4]
private lemma mkExp4_3 (a b c d : ℕ) : mkExp4 a b c d 3 = d := by simp [mkExp4]

private noncomputable def mkExp6 (a0 a1 a2 b0 b1 b2 : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 a0 + Finsupp.single 1 a1 + Finsupp.single 2 a2 +
  Finsupp.single 3 b0 + Finsupp.single 4 b1 + Finsupp.single 5 b2

private lemma mkExp6_0 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 0 = a0 := by
  simp [mkExp6]
private lemma mkExp6_1 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 1 = a1 := by
  simp [mkExp6]
private lemma mkExp6_2 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 2 = a2 := by
  simp [mkExp6]
private lemma mkExp6_3 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 3 = b0 := by
  simp [mkExp6]
private lemma mkExp6_4 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 4 = b1 := by
  simp [mkExp6]
private lemma mkExp6_5 (a0 a1 a2 b0 b1 b2 : ℕ) : mkExp6 a0 a1 a2 b0 b1 b2 5 = b2 := by
  simp [mkExp6]

private def weight : Fin 6 → Fin 3 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![2, -1, -1]
  | ⟨4, _⟩ => ![-1, 2, -1]
  | ⟨5, _⟩ => ![-1, -1, 2]

private def monWeight (m : Fin 6 →₀ ℕ) (i : Fin 3) : ℤ :=
  ∑ j : Fin 6, (m j : ℤ) * weight j i

private lemma monWeight_0 (m : Fin 6 →₀ ℕ) :
    monWeight m 0 = (m 0 : ℤ) + 2 * (m 3 : ℤ) - (m 4 : ℤ) - (m 5 : ℤ) := by
  simp [monWeight, Fin.sum_univ_six, weight]; ring

private lemma monWeight_1 (m : Fin 6 →₀ ℕ) :
    monWeight m 1 = (m 1 : ℤ) - (m 3 : ℤ) + 2 * (m 4 : ℤ) - (m 5 : ℤ) := by
  simp [monWeight, Fin.sum_univ_six, weight]; ring

private lemma monWeight_2 (m : Fin 6 →₀ ℕ) :
    monWeight m 2 = (m 2 : ℤ) - (m 3 : ℤ) - (m 4 : ℤ) + 2 * (m 5 : ℤ) := by
  simp [monWeight, Fin.sum_univ_six, weight]; ring

lemma torusAct_one (p : A6) : torusAct 1 p = p := by
  ext i <;> simp [torusAct]

lemma torusAct_mul (g h : G) (p : A6) :
    torusAct (g * h) p = torusAct g (torusAct h p) := by
  ext i
  · simp [torusAct]; ring
  · simp [torusAct]; ring

lemma torusAct_prod_y (g : G) (p : A6) :
    (torusAct g p).2 0 * (torusAct g p).2 1 * (torusAct g p).2 2 =
      p.2 0 * p.2 1 * p.2 2 := by
  have h0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
  simp only [torusAct]
  change ((g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) * p.2 0) *
    ((g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) * p.2 1) *
    ((g 2 : ℂ) ^ 2 / ((g 0 : ℂ) * (g 1 : ℂ)) * p.2 2) = p.2 0 * p.2 1 * p.2 2
  field_simp

private def uncoordA6 (v : Fin 6 → ℂ) : A6 :=
  (![v 0, v 1, v 2], ![v 3, v 4, v 5])

private lemma coordA6_uncoordA6 (v : Fin 6 → ℂ) : coordA6 (uncoordA6 v) = v := by
  funext j; fin_cases j <;> rfl

private lemma aeval_eq_eval {σ : Type*} (v : σ → ℂ) (f : MvPolynomial σ ℂ) :
    MvPolynomial.aeval v f = MvPolynomial.eval v f := rfl

private lemma aeval_coordA6_torusAct_monomial (g : G) (p : A6) (m : Fin 6 →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (coordA6 (torusAct g p)) (MvPolynomial.monomial m c) =
      (∏ i : Fin 3, (g i : ℂ) ^ (monWeight m i)) *
        MvPolynomial.aeval (coordA6 p) (MvPolynomial.monomial m c) := by
  have h0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_six, Fin.prod_univ_three, coordA6, torusAct,
    monWeight_0, monWeight_1, monWeight_2]
  change c * (((g 0 : ℂ) * p.1 0) ^ m 0 * ((g 1 : ℂ) * p.1 1) ^ m 1 *
      ((g 2 : ℂ) * p.1 2) ^ m 2 *
      ((g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) * p.2 0) ^ m 3 *
      ((g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) * p.2 1) ^ m 4 *
      ((g 2 : ℂ) ^ 2 / ((g 0 : ℂ) * (g 1 : ℂ)) * p.2 2) ^ m 5) =
    (g 0 : ℂ) ^ ((m 0 : ℤ) + 2 * (m 3 : ℤ) - (m 4 : ℤ) - (m 5 : ℤ)) *
    (g 1 : ℂ) ^ ((m 1 : ℤ) - (m 3 : ℤ) + 2 * (m 4 : ℤ) - (m 5 : ℤ)) *
    (g 2 : ℂ) ^ ((m 2 : ℤ) - (m 3 : ℤ) - (m 4 : ℤ) + 2 * (m 5 : ℤ)) *
    (c * (p.1 0 ^ m 0 * p.1 1 ^ m 1 * p.1 2 ^ m 2 *
      p.2 0 ^ m 3 * p.2 1 ^ m 4 * p.2 2 ^ m 5))
  simp only [mul_pow, div_pow, ← pow_mul]
  have z0 : (g 0 : ℂ) ^ ((m 0 : ℤ) + 2 * (m 3 : ℤ) - (m 4 : ℤ) - (m 5 : ℤ)) =
      (g 0 : ℂ) ^ m 0 * (g 0 : ℂ) ^ (2 * m 3) / ((g 0 : ℂ) ^ m 4 * (g 0 : ℂ) ^ m 5) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ h0,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    have : (2 : ℤ) * (m 3 : ℤ) = ((2 * m 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; field_simp
  have z1 : (g 1 : ℂ) ^ ((m 1 : ℤ) - (m 3 : ℤ) + 2 * (m 4 : ℤ) - (m 5 : ℤ)) =
      (g 1 : ℂ) ^ m 1 * (g 1 : ℂ) ^ (2 * m 4) / ((g 1 : ℂ) ^ m 3 * (g 1 : ℂ) ^ m 5) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    have : (2 : ℤ) * (m 4 : ℤ) = ((2 * m 4 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; field_simp
  have z2 : (g 2 : ℂ) ^ ((m 2 : ℤ) - (m 3 : ℤ) - (m 4 : ℤ) + 2 * (m 5 : ℤ)) =
      (g 2 : ℂ) ^ m 2 * (g 2 : ℂ) ^ (2 * m 5) / ((g 2 : ℂ) ^ m 3 * (g 2 : ℂ) ^ m 4) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    have : (2 : ℤ) * (m 5 : ℤ) = ((2 * m 5 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; field_simp
  rw [z0, z1, z2]; field_simp

private lemma two_zpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have hr : (((2 : ℝ) ^ a : ℝ) : ℂ) = (((2 : ℝ) ^ b : ℝ) : ℂ) := by
    simpa [Complex.ofReal_zpow] using h
  have hreal : (2 : ℝ) ^ a = (2 : ℝ) ^ b := Complex.ofReal_injective hr
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hreal

private lemma isSemiInvariant_iff (χ : Fin 3 → ℤ) (f : R6) :
    IsSemiInvariant χ f ↔ ∀ m ∈ f.support, monWeight m = χ := by
  constructor
  · intro hf m hm
    have hchar : ∀ g : G,
        ∏ i : Fin 3, (g i : ℂ) ^ (monWeight m i) = ∏ i : Fin 3, (g i : ℂ) ^ (χ i) := by
      intro g
      let h : R6 := ∑ n ∈ f.support, MvPolynomial.monomial n
        ((∏ i : Fin 3, (g i : ℂ) ^ (monWeight n i) -
          ∏ i : Fin 3, (g i : ℂ) ^ (χ i)) * MvPolynomial.coeff n f)
      have heval : ∀ v : Fin 6 → ℂ, MvPolynomial.eval v h = 0 := by
        intro v
        rw [← aeval_eq_eval, ← coordA6_uncoordA6 v]
        have h1 : MvPolynomial.aeval (coordA6 (uncoordA6 v)) h =
            MvPolynomial.aeval (coordA6 (torusAct g (uncoordA6 v))) f -
              (∏ i : Fin 3, (g i : ℂ) ^ (χ i)) * MvPolynomial.aeval (coordA6 (uncoordA6 v)) f := by
          conv_rhs => rw [f.as_sum]
          simp only [h, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [aeval_coordA6_torusAct_monomial]
          simp only [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
          ring
        rw [h1, hf g (uncoordA6 v), sub_self]
      have hzero : h = 0 := MvPolynomial.funext fun v => by rw [heval v, map_zero]
      have hcoeff : MvPolynomial.coeff m h = 0 := by rw [hzero, MvPolynomial.coeff_zero]
      simp only [h, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        Finset.sum_ite_eq', hm, ↓reduceIte] at hcoeff
      have hcm : MvPolynomial.coeff m f ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hcm)
    funext i
    let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let g : G := fun j => if j = i then u2 else 1
    have hg := hchar g
    have hprod : ∀ w : Fin 3 → ℤ, ∏ j : Fin 3, (g j : ℂ) ^ (w j) = (2 : ℂ) ^ (w i) := by
      intro w
      rw [Finset.prod_eq_single i]
      · simp [g, u2]
      · intro j _ hj; simp [g, hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod (monWeight m), hprod χ] at hg
    exact two_zpow_inj hg
  · intro hm g p
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hms => ?_
    rw [aeval_coordA6_torusAct_monomial, hm m hms]

private lemma isSemiInvariant_add {χ : Fin 3 → ℤ} {f g : R6}
    (hf : IsSemiInvariant χ f) (hg : IsSemiInvariant χ g) :
    IsSemiInvariant χ (f + g) := by
  intro a p; simp only [map_add, hf a p, hg a p, mul_add]

private lemma isSemiInvariant_mul {χ₁ χ₂ : Fin 3 → ℤ} {f g : R6}
    (hf : IsSemiInvariant χ₁ f) (hg : IsSemiInvariant χ₂ g) :
    IsSemiInvariant (fun i => χ₁ i + χ₂ i) (f * g) := by
  intro a p
  simp only [map_mul, hf a p, hg a p]
  have hprod : (∏ i : Fin 3, (a i : ℂ) ^ (χ₁ i + χ₂ i)) =
      (∏ i : Fin 3, (a i : ℂ) ^ (χ₁ i)) * (∏ i : Fin 3, (a i : ℂ) ^ (χ₂ i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => zpow_add₀ (Units.ne_zero _) _ _
  rw [hprod]; ring

private lemma isSemiInvariant_pow {χ : Fin 3 → ℤ} {f : R6}
    (hf : IsSemiInvariant χ f) (n : ℕ) :
    IsSemiInvariant (fun i => (n : ℤ) * χ i) (f ^ n) := by
  induction n with
  | zero => intro a p; simp
  | succ n ih =>
    have hmul := isSemiInvariant_mul ih hf
    convert hmul using 1
    · funext i; push_cast; ring
    · rw [pow_succ]

private lemma isSemiInvariant_C (c : ℂ) : IsSemiInvariant 0 (MvPolynomial.C c) := by
  intro a p; simp

private lemma isSemiInvariant_tPoly : IsSemiInvariant 0 tPoly := by
  intro g p
  simp only [tPoly, map_mul, aeval_varY, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  exact torusAct_prod_y g p

private lemma isSemiInvariant_s0 : IsSemiInvariant (fun _ => 1) s0 := by
  intro g p
  simp only [s0, map_mul, aeval_varX, torusAct, Fin.prod_univ_three, zpow_one]; ring

private lemma isSemiInvariant_s1 (i : Fin 3) : IsSemiInvariant (fun _ => 2) (s1 i) := by
  intro g p
  have h0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
  simp only [s1, map_mul, map_pow, aeval_varX, aeval_varY, torusAct, Fin.prod_univ_three]
  have z2 : ∀ z : ℂ, z ^ (2 : ℤ) = z ^ (2 : ℕ) := fun z => zpow_natCast z 2
  rw [z2, z2, z2]
  fin_cases i
  · change ((g 1 : ℂ) * p.1 1) ^ 3 * ((g 2 : ℂ) * p.1 2) ^ 3 *
      ((g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) * p.2 0) =
      (g 0 : ℂ) ^ 2 * (g 1 : ℂ) ^ 2 * (g 2 : ℂ) ^ 2 *
      (p.1 1 ^ 3 * p.1 2 ^ 3 * p.2 0)
    field_simp
  · change ((g 2 : ℂ) * p.1 2) ^ 3 * ((g 0 : ℂ) * p.1 0) ^ 3 *
      ((g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) * p.2 1) =
      (g 0 : ℂ) ^ 2 * (g 1 : ℂ) ^ 2 * (g 2 : ℂ) ^ 2 *
      (p.1 2 ^ 3 * p.1 0 ^ 3 * p.2 1)
    field_simp
  · change ((g 0 : ℂ) * p.1 0) ^ 3 * ((g 1 : ℂ) * p.1 1) ^ 3 *
      ((g 2 : ℂ) ^ 2 / ((g 0 : ℂ) * (g 1 : ℂ)) * p.2 2) =
      (g 0 : ℂ) ^ 2 * (g 1 : ℂ) ^ 2 * (g 2 : ℂ) ^ 2 *
      (p.1 0 ^ 3 * p.1 1 ^ 3 * p.2 2)
    field_simp

private lemma isSemiInvariant_s2 (i : Fin 3) : IsSemiInvariant (fun _ => 1) (s2 i) := by
  intro g p
  have h0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
  simp only [s2, map_mul, map_pow, aeval_varX, aeval_varY, torusAct, Fin.prod_univ_three, zpow_one]
  fin_cases i
  · change ((g 0 : ℂ) * p.1 0) ^ 3 * ((g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) * p.2 1) *
      ((g 2 : ℂ) ^ 2 / ((g 0 : ℂ) * (g 1 : ℂ)) * p.2 2) =
      (g 0 : ℂ) * (g 1 : ℂ) * (g 2 : ℂ) * (p.1 0 ^ 3 * p.2 1 * p.2 2)
    field_simp
  · change ((g 1 : ℂ) * p.1 1) ^ 3 * ((g 2 : ℂ) ^ 2 / ((g 0 : ℂ) * (g 1 : ℂ)) * p.2 2) *
      ((g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) * p.2 0) =
      (g 0 : ℂ) * (g 1 : ℂ) * (g 2 : ℂ) * (p.1 1 ^ 3 * p.2 2 * p.2 0)
    field_simp
  · change ((g 2 : ℂ) * p.1 2) ^ 3 * ((g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) * p.2 0) *
      ((g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) * p.2 1) =
      (g 0 : ℂ) * (g 1 : ℂ) * (g 2 : ℂ) * (p.1 2 ^ 3 * p.2 0 * p.2 1)
    field_simp

/-! ### Section 2: Part (1) — Affine GIT quotient `𝔸^6 //_0 G ≅ 𝔸^1` -/

lemma part1_affine_quotient :
    ∃ φ : Polynomial ℂ →ₐ[ℂ] R6,
      Function.Injective φ ∧ φ Polynomial.X = tPoly ∧
      Set.range φ = {f | IsSemiInvariant 0 f} := by
  refine ⟨Polynomial.aeval tPoly, ?_, Polynomial.aeval_X tPoly, ?_⟩
  · intro P Q hPQ
    apply Polynomial.funext
    intro z
    let p : A6 := (0, ![1, 1, z])
    have hev : ∀ F : Polynomial ℂ,
        MvPolynomial.aeval (coordA6 p) (Polynomial.aeval tPoly F) = Polynomial.eval z F := by
      intro F
      rw [← Polynomial.aeval_algHom_apply]
      have ht : MvPolynomial.aeval (coordA6 p) tPoly = z := by
        simp [tPoly, p]
      rw [ht]; rfl
    rw [← hev P, ← hev Q, hPQ]
  · ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, rfl⟩ g p
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      have ht : MvPolynomial.aeval (coordA6 (torusAct g p)) tPoly =
          MvPolynomial.aeval (coordA6 p) tPoly := by
        simpa using isSemiInvariant_tPoly g p
      simp [ht]
    · intro hf
      rw [isSemiInvariant_iff] at hf
      refine ⟨∑ m ∈ f.support, Polynomial.C (MvPolynomial.coeff m f) * Polynomial.X ^ (m 5), ?_⟩
      rw [map_sum]
      conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h0 : monWeight m 0 = 0 := congr_fun (hf m hm) 0
      have h1 : monWeight m 1 = 0 := congr_fun (hf m hm) 1
      have h2 : monWeight m 2 = 0 := congr_fun (hf m hm) 2
      rw [monWeight_0] at h0; rw [monWeight_1] at h1; rw [monWeight_2] at h2
      have hm0 : m 0 = 0 := by omega
      have hm1 : m 1 = 0 := by omega
      have hm2 : m 2 = 0 := by omega
      have hm3 : m 3 = m 5 := by omega
      have hm4 : m 4 = m 5 := by omega
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_six, hm0, hm1, hm2, hm3, hm4]
      simp [tPoly, varY, mul_pow, MvPolynomial.C_eq_smul_one]

/-! ### Section 3: Part (2) — Exact GIT semistable locus and 7-monomial cover -/

private lemma not_mem_Z_iff (p : A6) :
    p ∉ Z ↔ (∀ i : Fin 3, p.1 i ≠ 0 ∨ p.2 i ≠ 0) ∧ (∃ i : Fin 3, p.1 i ≠ 0) := by
  simp only [Z, Set.mem_ofPred_eq, not_or, not_exists, not_and_or, not_forall]

lemma not_mem_Z_iff_seven (p : A6) :
    p ∉ Z ↔
      MvPolynomial.aeval (coordA6 p) s0 ≠ 0 ∨
      (∃ i : Fin 3, MvPolynomial.aeval (coordA6 p) (s1 i) ≠ 0) ∨
      (∃ i : Fin 3, MvPolynomial.aeval (coordA6 p) (s2 i) ≠ 0) := by
  rw [not_mem_Z_iff]
  constructor
  · rintro ⟨hxy, i0, hi0⟩
    by_cases h0 : p.1 0 = 0
    · by_cases h1 : p.1 1 = 0
      · have h2 : p.1 2 ≠ 0 := by
          fin_cases i0
          · exact absurd h0 hi0
          · exact absurd h1 hi0
          · exact hi0
        have hy0 : p.2 0 ≠ 0 := (hxy 0).resolve_left (not_not.mpr h0)
        have hy1 : p.2 1 ≠ 0 := (hxy 1).resolve_left (not_not.mpr h1)
        refine Or.inr (Or.inr ⟨2, ?_⟩)
        simp [s2, h2, hy0, hy1]
      · by_cases h2 : p.1 2 = 0
        · have hy0 : p.2 0 ≠ 0 := (hxy 0).resolve_left (not_not.mpr h0)
          have hy2 : p.2 2 ≠ 0 := (hxy 2).resolve_left (not_not.mpr h2)
          refine Or.inr (Or.inr ⟨1, ?_⟩)
          simp [s2, h1, hy0, hy2]
        · have hy0 : p.2 0 ≠ 0 := (hxy 0).resolve_left (not_not.mpr h0)
          refine Or.inr (Or.inl ⟨0, ?_⟩)
          simp [s1, h1, h2, hy0]
    · by_cases h1 : p.1 1 = 0
      · by_cases h2 : p.1 2 = 0
        · have hy1 : p.2 1 ≠ 0 := (hxy 1).resolve_left (not_not.mpr h1)
          have hy2 : p.2 2 ≠ 0 := (hxy 2).resolve_left (not_not.mpr h2)
          refine Or.inr (Or.inr ⟨0, ?_⟩)
          simp [s2, h0, hy1, hy2]
        · have hy1 : p.2 1 ≠ 0 := (hxy 1).resolve_left (not_not.mpr h1)
          refine Or.inr (Or.inl ⟨1, ?_⟩)
          simp [s1, h0, h2, hy1]
      · by_cases h2 : p.1 2 = 0
        · have hy2 : p.2 2 ≠ 0 := (hxy 2).resolve_left (not_not.mpr h2)
          refine Or.inr (Or.inl ⟨2, ?_⟩)
          simp [s1, h0, h1, hy2]
        · refine Or.inl ?_
          simp [s0, h0, h1, h2]
  · rintro (hs0 | ⟨i, hs1⟩ | ⟨i, hs2⟩)
    · simp only [s0, map_mul, aeval_varX, mul_ne_zero_iff] at hs0
      refine ⟨fun j => by fin_cases j <;> simp [hs0], ⟨0, hs0.1.1⟩⟩
    · simp only [s1, map_mul, map_pow, aeval_varX, aeval_varY,
        mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hs1
      refine ⟨fun j => ?_, ⟨i + 1, hs1.1.1⟩⟩
      fin_cases i <;> fin_cases j <;> simp at hs1 ⊢ <;> tauto
    · simp only [s2, map_mul, map_pow, aeval_varX, aeval_varY,
        mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hs2
      refine ⟨fun j => ?_, ⟨i, hs2.1.1⟩⟩
      fin_cases i <;> fin_cases j <;> simp at hs2 ⊢ <;> tauto

lemma part2_semistable (χ : Fin 3 → ℤ) (hχ : ∀ i, 0 < χ i) (p : A6) :
    p ∉ Z ↔ ∃ (k : ℕ) (f : R6),
      1 ≤ k ∧ IsSemiInvariant (fun i => (k : ℤ) * χ i) f ∧
      MvPolynomial.aeval (coordA6 p) f ≠ 0 := by
  constructor
  · intro hp
    rw [not_mem_Z_iff_seven] at hp
    have h0 := hχ 0; have h1 := hχ 1; have h2 := hχ 2
    rcases hp with hs0 | ⟨i, hs1⟩ | ⟨i, hs2⟩
    · simp only [s0, map_mul, aeval_varX, mul_ne_zero_iff] at hs0
      let f : R6 := varX 0 ^ (χ 0).toNat * varX 1 ^ (χ 1).toNat * varX 2 ^ (χ 2).toNat
      refine ⟨1, f, le_rfl, ?_, by simp [f, hs0]⟩
      intro g q
      have e0 : (g 0 : ℂ) ^ (χ 0).toNat = (g 0 : ℂ) ^ (χ 0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt h0)]
      have e1 : (g 1 : ℂ) ^ (χ 1).toNat = (g 1 : ℂ) ^ (χ 1) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt h1)]
      have e2 : (g 2 : ℂ) ^ (χ 2).toNat = (g 2 : ℂ) ^ (χ 2) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt h2)]
      simp only [f, map_mul, map_pow, aeval_varX, torusAct, Fin.prod_univ_three,
        mul_pow, Nat.cast_one, one_mul, e0, e1, e2]
      ring
    · simp only [s1, map_mul, map_pow, aeval_varX, aeval_varY,
        mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hs1
      let a1 := (2 * χ (i + 1) + χ i).toNat
      let a2 := (2 * χ (i + 2) + χ i).toNat
      let b0 := (χ i).toNat
      let f : R6 := varX (i + 1) ^ a1 * varX (i + 2) ^ a2 * varY i ^ b0
      refine ⟨2, f, by norm_num, ?_, by simp [f, hs1]⟩
      intro g q
      have hg0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
      have hg1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
      have hg2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
      have hgi1 : (g (i + 1) : ℂ) ≠ 0 := Units.ne_zero _
      have hgi2 : (g (i + 2) : ℂ) ≠ 0 := Units.ne_zero _
      have ca1 : (a1 : ℤ) = 2 * χ (i + 1) + χ i :=
        Int.toNat_of_nonneg (by have := hχ (i + 1); have := hχ i; omega)
      have ca2 : (a2 : ℤ) = 2 * χ (i + 2) + χ i :=
        Int.toNat_of_nonneg (by have := hχ (i + 2); have := hχ i; omega)
      have cb0 : (b0 : ℤ) = χ i := Int.toNat_of_nonneg (le_of_lt (hχ i))
      have e0 : (g i : ℂ) ^ (2 * χ i) = (g i : ℂ) ^ (2 * b0) := by
        rw [← zpow_natCast]; congr 1; push_cast; omega
      have e1 : (g (i + 1) : ℂ) ^ (2 * χ (i + 1)) =
          (g (i + 1) : ℂ) ^ a1 / (g (i + 1) : ℂ) ^ b0 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hgi1]; congr 1; omega
      have e2 : (g (i + 2) : ℂ) ^ (2 * χ (i + 2)) =
          (g (i + 2) : ℂ) ^ a2 / (g (i + 2) : ℂ) ^ b0 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hgi2]; congr 1; omega
      have hprod : ∏ j : Fin 3, (g j : ℂ) ^ ((2 : ℕ) * χ j) =
          (g i : ℂ) ^ (2 * χ i) * (g (i + 1) : ℂ) ^ (2 * χ (i + 1)) *
          (g (i + 2) : ℂ) ^ (2 * χ (i + 2)) := by
        fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
      rw [hprod, e0, e1, e2]
      simp only [f, map_mul, map_pow, aeval_varX, aeval_varY, torusAct, mul_pow, div_pow, ← pow_mul]
      field_simp
    · simp only [s2, map_mul, map_pow, aeval_varX, aeval_varY,
        mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hs2
      let a0 := (3 * (χ 0 + χ 1 + χ 2)).toNat
      let b1 := (2 * χ (i + 1) + χ (i + 2)).toNat
      let b2 := (χ (i + 1) + 2 * χ (i + 2)).toNat
      let f : R6 := varX i ^ a0 * varY (i + 1) ^ b1 * varY (i + 2) ^ b2
      refine ⟨3, f, by norm_num, ?_, by simp [f, hs2]⟩
      intro g q
      have hgi0 : (g i : ℂ) ≠ 0 := Units.ne_zero _
      have hgi1 : (g (i + 1) : ℂ) ≠ 0 := Units.ne_zero _
      have hgi2 : (g (i + 2) : ℂ) ≠ 0 := Units.ne_zero _
      have hsumχ : χ i + χ (i + 1) + χ (i + 2) = χ 0 + χ 1 + χ 2 := by
        fin_cases i <;> simp <;> ring
      have ca0 : (a0 : ℤ) = 3 * (χ 0 + χ 1 + χ 2) := Int.toNat_of_nonneg (by omega)
      have cb1 : (b1 : ℤ) = 2 * χ (i + 1) + χ (i + 2) :=
        Int.toNat_of_nonneg (by have := hχ (i + 1); have := hχ (i + 2); omega)
      have cb2 : (b2 : ℤ) = χ (i + 1) + 2 * χ (i + 2) :=
        Int.toNat_of_nonneg (by have := hχ (i + 1); have := hχ (i + 2); omega)
      have e0 : (g i : ℂ) ^ (3 * χ i) = (g i : ℂ) ^ a0 / ((g i : ℂ) ^ b1 * (g i : ℂ) ^ b2) := by
        rw [← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hgi0]
        congr 1; push_cast; omega
      have e1 : (g (i + 1) : ℂ) ^ (3 * χ (i + 1)) =
          (g (i + 1) : ℂ) ^ (2 * b1) / (g (i + 1) : ℂ) ^ b2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hgi1]; congr 1; push_cast; omega
      have e2 : (g (i + 2) : ℂ) ^ (3 * χ (i + 2)) =
          (g (i + 2) : ℂ) ^ (2 * b2) / (g (i + 2) : ℂ) ^ b1 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hgi2]; congr 1; push_cast; omega
      have hprod : ∏ j : Fin 3, (g j : ℂ) ^ ((3 : ℕ) * χ j) =
          (g i : ℂ) ^ (3 * χ i) * (g (i + 1) : ℂ) ^ (3 * χ (i + 1)) *
          (g (i + 2) : ℂ) ^ (3 * χ (i + 2)) := by
        fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
      have hi11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have hi12 : i + 1 + 2 = i := by fin_cases i <;> decide
      have hi21 : i + 2 + 1 = i := by fin_cases i <;> decide
      have hi22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
      rw [hprod, e0, e1, e2]
      simp only [f, map_mul, map_pow, aeval_varX, aeval_varY, torusAct,
        hi11, hi12, hi21, hi22, mul_pow, div_pow, ← pow_mul]
      field_simp
  · rintro ⟨k, f, hk, hf, hne⟩ hpZ
    rw [isSemiInvariant_iff] at hf
    apply hne
    rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw0 := congr_fun (hf m hm) 0
    have hw1 := congr_fun (hf m hm) 1
    have hw2 := congr_fun (hf m hm) 2
    rw [monWeight_0] at hw0; rw [monWeight_1] at hw1; rw [monWeight_2] at hw2
    have hpos0 : 0 < (k : ℤ) * χ 0 := mul_pos (by omega) (hχ 0)
    have hpos1 : 0 < (k : ℤ) * χ 1 := mul_pos (by omega) (hχ 1)
    have hpos2 : 0 < (k : ℤ) * χ 2 := mul_pos (by omega) (hχ 2)
    rw [MvPolynomial.aeval_monomial]
    simp only [Algebra.algebraMap_self, RingHom.id_apply,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six, coordA6]
    rcases hpZ with ⟨i, hxi, hyi⟩ | hall
    · fin_cases i
      · change p.1 0 = 0 at hxi; change p.2 0 = 0 at hyi
        have : 0 < m 0 ∨ 0 < m 3 := by omega
        rcases this with h | h
        · rw [hxi, zero_pow (Nat.ne_of_gt h)]; ring
        · rw [hyi, zero_pow (Nat.ne_of_gt h)]; ring
      · change p.1 1 = 0 at hxi; change p.2 1 = 0 at hyi
        have : 0 < m 1 ∨ 0 < m 4 := by omega
        rcases this with h | h
        · rw [hxi, zero_pow (Nat.ne_of_gt h)]; ring
        · rw [hyi, zero_pow (Nat.ne_of_gt h)]; ring
      · change p.1 2 = 0 at hxi; change p.2 2 = 0 at hyi
        have : 0 < m 2 ∨ 0 < m 5 := by omega
        rcases this with h | h
        · rw [hxi, zero_pow (Nat.ne_of_gt h)]; ring
        · rw [hyi, zero_pow (Nat.ne_of_gt h)]; ring
    · have : 0 < m 0 ∨ 0 < m 1 ∨ 0 < m 2 := by omega
      rcases this with h | h | h
      · rw [hall 0, zero_pow (Nat.ne_of_gt h)]; ring
      · rw [hall 1, zero_pow (Nat.ne_of_gt h)]; ring
      · rw [hall 2, zero_pow (Nat.ne_of_gt h)]; ring

/-! ### Section 4: Part (3) — Exact finite stabilizers on `𝔸^6 \ Z` -/

private noncomputable def om3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

private lemma om3_cube : om3 ^ 3 = 1 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hu2 : ((Real.sqrt 3 : ℂ) * Complex.I) ^ 2 = -3 := by
    rw [mul_pow, hsq, Complex.I_sq]; norm_num
  unfold om3
  linear_combination ((Real.sqrt 3 : ℂ) * Complex.I - 3) / 8 * hu2

private lemma om3_ne_one : om3 ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  simp [om3] at this
  linarith

private lemma om3_ne_zero : om3 ≠ 0 := by
  intro hz; have := om3_cube; simp [hz] at this

private lemma om3_sq_ne_one : om3 ^ 2 ≠ 1 := by
  intro h
  apply om3_ne_one
  have : om3 = om3 ^ 3 / om3 ^ 2 := by have := om3_ne_zero; field_simp
  rw [this, om3_cube, h, div_one]

private lemma om3_sq_ne_om3 : om3 ^ 2 ≠ om3 := by
  intro h
  apply om3_ne_one
  exact mul_right_cancel₀ om3_ne_zero (by linear_combination h)

private lemma cube_eq_one_iff (z : ℂ) : z ^ 3 = 1 ↔ z = 1 ∨ z = om3 ∨ z = om3 ^ 2 := by
  constructor
  · intro hz
    have hsum : 1 + om3 + om3 ^ 2 = 0 := by
      have hfac : (om3 - 1) * (1 + om3 + om3 ^ 2) = 0 := by linear_combination om3_cube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr om3_ne_one)
    have hfac : (z - 1) * (z - om3) * (z - om3 ^ 2) = 0 := by
      linear_combination hz - (z ^ 2 - z) * hsum - (1 - z) * om3_cube
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact om3_cube
    · calc (om3 ^ 2) ^ 3 = (om3 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [om3_cube]; norm_num

private noncomputable def om3U : ℂˣ := Units.mk0 om3 om3_ne_zero

private lemma inv_eq_one_of_mul {a b : ℂ} (hb : b ≠ 0) (h : 1 / a * b = b) : a = 1 := by
  have h1 : 1 / a = 1 := mul_right_cancel₀ hb (by rw [one_mul]; exact h)
  rw [one_div] at h1
  exact inv_eq_one.mp h1

lemma part3_stabilizers (p : A6) (hp : p ∉ Z) :
    ((∃ i : Fin 3, p.1 (i + 1) = 0 ∧ p.1 (i + 2) = 0) →
      ∃ S : Finset G, (S : Set G) = Stab p ∧ S.card = 3) ∧
    ((∃ i : Fin 3, p.1 i = 0 ∧ p.1 (i + 1) ≠ 0 ∧ p.1 (i + 2) ≠ 0 ∧
        p.2 (i + 1) = 0 ∧ p.2 (i + 2) = 0) →
      ∃ S : Finset G, (S : Set G) = Stab p ∧ S.card = 2) ∧
    ((¬ ∃ i : Fin 3, p.1 (i + 1) = 0 ∧ p.1 (i + 2) = 0) →
     (¬ ∃ i : Fin 3, p.1 i = 0 ∧ p.1 (i + 1) ≠ 0 ∧ p.1 (i + 2) ≠ 0 ∧
        p.2 (i + 1) = 0 ∧ p.2 (i + 2) = 0) →
      Stab p = {1}) := by
  have hZ := (not_mem_Z_iff p).mp hp
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, h1, h2⟩
    have hi : p.1 i ≠ 0 := by
      rcases hZ.2 with ⟨j, hj⟩
      have : j = i := by fin_cases i <;> fin_cases j <;> simp_all
      rwa [← this]
    have hy1 : p.2 (i + 1) ≠ 0 := (hZ.1 (i + 1)).resolve_left (not_not.mpr h1)
    have hy2 : p.2 (i + 2) ≠ 0 := (hZ.1 (i + 2)).resolve_left (not_not.mpr h2)
    let mkG : ℂˣ → G := fun u j =>
      if j = i then 1 else if j = i + 1 then u else u ^ 2
    have hmkG_stab : ∀ u : ℂˣ, (u : ℂ) ^ 3 = 1 → mkG u ∈ Stab p := by
      intro u hu
      have hu0 : (u : ℂ) ≠ 0 := Units.ne_zero u
      have hi1 : i + 1 ≠ i := by fin_cases i <;> decide
      have hi2 : i + 2 ≠ i := by fin_cases i <;> decide
      have hi21 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
      have hi11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have hi12 : i + 1 + 2 = i := by fin_cases i <;> decide
      have hi21' : i + 2 + 1 = i := by fin_cases i <;> decide
      have hi22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
      have hv0 : (mkG u i : ℂ) = 1 := by simp [mkG]
      have hv1 : (mkG u (i + 1) : ℂ) = (u : ℂ) := by simp [mkG, hi1]
      have hv2 : (mkG u (i + 2) : ℂ) = (u : ℂ) ^ 2 := by simp [mkG, hi2, hi21]
      apply Prod.ext
      · funext j
        have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
        rcases hcases with rfl | rfl | rfl
        · simp [torusAct, hv0]
        · simp [torusAct, h1]
        · simp [torusAct, h2]
      · funext j
        have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
        rcases hcases with rfl | rfl | rfl
        · simp only [torusAct, hv0, hv1, hv2]
          have : (1 : ℂ) ^ 2 / ((u : ℂ) * (u : ℂ) ^ 2) = 1 := by
            rw [one_pow, ← pow_succ', hu, div_one]
          rw [this, one_mul]
        · simp only [torusAct, hi11, hi12, hv0, hv1, hv2]
          have : (u : ℂ) ^ 2 / ((u : ℂ) ^ 2 * 1) = 1 := by field_simp
          rw [this, one_mul]
        · simp only [torusAct, hi21', hi22, hv0, hv1, hv2]
          have : ((u : ℂ) ^ 2) ^ 2 / (1 * (u : ℂ)) = 1 := by
            rw [one_mul, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hu, one_mul,
              pow_one, div_self hu0]
          rw [this, one_mul]
    have hstab : ∀ g : G, g ∈ Stab p ↔ g = mkG 1 ∨ g = mkG om3U ∨ g = mkG (om3U ^ 2) := by
      intro g
      constructor
      · intro hg
        have hx := congr_fun (congr_arg Prod.fst hg) i
        simp only [torusAct] at hx
        have hgi : (g i : ℂ) = 1 := mul_right_cancel₀ hi (by rw [one_mul]; exact hx)
        have hgiU : g i = 1 := Units.ext hgi
        have hy1eq := congr_fun (congr_arg Prod.snd hg) (i + 1)
        have hy2eq := congr_fun (congr_arg Prod.snd hg) (i + 2)
        simp only [torusAct] at hy1eq hy2eq
        have hi11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        have hi12 : i + 1 + 2 = i := by fin_cases i <;> decide
        have hi21 : i + 2 + 1 = i := by fin_cases i <;> decide
        have hi22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
        rw [hi11, hi12, hgi, mul_one] at hy1eq
        rw [hi21, hi22, hgi, one_mul] at hy2eq
        have eq1 : (g (i + 1) : ℂ) ^ 2 / (g (i + 2) : ℂ) = 1 :=
          mul_right_cancel₀ hy1 (by rw [one_mul]; exact hy1eq)
        have eq2 : (g (i + 2) : ℂ) ^ 2 / (g (i + 1) : ℂ) = 1 :=
          mul_right_cancel₀ hy2 (by rw [one_mul]; exact hy2eq)
        have hsq1 : (g (i + 2) : ℂ) = (g (i + 1) : ℂ) ^ 2 :=
          ((div_eq_one_iff_eq (Units.ne_zero _)).mp eq1).symm
        have hcube : (g (i + 1) : ℂ) ^ 3 = 1 := by
          have := (div_eq_one_iff_eq (Units.ne_zero _)).mp eq2
          rw [hsq1] at this
          exact mul_right_cancel₀ (Units.ne_zero _) (by linear_combination this)
        have hsqU : g (i + 2) = g (i + 1) ^ 2 := Units.ext (by simpa using hsq1)
        have hmk : g = mkG (g (i + 1)) := by
          funext j
          have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
          have hi1 : i + 1 ≠ i := by fin_cases i <;> decide
          have hi2 : i + 2 ≠ i := by fin_cases i <;> decide
          have hi21 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
          rcases hcases with rfl | rfl | rfl
          · simp [mkG, hgiU]
          · simp [mkG, hi1]
          · simp [mkG, hi2, hi21, hsqU]
        rw [cube_eq_one_iff] at hcube
        rcases hcube with h | h | h
        · exact Or.inl (by rw [hmk]; congr 1; exact Units.ext h)
        · exact Or.inr (Or.inl (by rw [hmk]; congr 1; exact Units.ext h))
        · exact Or.inr (Or.inr (by rw [hmk]; congr 1; exact Units.ext (by simpa [om3U] using h)))
      · rintro (rfl | rfl | rfl)
        · exact hmkG_stab 1 (by norm_num)
        · exact hmkG_stab om3U om3_cube
        · exact hmkG_stab (om3U ^ 2) (by
            change (om3 ^ 2) ^ 3 = 1
            calc (om3 ^ 2) ^ 3 = (om3 ^ 3) ^ 2 := by ring
              _ = 1 := by rw [om3_cube]; norm_num)
    have hi1 : i + 1 ≠ i := by fin_cases i <;> decide
    have hne01 : mkG 1 ≠ mkG om3U := by
      intro heq
      have := congr_arg Units.val (congr_fun heq (i + 1))
      simp [mkG, hi1, om3U] at this; exact om3_ne_one this.symm
    have hne02 : mkG 1 ≠ mkG (om3U ^ 2) := by
      intro heq
      have := congr_arg Units.val (congr_fun heq (i + 1))
      simp [mkG, hi1, om3U] at this; exact om3_sq_ne_one this.symm
    have hne12 : mkG om3U ≠ mkG (om3U ^ 2) := by
      intro heq
      have := congr_arg Units.val (congr_fun heq (i + 1))
      simp [mkG, hi1, om3U] at this; exact om3_sq_ne_om3 this.symm
    classical
    refine ⟨{mkG 1, mkG om3U, mkG (om3U ^ 2)}, ?_, ?_⟩
    · ext g; simp [hstab]
    · simp [Finset.card_insert_of_notMem, hne01, hne02, hne12]
  · rintro ⟨i, hi, h1, h2, hy1, hy2⟩
    have hyi : p.2 i ≠ 0 := (hZ.1 i).resolve_left (not_not.mpr hi)
    let gneg : G := fun j => if j = i then -1 else 1
    have hstab : ∀ g : G, g ∈ Stab p ↔ g = 1 ∨ g = gneg := by
      intro g
      constructor
      · intro hg
        have hx1 := congr_fun (congr_arg Prod.fst hg) (i + 1)
        have hx2 := congr_fun (congr_arg Prod.fst hg) (i + 2)
        have hyi_eq := congr_fun (congr_arg Prod.snd hg) i
        simp only [torusAct] at hx1 hx2 hyi_eq
        have hg1 : (g (i + 1) : ℂ) = 1 := mul_right_cancel₀ h1 (by rw [one_mul]; exact hx1)
        have hg2 : (g (i + 2) : ℂ) = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; exact hx2)
        rw [hg1, hg2, mul_one, div_one] at hyi_eq
        have hsq : (g i : ℂ) ^ 2 = 1 := mul_right_cancel₀ hyi (by rw [one_mul]; exact hyi_eq)
        have hg1U : g (i + 1) = 1 := Units.ext hg1
        have hg2U : g (i + 2) = 1 := Units.ext hg2
        have hi1 : i + 1 ≠ i := by fin_cases i <;> decide
        have hi2 : i + 2 ≠ i := by fin_cases i <;> decide
        rcases sq_eq_one_iff.mp hsq with h | h
        · left
          have h0U : g i = 1 := Units.ext h
          funext j
          have hc : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
          rcases hc with rfl | rfl | rfl
          · exact h0U
          · exact hg1U
          · exact hg2U
        · right
          have h0U : g i = -1 := Units.ext (by simpa using h)
          funext j
          have hc : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
          rcases hc with rfl | rfl | rfl
          · simp [gneg, h0U]
          · simp [gneg, hi1, hg1U]
          · simp [gneg, hi2, hg2U]
      · rintro (rfl | rfl)
        · exact torusAct_one p
        · have hi1 : i + 1 ≠ i := by fin_cases i <;> decide
          have hi2 : i + 2 ≠ i := by fin_cases i <;> decide
          apply Prod.ext
          · funext j
            have hc : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
            rcases hc with rfl | rfl | rfl
            · simp [torusAct, hi]
            · simp [torusAct, gneg, hi1]
            · simp [torusAct, gneg, hi2]
          · funext j
            have hc : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
            rcases hc with rfl | rfl | rfl
            · simp [torusAct, gneg, hi1, hi2]
            · simp [torusAct, hy1]
            · simp [torusAct, hy2]
    have hne : (1 : G) ≠ gneg := by
      intro heq
      have := congr_arg Units.val (congr_fun heq i)
      simp [gneg] at this; norm_num at this
    classical
    refine ⟨{1, gneg}, ?_, ?_⟩
    · ext g; simp [hstab]
    · simp [Finset.card_insert_of_notMem, hne]
  · intro hno3 hno2
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      have hsingle : ∀ i : Fin 3, p.1 i = 0 → p.1 (i + 1) ≠ 0 → p.1 (i + 2) ≠ 0 → g = 1 := by
        intro i hi h1 h2
        have hx1 := congr_fun (congr_arg Prod.fst hg) (i + 1)
        have hx2 := congr_fun (congr_arg Prod.fst hg) (i + 2)
        simp only [torusAct] at hx1 hx2
        have hg1 : (g (i + 1) : ℂ) = 1 := mul_right_cancel₀ h1 (by rw [one_mul]; exact hx1)
        have hg2 : (g (i + 2) : ℂ) = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; exact hx2)
        have hy12 : p.2 (i + 1) ≠ 0 ∨ p.2 (i + 2) ≠ 0 := by
          by_contra hc; push Not at hc
          exact hno2 ⟨i, hi, h1, h2, hc.1, hc.2⟩
        have hi11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        have hi12 : i + 1 + 2 = i := by fin_cases i <;> decide
        have hi21 : i + 2 + 1 = i := by fin_cases i <;> decide
        have hi22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
        have hgi : (g i : ℂ) = 1 := by
          rcases hy12 with hy1 | hy2
          · have heq := congr_fun (congr_arg Prod.snd hg) (i + 1)
            simp only [torusAct, hi11, hi12, hg1, hg2, one_pow, one_mul] at heq
            exact inv_eq_one_of_mul hy1 heq
          · have heq := congr_fun (congr_arg Prod.snd hg) (i + 2)
            simp only [torusAct, hi21, hi22, hg1, hg2, one_pow, mul_one] at heq
            exact inv_eq_one_of_mul hy2 heq
        funext j
        have hc : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
        rcases hc with rfl | rfl | rfl
        · exact Units.ext hgi
        · exact Units.ext hg1
        · exact Units.ext hg2
      by_cases h0 : p.1 0 = 0
      · have h1 : p.1 1 ≠ 0 := fun h1 => hno3 ⟨2, by simpa using h0, by simpa using h1⟩
        have h2 : p.1 2 ≠ 0 := fun h2 => hno3 ⟨1, by simpa using h2, by simpa using h0⟩
        exact hsingle 0 h0 h1 h2
      · by_cases h1 : p.1 1 = 0
        · have h2 : p.1 2 ≠ 0 := fun h2 => hno3 ⟨0, by simpa using h1, by simpa using h2⟩
          exact hsingle 1 h1 h2 h0
        · by_cases h2 : p.1 2 = 0
          · exact hsingle 2 h2 h0 h1
          · funext j
            have hxj := congr_fun (congr_arg Prod.fst hg) j
            simp only [torusAct] at hxj
            have hne : p.1 j ≠ 0 := by fin_cases j <;> assumption
            exact Units.ext (mul_right_cancel₀ hne (by
              simp only [Pi.one_apply, Units.val_one, one_mul]; exact hxj))
    · rintro rfl; exact torusAct_one p

/-! ### Section 5: Part (4) — Exact coordinate rings of all 7 affine GIT charts -/

private noncomputable def mkAway (s : R6) (f : R6) (k : ℕ) : Localization.Away s :=
  Localization.mk (S := Submonoid.powers s) f ⟨s ^ k, ⟨k, rfl⟩⟩

private lemma mkAway_eq_of_mul {s f g : R6} {k l : ℕ} (h : f * s ^ l = g * s ^ k) :
    mkAway s f k = mkAway s g l := by
  unfold mkAway
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; rw [mul_comm, h, mul_comm]⟩

private lemma mkAway_mul (s f g : R6) (k l : ℕ) :
    mkAway s f k * mkAway s g l = mkAway s (f * g) (k + l) := by
  unfold mkAway
  rw [Localization.mk_mul]
  congr 1
  exact Subtype.ext (by simp [pow_add])

private lemma mkAway_add (s f g : R6) (k l : ℕ) :
    mkAway s f k + mkAway s g l = mkAway s (f * s ^ l + g * s ^ k) (k + l) := by
  unfold mkAway
  rw [Localization.add_mk]
  congr 1
  · ring
  · exact Subtype.ext (by simp [pow_add])

private lemma algebraMap_eq_mkAway (s f : R6) :
    algebraMap R6 (Localization.Away s) f = mkAway s f 0 := by
  unfold mkAway
  have h1 : (⟨s ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers s) = 1 := Subtype.ext (pow_zero s)
  rw [h1]
  exact (Localization.mk_one_eq_algebraMap f).symm

private lemma mkAway_pow (s f : R6) (k n : ℕ) :
    mkAway s f k ^ n = mkAway s (f ^ n) (k * n) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_zero]
    rw [← algebraMap_eq_mkAway, map_one]
  | succ n ih =>
    rw [pow_succ, ih, mkAway_mul, pow_succ, Nat.mul_succ]

private noncomputable def evalLoc (s : R6) (p : A6)
    (hp : MvPolynomial.aeval (coordA6 p) s ≠ 0) : Localization.Away s →+* ℂ :=
  IsLocalization.lift (M := Submonoid.powers s) (g := (MvPolynomial.aeval (coordA6 p)).toRingHom)
    (by
      rintro ⟨_, k, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero k hp))

private lemma evalLoc_mkAway (s : R6) (p : A6)
    (hp : MvPolynomial.aeval (coordA6 p) s ≠ 0) (f : R6) (k : ℕ) :
    evalLoc s p hp (mkAway s f k) =
      MvPolynomial.aeval (coordA6 p) f / (MvPolynomial.aeval (coordA6 p) s) ^ k := by
  unfold evalLoc mkAway
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  have hpow : (MvPolynomial.aeval (coordA6 p) s) ^ k ≠ 0 := pow_ne_zero k hp
  change MvPolynomial.aeval (coordA6 p) f =
    MvPolynomial.aeval (coordA6 p) (s ^ k) *
      (MvPolynomial.aeval (coordA6 p) f / (MvPolynomial.aeval (coordA6 p) s) ^ k)
  rw [map_pow, mul_div_cancel₀ _ hpow]

private lemma evalLoc_mkAway_one (s : R6) (p : A6)
    (hp1 : MvPolynomial.aeval (coordA6 p) s = 1) (f : R6) (k : ℕ) :
    evalLoc s p (by rw [hp1]; exact one_ne_zero) (mkAway s f k) =
      MvPolynomial.aeval (coordA6 p) f := by
  rw [evalLoc_mkAway, hp1, one_pow, div_one]

private lemma isLocalizedInvariant_C (s : R6) (w : Fin 3 → ℤ) (c : ℂ) :
    IsLocalizedInvariant s w (algebraMap ℂ (Localization.Away s) c) := by
  refine ⟨0, MvPolynomial.C c, ?_, ?_⟩
  · have : (fun i => ((0 : ℕ) : ℤ) * w i) = 0 := by funext i; simp
    rw [this]; exact isSemiInvariant_C c
  · rw [IsScalarTower.algebraMap_apply ℂ R6 (Localization.Away s), algebraMap_eq_mkAway]; rfl

private lemma isLocalizedInvariant_add {s : R6} {w : Fin 3 → ℤ} (hs : IsSemiInvariant w s)
    {a b : Localization.Away s}
    (ha : IsLocalizedInvariant s w a) (hb : IsLocalizedInvariant s w b) :
    IsLocalizedInvariant s w (a + b) := by
  rcases ha with ⟨k, f, hf, rfl⟩
  rcases hb with ⟨l, g, hg, rfl⟩
  refine ⟨k + l, f * s ^ l + g * s ^ k, ?_, ?_⟩
  · have h1 := isSemiInvariant_mul hf (isSemiInvariant_pow hs l)
    have h2 := isSemiInvariant_mul hg (isSemiInvariant_pow hs k)
    have heq1 : (fun i => (k : ℤ) * w i + (l : ℤ) * w i) = (fun i => ((k + l : ℕ) : ℤ) * w i) := by
      funext i; push_cast; ring
    have heq2 : (fun i => (l : ℤ) * w i + (k : ℤ) * w i) = (fun i => ((k + l : ℕ) : ℤ) * w i) := by
      funext i; push_cast; ring
    rw [heq1] at h1; rw [heq2] at h2
    exact isSemiInvariant_add h1 h2
  · exact mkAway_add s f g k l

private lemma isLocalizedInvariant_mul {s : R6} {w : Fin 3 → ℤ}
    {a b : Localization.Away s}
    (ha : IsLocalizedInvariant s w a) (hb : IsLocalizedInvariant s w b) :
    IsLocalizedInvariant s w (a * b) := by
  rcases ha with ⟨k, f, hf, rfl⟩
  rcases hb with ⟨l, g, hg, rfl⟩
  refine ⟨k + l, f * g, ?_, ?_⟩
  · have h1 := isSemiInvariant_mul hf hg
    have heq : (fun i => (k : ℤ) * w i + (l : ℤ) * w i) = (fun i => ((k + l : ℕ) : ℤ) * w i) := by
      funext i; push_cast; ring
    rwa [heq] at h1
  · exact mkAway_mul s f g k l

private lemma isLocalizedInvariant_sum {ι : Type*} {s : R6} {w : Fin 3 → ℤ}
    (hs : IsSemiInvariant w s) (S : Finset ι) (F : ι → Localization.Away s)
    (hF : ∀ i ∈ S, IsLocalizedInvariant s w (F i)) :
    IsLocalizedInvariant s w (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isLocalizedInvariant_C s w 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isLocalizedInvariant_add hs (hF a (Finset.mem_insert_self a S))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isLocalizedInvariant_pow {s : R6} {w : Fin 3 → ℤ} {a : Localization.Away s}
    (ha : IsLocalizedInvariant s w a) (n : ℕ) :
    IsLocalizedInvariant s w (a ^ n) := by
  induction n with
  | zero => simpa using isLocalizedInvariant_C s w 1
  | succ n ih => rw [pow_succ]; exact isLocalizedInvariant_mul ih ha

private lemma mkAway_as_sum (s f : R6) (k : ℕ) :
    mkAway s f k = ∑ m ∈ f.support,
      algebraMap ℂ (Localization.Away s) (MvPolynomial.coeff m f) *
        mkAway s (MvPolynomial.monomial m 1) k := by
  have hsum : f = ∑ m ∈ f.support, MvPolynomial.C (MvPolynomial.coeff m f) *
      MvPolynomial.monomial m 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  conv_lhs => rw [hsum]
  generalize f.support = S
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : mkAway s 0 k = mkAway s 0 0 := mkAway_eq_of_mul (by ring)
    rw [this, ← algebraMap_eq_mkAway, map_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : mkAway s (MvPolynomial.C (MvPolynomial.coeff a f) * MvPolynomial.monomial a 1 +
        ∑ x ∈ S, MvPolynomial.C (MvPolynomial.coeff x f) * MvPolynomial.monomial x 1) k =
      mkAway s (MvPolynomial.C (MvPolynomial.coeff a f) * MvPolynomial.monomial a 1) k +
        mkAway s (∑ x ∈ S, MvPolynomial.C (MvPolynomial.coeff x f) *
          MvPolynomial.monomial x 1) k := by
      rw [mkAway_add]; apply mkAway_eq_of_mul; ring
    rw [hadd, ih]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℂ R6 (Localization.Away s), algebraMap_eq_mkAway, mkAway_mul]
    simp

private lemma monomial_eq_vars (m : Fin 6 →₀ ℕ) :
    (MvPolynomial.monomial m 1 : R6) =
      varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
      varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
  rfl

-- Cyclic symmetry of `𝔸^6`, `R6`, and `Localization.Away`
private def cycIdx : Fin 6 ≃ Fin 6 where
  toFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 5
    | ⟨5, _⟩ => 3
  invFun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 5
    | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 4
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

private noncomputable def cycAlg : R6 ≃ₐ[ℂ] R6 :=
  MvPolynomial.renameEquiv ℂ cycIdx

private def cycA6 (p : A6) : A6 :=
  (fun i => p.1 (i + 1), fun i => p.2 (i + 1))

private def cycG (g : G) : G :=
  fun i => g (i + 1)

private lemma coordA6_cycA6 (p : A6) (j : Fin 6) :
    coordA6 p (cycIdx j) = coordA6 (cycA6 p) j := by
  fin_cases j <;> rfl

private lemma aeval_cycAlg (p : A6) (f : R6) :
    MvPolynomial.aeval (coordA6 p) (cycAlg f) = MvPolynomial.aeval (coordA6 (cycA6 p)) f := by
  simp only [cycAlg, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename]
  congr 2; funext j; exact coordA6_cycA6 p j

private lemma cycA6_torusAct (g : G) (p : A6) :
    cycA6 (torusAct g p) = torusAct (cycG g) (cycA6 p) := by
  ext i <;> fin_cases i <;> simp [cycA6, cycG, torusAct]

private lemma isSemiInvariant_const_cycAlg (c : ℤ) (f : R6) :
    IsSemiInvariant (fun _ => c) (cycAlg f) ↔ IsSemiInvariant (fun _ => c) f := by
  constructor
  · intro hf g p
    let g' : G := fun i => g (i + 2)
    let p' : A6 := (fun i => p.1 (i + 2), fun i => p.2 (i + 2))
    have hg : cycG g' = g := by funext i; fin_cases i <;> rfl
    have hp : cycA6 p' = p := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hprod : ∏ i : Fin 3, (g' i : ℂ) ^ c = ∏ i : Fin 3, (g i : ℂ) ^ c := by
      simp [g', Fin.prod_univ_three]; ring
    have := hf g' p'
    rw [aeval_cycAlg, aeval_cycAlg, cycA6_torusAct, hg, hp, hprod] at this
    exact this
  · intro hf g p
    rw [aeval_cycAlg, aeval_cycAlg, cycA6_torusAct, hf (cycG g) (cycA6 p)]
    congr 1
    simp [cycG, Fin.prod_univ_three]; ring

private lemma cycAlg_varX (i : Fin 3) : cycAlg (varX i) = varX (i + 1) := by
  fin_cases i <;> simp [cycAlg, varX, cycIdx]

private lemma cycAlg_varY (i : Fin 3) : cycAlg (varY i) = varY (i + 1) := by
  fin_cases i <;> simp [cycAlg, varY, cycIdx]

private lemma cycAlg_tPoly : cycAlg tPoly = tPoly := by
  simp only [tPoly, map_mul, cycAlg_varY]
  change varY 1 * varY 2 * varY 0 = varY 0 * varY 1 * varY 2
  ring

private lemma cycAlg_s1 (i : Fin 3) : cycAlg (s1 i) = s1 (i + 1) := by
  fin_cases i <;> simp [s1, map_mul, map_pow, cycAlg_varX, cycAlg_varY]

private lemma cycAlg_s2 (i : Fin 3) : cycAlg (s2 i) = s2 (i + 1) := by
  fin_cases i <;> simp [s2, map_mul, map_pow, cycAlg_varX, cycAlg_varY]

private noncomputable def cycLoc (s : R6) :
    Localization.Away s ≃ₐ[ℂ] Localization.Away (cycAlg s) := by
  have hmaps : Submonoid.powers s ≤ (Submonoid.powers (cycAlg s)).comap cycAlg.toRingHom := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, (map_pow cycAlg s k).symm⟩
  have hmaps_inv : Submonoid.powers (cycAlg s) ≤
      (Submonoid.powers s).comap cycAlg.symm.toRingHom := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp [map_pow]⟩
  let f : Localization.Away s →+* Localization.Away (cycAlg s) :=
    IsLocalization.map (Localization.Away (cycAlg s)) cycAlg.toRingHom hmaps
  let g : Localization.Away (cycAlg s) →+* Localization.Away s :=
    IsLocalization.map (Localization.Away s) cycAlg.symm.toRingHom hmaps_inv
  have hgf : g.comp f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply, RingHom.id_apply, f, g, IsLocalization.map_eq]
    exact congr_arg _ (cycAlg.symm_apply_apply x)
  have hfg : f.comp g = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (cycAlg s))
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply, RingHom.id_apply, f, g, IsLocalization.map_eq]
    exact congr_arg _ (cycAlg.apply_symm_apply x)
  exact
    { toFun := f
      invFun := g
      left_inv := fun a => RingHom.congr_fun hgf a
      right_inv := fun a => RingHom.congr_fun hfg a
      map_mul' := f.map_mul
      map_add' := f.map_add
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ R6, IsScalarTower.algebraMap_apply ℂ R6]
        simp only [f, IsLocalization.map_eq]
        exact congr_arg _ (cycAlg.commutes c) }

private lemma cycLoc_mkAway (s f : R6) (k : ℕ) :
    cycLoc s (mkAway s f k) = mkAway (cycAlg s) (cycAlg f) k := by
  have hmaps : Submonoid.powers s ≤ (Submonoid.powers (cycAlg s)).comap cycAlg.toRingHom := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, (map_pow cycAlg s n).symm⟩
  change IsLocalization.map (Localization.Away (cycAlg s)) cycAlg.toRingHom hmaps
    (Localization.mk (S := Submonoid.powers s) f ⟨s ^ k, ⟨k, rfl⟩⟩) =
    mkAway (cycAlg s) (cycAlg f) k
  rw [Localization.mk_eq_mk', IsLocalization.map_mk']
  unfold mkAway
  rw [Localization.mk_eq_mk']
  congr 1
  exact Subtype.ext (map_pow cycAlg s k)

private lemma cycLoc_symm_mkAway (s f : R6) (k : ℕ) :
    (cycLoc s).symm (mkAway (cycAlg s) f k) = mkAway s (cycAlg.symm f) k := by
  apply (cycLoc s).injective
  rw [AlgEquiv.apply_symm_apply, cycLoc_mkAway, AlgEquiv.apply_symm_apply]

private lemma cycLoc_algebraMap (s f : R6) :
    cycLoc s (algebraMap R6 (Localization.Away s) f) =
      algebraMap R6 (Localization.Away (cycAlg s)) (cycAlg f) := by
  rw [algebraMap_eq_mkAway, algebraMap_eq_mkAway, cycLoc_mkAway]

private lemma cycLoc_isLocalizedInvariant (s : R6) (c : ℤ) (a : Localization.Away (cycAlg s)) :
    IsLocalizedInvariant (cycAlg s) (fun _ => c) a ↔
      IsLocalizedInvariant s (fun _ => c) ((cycLoc s).symm a) := by
  constructor
  · rintro ⟨k, f, hf, rfl⟩
    refine ⟨k, cycAlg.symm f, ?_, cycLoc_symm_mkAway s f k⟩
    rw [← isSemiInvariant_const_cycAlg ((k : ℤ) * c), AlgEquiv.apply_symm_apply]
    exact hf
  · rintro ⟨k, f, hf, heq⟩
    refine ⟨k, cycAlg f, (isSemiInvariant_const_cycAlg ((k : ℤ) * c) f).mpr hf, ?_⟩
    have := congr_arg (cycLoc s) heq
    rw [AlgEquiv.apply_symm_apply] at this
    change a = cycLoc s (mkAway s f k) at this
    rw [cycLoc_mkAway] at this
    exact this

-- Chart U_0: D_+(s0) ≅ 𝔸^3
lemma chart_U0 :
    ∃ φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Localization.Away s0,
      Function.Injective φ ∧
      Set.range φ = {a | IsLocalizedInvariant s0 (fun _ => 1) a} ∧
      φ (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
        algebraMap R6 (Localization.Away s0) tPoly := by
  let u : Fin 3 → Localization.Away s0 := fun i => mkAway s0 (s1 i) 2
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Localization.Away s0 := MvPolynomial.aeval u
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro P Q hPQ
    apply MvPolynomial.funext
    intro c
    let p : A6 := (fun _ => 1, c)
    have hs0p : MvPolynomial.aeval (coordA6 p) s0 = 1 := by simp [s0, p]
    have hev : ∀ F : MvPolynomial (Fin 3) ℂ,
        evalLoc s0 p (by rw [hs0p]; exact one_ne_zero) (φ F) = MvPolynomial.eval c F := by
      intro F
      rw [← aeval_eq_eval]
      have hcomp : ((evalLoc s0 p (by rw [hs0p]; exact one_ne_zero)).comp φ.toRingHom) F =
          (MvPolynomial.aeval c).toRingHom F := by
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro z
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            φ, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
          rw [IsScalarTower.algebraMap_apply ℂ R6, algebraMap_eq_mkAway,
            evalLoc_mkAway_one s0 p hs0p]
          simp
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            φ, MvPolynomial.aeval_X, u]
          rw [evalLoc_mkAway_one s0 p hs0p]
          simp [s1, p]
      exact hcomp
    rw [← hev P, ← hev Q, hPQ]
  · ext a
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, rfl⟩
      rw [P.as_sum, map_sum]
      refine isLocalizedInvariant_sum isSemiInvariant_s0 _ _ fun m _ => ?_
      rw [MvPolynomial.aeval_monomial]
      apply isLocalizedInvariant_mul (isLocalizedInvariant_C s0 _ _)
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      have hu : ∀ i : Fin 3, IsLocalizedInvariant s0 (fun _ => 1) (u i) := fun i =>
        ⟨2, s1 i, by simpa using isSemiInvariant_s1 i, rfl⟩
      exact isLocalizedInvariant_mul
        (isLocalizedInvariant_mul (isLocalizedInvariant_pow (hu 0) _)
          (isLocalizedInvariant_pow (hu 1) _))
        (isLocalizedInvariant_pow (hu 2) _)
    · rintro ⟨k, f, hf, rfl⟩
      rw [isSemiInvariant_iff] at hf
      rw [show Localization.mk (S := Submonoid.powers s0) f ⟨s0 ^ k, ⟨k, rfl⟩⟩ =
          mkAway s0 f k from rfl,
        mkAway_as_sum]
      refine ⟨∑ m ∈ f.support, MvPolynomial.C (MvPolynomial.coeff m f) *
          (MvPolynomial.X 0 ^ m 3 * MvPolynomial.X 1 ^ m 4 * MvPolynomial.X 2 ^ m 5), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [map_mul, map_pow, φ, MvPolynomial.aeval_C, MvPolynomial.aeval_X, u]
      congr 1
      rw [mkAway_pow, mkAway_pow, mkAway_pow, mkAway_mul, mkAway_mul]
      apply mkAway_eq_of_mul
      have hw0 := congr_fun (hf m hm) 0
      have hw1 := congr_fun (hf m hm) 1
      have hw2 := congr_fun (hf m hm) 2
      rw [monWeight_0] at hw0; rw [monWeight_1] at hw1; rw [monWeight_2] at hw2
      simp only [mul_one] at hw0 hw1 hw2
      have e0 : 3 * m 4 + 3 * m 5 + k = m 0 + (2 * m 3 + 2 * m 4 + 2 * m 5) := by omega
      have e1 : 3 * m 3 + 3 * m 5 + k = m 1 + (2 * m 3 + 2 * m 4 + 2 * m 5) := by omega
      have e2 : 3 * m 3 + 3 * m 4 + k = m 2 + (2 * m 3 + 2 * m 4 + 2 * m 5) := by omega
      rw [monomial_eq_vars]
      simp only [s1, s0, mul_pow, ← pow_mul]
      have hL :
          (varX 1 ^ (3 * m 3) * varX 2 ^ (3 * m 3) * varY 0 ^ m 3) *
          (varX 2 ^ (3 * m 4) * varX 0 ^ (3 * m 4) * varY 1 ^ m 4) *
          (varX 0 ^ (3 * m 5) * varX 1 ^ (3 * m 5) * varY 2 ^ m 5) *
          (varX 0 ^ k * varX 1 ^ k * varX 2 ^ k) =
          varX 0 ^ (3 * m 4 + 3 * m 5 + k) * varX 1 ^ (3 * m 3 + 3 * m 5 + k) *
          varX 2 ^ (3 * m 3 + 3 * m 4 + k) * varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 := by
        simp only [pow_add]; ring
      have hR :
          varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
          varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
          (varX 0 ^ (2 * m 3 + 2 * m 4 + 2 * m 5) *
           varX 1 ^ (2 * m 3 + 2 * m 4 + 2 * m 5) *
           varX 2 ^ (2 * m 3 + 2 * m 4 + 2 * m 5)) =
          varX 0 ^ (m 0 + (2 * m 3 + 2 * m 4 + 2 * m 5)) *
          varX 1 ^ (m 1 + (2 * m 3 + 2 * m 4 + 2 * m 5)) *
          varX 2 ^ (m 2 + (2 * m 3 + 2 * m 4 + 2 * m 5)) *
          varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 := by
        simp only [pow_add]; ring
      change (varX 1 ^ (3 * m 3) * varX 2 ^ (3 * m 3) * varY 0 ^ m 3) *
          (varX 2 ^ (3 * m 4) * varX 0 ^ (3 * m 4) * varY 1 ^ m 4) *
          (varX 0 ^ (3 * m 5) * varX 1 ^ (3 * m 5) * varY 2 ^ m 5) *
          (varX 0 ^ k * varX 1 ^ k * varX 2 ^ k) =
        varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
          varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
          (varX 0 ^ (2 * m 3 + 2 * m 4 + 2 * m 5) *
           varX 1 ^ (2 * m 3 + 2 * m 4 + 2 * m 5) *
           varX 2 ^ (2 * m 3 + 2 * m 4 + 2 * m 5))
      rw [hL, hR, e0, e1, e2]
  · simp only [φ, map_mul, MvPolynomial.aeval_X, u, mkAway_mul, algebraMap_eq_mkAway]
    apply mkAway_eq_of_mul
    change s1 0 * s1 1 * s1 2 * s0 ^ 0 = tPoly * s0 ^ (2 + 2 + 2)
    simp only [s1, s0, tPoly, pow_zero, mul_one]
    change (varX 1 ^ 3 * varX 2 ^ 3 * varY 0) * (varX 2 ^ 3 * varX 0 ^ 3 * varY 1) *
      (varX 0 ^ 3 * varX 1 ^ 3 * varY 2) =
      (varY 0 * varY 1 * varY 2) * (varX 0 * varX 1 * varX 2) ^ 6
    ring

-- Chart U_{1,0}: D_+(s1 0) ≅ 𝔸^3 / μ_2
private lemma mem_mu2Inv_iff (P : MvPolynomial (Fin 3) ℂ) :
    P ∈ mu2Inv ↔ ∀ m ∈ P.support, 2 ∣ (m 0 + m 1 + m 2) := by
  have hneg : ∀ m : Fin 3 →₀ ℕ, ∀ c : ℂ,
      MvPolynomial.aeval (fun j : Fin 3 => -(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ))
        (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m ((-1 : ℂ) ^ (m 0 + m 1 + m 2) * c) := by
    intro m c
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
    have hpow : ∀ (x : MvPolynomial (Fin 3) ℂ) (n : ℕ),
        (-x) ^ n = MvPolynomial.C ((-1 : ℂ) ^ n) * x ^ n := by
      intro x n
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [hpow, hpow, hpow, pow_add, pow_add]
    simp only [map_mul]
    change MvPolynomial.C c * _ = _
    ring
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      MvPolynomial.coeff m
        (MvPolynomial.aeval (fun j : Fin 3 => -(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)) P) =
      (-1 : ℂ) ^ (m 0 + m 1 + m 2) * MvPolynomial.coeff m P := by
    intro m
    conv_lhs => rw [P.as_sum, map_sum]
    simp only [hneg, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, mul_zero]
  change MvPolynomial.aeval
    (fun j : Fin 3 => -(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)) P = P ↔ _
  rw [MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have hcm := h m
    rw [hcoeff m] at hcm
    have hne : MvPolynomial.coeff m P ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hone : (-1 : ℂ) ^ (m 0 + m 1 + m 2) = 1 :=
      mul_right_cancel₀ hne (by rw [one_mul]; exact hcm)
    rcases Nat.even_or_odd (m 0 + m 1 + m 2) with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨d, by omega⟩
    · rw [hd, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hone
      norm_num at hone
  · intro h m
    rw [hcoeff m]
    by_cases hm : m ∈ P.support
    · rcases h m hm with ⟨d, hd⟩
      rw [hd, pow_mul]; norm_num
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]

private noncomputable def evenMon0 (m : Fin 3 →₀ ℕ) : Localization.Away (s1 0) :=
  let p := m 0; let q := m 1; let r := m 2; let k := p + q + r
  mkAway (s1 0)
    (varX 0 ^ p * varX 1 ^ ((5 * p + 3 * q + 9 * r) / 2) *
     varX 2 ^ ((5 * p + 9 * q + 3 * r) / 2) *
     varY 0 ^ ((p + 3 * q + 3 * r) / 2) * varY 1 ^ q * varY 2 ^ r) k

private lemma evenMon0_zero : evenMon0 0 = 1 := by
  simp only [evenMon0, Finsupp.coe_zero, Pi.zero_apply, mul_zero, add_zero, Nat.zero_div,
    pow_zero, mul_one]
  rw [← algebraMap_eq_mkAway, map_one]

private lemma evenMon0_add {m n : Fin 3 →₀ ℕ}
    (hm : 2 ∣ m 0 + m 1 + m 2) (hn : 2 ∣ n 0 + n 1 + n 2) :
    evenMon0 (m + n) = evenMon0 m * evenMon0 n := by
  simp only [evenMon0, Finsupp.coe_add, Pi.add_apply, mkAway_mul]
  have d1 : (5 * (m 0 + n 0) + 3 * (m 1 + n 1) + 9 * (m 2 + n 2)) / 2 =
      (5 * m 0 + 3 * m 1 + 9 * m 2) / 2 + (5 * n 0 + 3 * n 1 + 9 * n 2) / 2 := by omega
  have d2 : (5 * (m 0 + n 0) + 9 * (m 1 + n 1) + 3 * (m 2 + n 2)) / 2 =
      (5 * m 0 + 9 * m 1 + 3 * m 2) / 2 + (5 * n 0 + 9 * n 1 + 3 * n 2) / 2 := by omega
  have d3 : (m 0 + n 0 + 3 * (m 1 + n 1) + 3 * (m 2 + n 2)) / 2 =
      (m 0 + 3 * m 1 + 3 * m 2) / 2 + (n 0 + 3 * n 1 + 3 * n 2) / 2 := by omega
  have dk : m 0 + n 0 + (m 1 + n 1) + (m 2 + n 2) = (m 0 + m 1 + m 2) + (n 0 + n 1 + n 2) := by
    omega
  rw [d1, d2, d3, dk]
  exact congr_arg (fun F => mkAway (s1 0) F _) (by simp only [pow_add]; ring)

private lemma evenMon0_isLocInv {m : Fin 3 →₀ ℕ} (hm : 2 ∣ m 0 + m 1 + m 2) :
    IsLocalizedInvariant (s1 0) (fun _ => 2) (evenMon0 m) := by
  refine ⟨m 0 + m 1 + m 2, _, ?_, rfl⟩
  rw [isSemiInvariant_iff]
  set p := m 0; set q := m 1; set r := m 2
  set a1 := (5 * p + 3 * q + 9 * r) / 2
  set a2 := (5 * p + 9 * q + 3 * r) / 2
  set b0 := (p + 3 * q + 3 * r) / 2
  have hm_eq : varX 0 ^ p * varX 1 ^ a1 * varX 2 ^ a2 * varY 0 ^ b0 * varY 1 ^ q * varY 2 ^ r =
      (MvPolynomial.monomial (mkExp6 p a1 a2 b0 q r) 1 : R6) := by
    rw [monomial_eq_vars, mkExp6_0, mkExp6_1, mkExp6_2, mkExp6_3, mkExp6_4, mkExp6_5]
  rw [hm_eq]
  intro n hn
  have hne : n = mkExp6 p a1 a2 b0 q r := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hn
    by_contra h; exact hn (if_neg (Ne.symm h))
  subst hne
  funext i
  fin_cases i
  · change monWeight (mkExp6 p a1 a2 b0 q r) 0 = ↑(p + q + r) * 2
    rw [monWeight_0, mkExp6_0, mkExp6_3, mkExp6_4, mkExp6_5]; omega
  · change monWeight (mkExp6 p a1 a2 b0 q r) 1 = ↑(p + q + r) * 2
    rw [monWeight_1, mkExp6_1, mkExp6_3, mkExp6_4, mkExp6_5]; omega
  · change monWeight (mkExp6 p a1 a2 b0 q r) 2 = ↑(p + q + r) * 2
    rw [monWeight_2, mkExp6_2, mkExp6_3, mkExp6_4, mkExp6_5]; omega

private noncomputable def rawMu2Map (P : MvPolynomial (Fin 3) ℂ) : Localization.Away (s1 0) :=
  ∑ m ∈ P.support, algebraMap ℂ (Localization.Away (s1 0)) (MvPolynomial.coeff m P) * evenMon0 m

private lemma rawMu2Map_zero : rawMu2Map 0 = 0 := by
  simp [rawMu2Map]

private lemma rawMu2Map_add (P Q : MvPolynomial (Fin 3) ℂ) :
    rawMu2Map (P + Q) = rawMu2Map P + rawMu2Map Q := by
  classical
  let S := P.support ∪ Q.support
  have hsub : ∀ F : MvPolynomial (Fin 3) ℂ, F.support ⊆ S →
      rawMu2Map F = ∑ m ∈ S,
        algebraMap ℂ (Localization.Away (s1 0)) (MvPolynomial.coeff m F) * evenMon0 m := by
    intro F hFS
    unfold rawMu2Map
    refine Finset.sum_subset hFS fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, zero_mul]
  rw [hsub (P + Q) (MvPolynomial.support_add), hsub P Finset.subset_union_left,
    hsub Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, map_add, add_mul]

private lemma rawMu2Map_sum {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial (Fin 3) ℂ) :
    rawMu2Map (∑ i ∈ S, F i) = ∑ i ∈ S, rawMu2Map (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rawMu2Map_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, rawMu2Map_add, ih, Finset.sum_insert ha]

private lemma rawMu2Map_monomial (m : Fin 3 →₀ ℕ) (c : ℂ) :
    rawMu2Map (MvPolynomial.monomial m c) =
      algebraMap ℂ (Localization.Away (s1 0)) c * evenMon0 m := by
  by_cases hc : c = 0
  · subst hc; simp [rawMu2Map_zero]
  · unfold rawMu2Map
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

private lemma chart_U1_zero :
    ∃ φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 0),
      Function.Injective φ ∧
      Set.range φ = {a | IsLocalizedInvariant (s1 0) (fun _ => 2) a} ∧
      ∃ h : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv,
        φ ⟨MvPolynomial.X 1 * MvPolynomial.X 2, h⟩ =
          algebraMap R6 (Localization.Away (s1 0)) tPoly := by
  let φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 0) :=
    { toFun := fun P => rawMu2Map P.1
      map_one' := by
        change rawMu2Map (1 : MvPolynomial (Fin 3) ℂ) = 1
        rw [show (1 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial 0 1 from rfl,
          rawMu2Map_monomial, map_one, one_mul, evenMon0_zero]
      map_mul' := fun P Q => by
        have hP := (mem_mu2Inv_iff P.1).mp P.2
        have hQ := (mem_mu2Inv_iff Q.1).mp Q.2
        change rawMu2Map (P.1 * Q.1) = rawMu2Map P.1 * rawMu2Map Q.1
        conv_lhs => rw [P.1.as_sum, Q.1.as_sum, Finset.sum_mul]
        rw [rawMu2Map_sum]
        conv_rhs => unfold rawMu2Map
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mul_sum, rawMu2Map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [MvPolynomial.monomial_mul, rawMu2Map_monomial, map_mul,
          evenMon0_add (hP m hm) (hQ n hn)]
        ring
      map_zero' := rawMu2Map_zero
      map_add' := fun P Q => rawMu2Map_add P.1 Q.1
      commutes' := fun c => by
        change rawMu2Map (MvPolynomial.C c) = _
        rw [MvPolynomial.C_apply, rawMu2Map_monomial, evenMon0_zero, mul_one] }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro P Q hPQ
    apply Subtype.ext
    apply MvPolynomial.funext
    intro c
    let p : A6 := (![c 0, 1, 1], ![1, c 1, c 2])
    have hs1p : MvPolynomial.aeval (coordA6 p) (s1 0) = 1 := by
      simp [s1, p]
    have hev : ∀ F : ↥mu2Inv,
        evalLoc (s1 0) p (by rw [hs1p]; exact one_ne_zero) (φ F) = MvPolynomial.eval c F.1 := by
      intro F
      change evalLoc (s1 0) p _ (rawMu2Map F.1) = _
      unfold rawMu2Map
      rw [map_sum]
      conv_rhs => rw [F.1.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, IsScalarTower.algebraMap_apply ℂ R6, algebraMap_eq_mkAway,
        evalLoc_mkAway_one (s1 0) p hs1p]
      simp only [evenMon0, evalLoc_mkAway_one (s1 0) p hs1p, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, aeval_varX, aeval_varY,
        p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_pow, mul_one, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rw [← hev P, ← hev Q, hPQ]
  · ext a
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, rfl⟩
      have hP := (mem_mu2Inv_iff P.1).mp P.2
      exact isLocalizedInvariant_sum (isSemiInvariant_s1 0) _ _ fun m hm =>
        isLocalizedInvariant_mul (isLocalizedInvariant_C _ _ _) (evenMon0_isLocInv (hP m hm))
    · rintro ⟨k, g, hg, rfl⟩
      rw [isSemiInvariant_iff] at hg
      rw [show Localization.mk (S := Submonoid.powers (s1 0)) g ⟨(s1 0) ^ k, ⟨k, rfl⟩⟩ =
        mkAway (s1 0) g k from rfl, mkAway_as_sum]
      let P_raw : MvPolynomial (Fin 3) ℂ := ∑ m ∈ g.support,
        MvPolynomial.monomial (mkExp3 (m 0) (m 4) (m 5)) (MvPolynomial.coeff m g)
      have hPmem : P_raw ∈ mu2Inv := by
        rw [mem_mu2Inv_iff]
        intro n hn
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hn
        obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h
        · subst h
          have hw0 := congr_fun (hg m hm) 0
          dsimp only at hw0
          rw [monWeight_0] at hw0
          rw [mkExp3_0, mkExp3_1, mkExp3_2]; omega
        · exact absurd rfl hne
      refine ⟨⟨P_raw, hPmem⟩, ?_⟩
      change rawMu2Map P_raw = _
      rw [rawMu2Map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [rawMu2Map_monomial]
      congr 1
      have hw0 := congr_fun (hg m hm) 0
      have hw1 := congr_fun (hg m hm) 1
      have hw2 := congr_fun (hg m hm) 2
      dsimp only at hw0 hw1 hw2
      rw [monWeight_0] at hw0; rw [monWeight_1] at hw1; rw [monWeight_2] at hw2
      simp only [evenMon0, mkExp3_0, mkExp3_1, mkExp3_2]
      apply mkAway_eq_of_mul
      rw [monomial_eq_vars]
      simp only [s1, mul_pow, ← pow_mul]
      set p := m 0; set q := m 4; set r := m 5
      set a1 := (5 * p + 3 * q + 9 * r) / 2
      set a2 := (5 * p + 9 * q + 3 * r) / 2
      set b0 := (p + 3 * q + 3 * r) / 2
      have ea1 : a1 + 3 * k = m 1 + 3 * (p + q + r) := by omega
      have ea2 : a2 + 3 * k = m 2 + 3 * (p + q + r) := by omega
      have eb0 : b0 + k = m 3 + (p + q + r) := by omega
      change varX 0 ^ p * varX 1 ^ a1 * varX 2 ^ a2 * varY 0 ^ b0 * varY 1 ^ q * varY 2 ^ r *
          (varX 1 ^ (3 * k) * varX 2 ^ (3 * k) * varY 0 ^ k) =
        varX 0 ^ p * varX 1 ^ m 1 * varX 2 ^ m 2 * varY 0 ^ m 3 * varY 1 ^ q * varY 2 ^ r *
          (varX 1 ^ (3 * (p + q + r)) * varX 2 ^ (3 * (p + q + r)) * varY 0 ^ (p + q + r))
      have hL : varX 0 ^ p * varX 1 ^ a1 * varX 2 ^ a2 * varY 0 ^ b0 * varY 1 ^ q * varY 2 ^ r *
          (varX 1 ^ (3 * k) * varX 2 ^ (3 * k) * varY 0 ^ k) =
          varX 0 ^ p * varX 1 ^ (a1 + 3 * k) * varX 2 ^ (a2 + 3 * k) *
          varY 0 ^ (b0 + k) * varY 1 ^ q * varY 2 ^ r := by simp only [pow_add]; ring
      have hR : varX 0 ^ p * varX 1 ^ m 1 * varX 2 ^ m 2 * varY 0 ^ m 3 * varY 1 ^ q * varY 2 ^ r *
          (varX 1 ^ (3 * (p + q + r)) * varX 2 ^ (3 * (p + q + r)) * varY 0 ^ (p + q + r)) =
          varX 0 ^ p * varX 1 ^ (m 1 + 3 * (p + q + r)) * varX 2 ^ (m 2 + 3 * (p + q + r)) *
          varY 0 ^ (m 3 + (p + q + r)) * varY 1 ^ q * varY 2 ^ r := by simp only [pow_add]; ring
      rw [hL, hR, ea1, ea2, eb0]
  · have hX : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.monomial (mkExp3 0 1 1) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
        mkExp3_0, mkExp3_1, mkExp3_2]
      simp
    have hmem : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv := by
      rw [mem_mu2Inv_iff, hX]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h
      · subst h; rw [mkExp3_0, mkExp3_1, mkExp3_2]
      · exact absurd rfl hm
    refine ⟨hmem, ?_⟩
    change rawMu2Map (MvPolynomial.X 1 * MvPolynomial.X 2) = _
    rw [hX, rawMu2Map_monomial, map_one, one_mul, algebraMap_eq_mkAway]
    simp only [evenMon0, mkExp3_0, mkExp3_1, mkExp3_2]
    apply mkAway_eq_of_mul
    simp only [s1, tPoly]
    change varX 0 ^ 0 * varX 1 ^ 6 * varX 2 ^ 6 * varY 0 ^ 3 * varY 1 ^ 1 * varY 2 ^ 1 *
        (varX 1 ^ 3 * varX 2 ^ 3 * varY 0) ^ 0 =
      varY 0 * varY 1 * varY 2 * (varX 1 ^ 3 * varX 2 ^ 3 * varY 0) ^ 2
    ring

lemma chart_U1 (i : Fin 3) :
    ∃ φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 i),
      Function.Injective φ ∧
      Set.range φ = {a | IsLocalizedInvariant (s1 i) (fun _ => 2) a} ∧
      ∃ h : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv,
        φ ⟨MvPolynomial.X 1 * MvPolynomial.X 2, h⟩ =
          algebraMap R6 (Localization.Away (s1 i)) tPoly := by
  have step : ∀ j : Fin 3,
      (∃ φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 j),
        Function.Injective φ ∧
        Set.range φ = {a | IsLocalizedInvariant (s1 j) (fun _ => 2) a} ∧
        ∃ h : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv,
          φ ⟨MvPolynomial.X 1 * MvPolynomial.X 2, h⟩ =
            algebraMap R6 (Localization.Away (s1 j)) tPoly) →
      (∃ φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 (j + 1)),
        Function.Injective φ ∧
        Set.range φ = {a | IsLocalizedInvariant (s1 (j + 1)) (fun _ => 2) a} ∧
        ∃ h : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv,
          φ ⟨MvPolynomial.X 1 * MvPolynomial.X 2, h⟩ =
            algebraMap R6 (Localization.Away (s1 (j + 1))) tPoly) := by
    rintro j ⟨φ, hinj, hrange, hmem, ht⟩
    rw [← cycAlg_s1 j]
    refine ⟨(cycLoc (s1 j)).toAlgHom.comp φ, (cycLoc (s1 j)).injective.comp hinj, ?_, hmem, ?_⟩
    · ext a
      simp only [Set.mem_range, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Set.mem_ofPred_eq]
      rw [cycLoc_isLocalizedInvariant]
      have hmem_iff := Set.ext_iff.mp hrange ((cycLoc (s1 j)).symm a)
      simp only [Set.mem_range, Set.mem_ofPred_eq] at hmem_iff
      rw [← hmem_iff]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, ((cycLoc (s1 j)).symm_apply_apply _).symm⟩
      · rintro ⟨x, hx⟩; exact ⟨x, by rw [hx, (cycLoc (s1 j)).apply_symm_apply]⟩
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ht, cycLoc_algebraMap, cycAlg_tPoly]
  fin_cases i
  · exact chart_U1_zero
  · exact step 0 chart_U1_zero
  · exact step 1 (step 0 chart_U1_zero)

-- Chart U_{2,2}: D_+(s2 2) ≅ {u v = w^3} × 𝔸^1
private noncomputable def I_A2 : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 3} :
    Set (MvPolynomial (Fin 4) ℂ))

private noncomputable def redExp (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  if m 1 ≤ m 0 then mkExp4 (m 0 - m 1) 0 (m 2 + 3 * m 1) (m 3)
  else mkExp4 0 (m 1 - m 0) (m 2 + 3 * m 0) (m 3)

private noncomputable def embedA2Exp (m : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
  mkExp3 (3 * m 0 + m 2) (3 * m 1 + m 2) (m 3)

private lemma embedA2Exp_injOn {m n : Fin 4 →₀ ℕ}
    (hm : m 0 = 0 ∨ m 1 = 0) (hn : n 0 = 0 ∨ n 1 = 0)
    (heq : embedA2Exp m = embedA2Exp n) : m = n := by
  have h0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
  have h1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
  have h2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq
  simp only [embedA2Exp, mkExp3_0, mkExp3_1, mkExp3_2] at h0 h1 h2
  ext j; fin_cases j <;> simp <;> omega

private lemma monomial_sub_redExp_mem_I (m : Fin 4 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial m c - MvPolynomial.monomial (redExp m) c ∈ I_A2 := by
  have hdvd : ∀ k : ℕ,
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ k -
        (MvPolynomial.X 2 ^ 3) ^ k ∈ I_A2 := by
    intro k
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) (MvPolynomial.X 2 ^ 3) k
    rw [hq]
    exact Ideal.mul_mem_right q I_A2 (Ideal.subset_span rfl)
  have hmon : ∀ e : Fin 4 →₀ ℕ, MvPolynomial.monomial e c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 *
        MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3) := by
    intro e
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
  rw [hmon m, hmon (redExp m)]
  unfold redExp
  split_ifs with hle
  · rw [mkExp4_0, mkExp4_1, mkExp4_2, mkExp4_3]
    have hp0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) ^ m 0 =
        MvPolynomial.X 0 ^ (m 0 - m 1) * MvPolynomial.X 0 ^ m 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    convert Ideal.mul_mem_left I_A2
      (MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0 - m 1) * MvPolynomial.X 2 ^ m 2 *
        MvPolynomial.X 3 ^ m 3) (hdvd (m 1)) using 1
    rw [hp0]; simp only [pow_add, pow_zero, mul_pow, ← pow_mul]; ring
  · rw [mkExp4_0, mkExp4_1, mkExp4_2, mkExp4_3]
    have hp1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ m 1 =
        MvPolynomial.X 1 ^ (m 1 - m 0) * MvPolynomial.X 1 ^ m 0 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_not_ge hle)]
    convert Ideal.mul_mem_left I_A2
      (MvPolynomial.C c * MvPolynomial.X 1 ^ (m 1 - m 0) * MvPolynomial.X 2 ^ m 2 *
        MvPolynomial.X 3 ^ m 3) (hdvd (m 0)) using 1
    rw [hp1]; simp only [pow_add, pow_zero, mul_pow, ← pow_mul]; ring

private lemma chart_U2_two :
    ∃ φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 2),
      Function.Injective φ ∧
      Set.range φ = {a | IsLocalizedInvariant (s2 2) (fun _ => 1) a} ∧
      φ (Ideal.Quotient.mk _ (MvPolynomial.X 3)) =
        algebraMap R6 (Localization.Away (s2 2)) tPoly := by
  let g0 : Localization.Away (s2 2) := mkAway (s2 2) (varX 0 ^ 3 * varX 2 ^ 3 * varY 1) 2
  let g1 : Localization.Away (s2 2) := mkAway (s2 2) (varX 1 ^ 3 * varX 2 ^ 3 * varY 0) 2
  let g2 : Localization.Away (s2 2) := mkAway (s2 2) (varX 0 * varX 1 * varX 2) 1
  let g3 : Localization.Away (s2 2) := algebraMap R6 (Localization.Away (s2 2)) tPoly
  let ψ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Localization.Away (s2 2) :=
    MvPolynomial.aeval ![g0, g1, g2, g3]
  have hrel : ψ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 3) = 0 := by
    simp only [ψ, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, g0, g1, g2, mkAway_mul, mkAway_pow]
    rw [sub_eq_zero]
    apply mkAway_eq_of_mul
    simp only [s2]
    change (varX 0 ^ 3 * varX 2 ^ 3 * varY 1) * (varX 1 ^ 3 * varX 2 ^ 3 * varY 0) *
        (varX 2 ^ 3 * varY 0 * varY 1) ^ 3 =
      (varX 0 * varX 1 * varX 2) ^ 3 * (varX 2 ^ 3 * varY 0 * varY 1) ^ 4
    ring
  have hker : ∀ a ∈ I_A2, ψ a = 0 := by
    intro a ha
    rw [I_A2, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul, hrel, zero_mul]
  let φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 2) :=
    Ideal.Quotient.liftₐ I_A2 ψ hker
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y hxy
    have hdiff : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (x - y)
    rw [← hP] at hdiff ⊢
    change φ (Ideal.Quotient.mk I_A2 P) = 0 at hdiff
    change Ideal.Quotient.mk I_A2 P = 0
    let Q : MvPolynomial (Fin 4) ℂ := ∑ m ∈ P.support,
      MvPolynomial.monomial (redExp m) (MvPolynomial.coeff m P)
    have hPQ : P - Q ∈ I_A2 := by
      have hsub : P - Q = ∑ m ∈ P.support,
          (MvPolynomial.monomial m (MvPolynomial.coeff m P) -
            MvPolynomial.monomial (redExp m) (MvPolynomial.coeff m P)) := by
        rw [Finset.sum_sub_distrib, ← P.as_sum]
      rw [hsub]
      exact Ideal.sum_mem I_A2 fun m _ => monomial_sub_redExp_mem_I m (MvPolynomial.coeff m P)
    have hmk : Ideal.Quotient.mk I_A2 P = Ideal.Quotient.mk I_A2 Q :=
      Ideal.Quotient.eq.mpr hPQ
    rw [hmk] at hdiff ⊢
    have hQred : ∀ m ∈ Q.support, m 0 = 0 ∨ m 1 = 0 := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨n, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq
        unfold redExp
        split_ifs
        · exact Or.inr (mkExp4_1 _ _ _ _)
        · exact Or.inl (mkExp4_0 _ _ _ _)
      · exact absurd rfl hne
    have hψQ : ψ Q = 0 := hdiff
    let emb : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ 3,
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 3,
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 1,
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)]
    let E : MvPolynomial (Fin 3) ℂ := emb Q
    have hE0 : E = 0 := by
      apply MvPolynomial.funext
      intro v
      let p : A6 := (![v 0, v 1, 1], ![1, 1, v 2])
      have hs2p : MvPolynomial.aeval (coordA6 p) (s2 2) = 1 := by
        simp [s2, p]
      have hev : ∀ F : MvPolynomial (Fin 4) ℂ,
          evalLoc (s2 2) p (by rw [hs2p]; exact one_ne_zero) (ψ F) =
            MvPolynomial.eval v (emb F) := by
        intro F
        have hcomp : ((evalLoc (s2 2) p (by rw [hs2p]; exact one_ne_zero)).comp ψ.toRingHom) F =
            ((MvPolynomial.aeval v).comp emb).toRingHom F := by
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro z
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
              ψ, emb, MvPolynomial.aeval_C]
            rw [IsScalarTower.algebraMap_apply ℂ R6, algebraMap_eq_mkAway,
              evalLoc_mkAway_one (s2 2) p hs2p]
            simp
          · intro j
            fin_cases j
            · simp [ψ, emb, g0, evalLoc_mkAway_one (s2 2) p hs2p, p]
            · simp [ψ, emb, g1, evalLoc_mkAway_one (s2 2) p hs2p, p]
            · simp [ψ, emb, g2, evalLoc_mkAway_one (s2 2) p hs2p, p]
            · simp [ψ, emb, g3, algebraMap_eq_mkAway, evalLoc_mkAway_one (s2 2) p hs2p,
                tPoly, p]
        exact hcomp
      rw [← hev Q, hψQ, map_zero, map_zero]
    have hQ0 : Q = 0 := by
      ext m
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hm : m ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
      have hEm : MvPolynomial.coeff (embedA2Exp m) E = 0 := by
        rw [hE0, MvPolynomial.coeff_zero]
      have hEmon : ∀ n : Fin 4 →₀ ℕ, ∀ c : ℂ,
          emb (MvPolynomial.monomial n c) = MvPolynomial.monomial (embedA2Exp n) c := by
        intro n c
        rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, Fin.prod_univ_three]
        simp only [embedA2Exp, mkExp3_0, mkExp3_1, mkExp3_2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_pow, pow_add, ← pow_mul]
        change MvPolynomial.C c * _ = MvPolynomial.C c * _
        ring
      have hEsum : E = ∑ n ∈ Q.support, MvPolynomial.monomial (embedA2Exp n)
          (MvPolynomial.coeff n Q) := by
        unfold E
        conv_lhs => rw [Q.as_sum, map_sum]
        exact Finset.sum_congr rfl fun n _ => hEmon n _
      rw [hEsum, MvPolynomial.coeff_sum] at hEm
      have hsingle : (∑ n ∈ Q.support,
          MvPolynomial.coeff (embedA2Exp m) (MvPolynomial.monomial (embedA2Exp n)
            (MvPolynomial.coeff n Q))) = MvPolynomial.coeff m Q := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n hn hnm
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hnm (embedA2Exp_injOn (hQred n hn) (hQred m hm) heq)
        · intro h; exact absurd hm h
      rw [hsingle] at hEm
      exact hne hEm
    rw [hQ0, map_zero]
  · ext a
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      change IsLocalizedInvariant (s2 2) (fun _ => 1) (ψ P)
      rw [P.as_sum, map_sum]
      refine isLocalizedInvariant_sum (isSemiInvariant_s2 2) _ _ fun m _ => ?_
      rw [MvPolynomial.aeval_monomial]
      apply isLocalizedInvariant_mul (isLocalizedInvariant_C _ _ _)
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      have hg0 : IsLocalizedInvariant (s2 2) (fun _ => 1) g0 := by
        refine ⟨2, varX 0 ^ 3 * varX 2 ^ 3 * varY 1, ?_, rfl⟩
        have h1 := isSemiInvariant_s1 1
        have heq : varX 0 ^ 3 * varX 2 ^ 3 * varY 1 = s1 1 := by
          simp only [s1]; change varX 0 ^ 3 * varX 2 ^ 3 * varY 1 =
            varX 2 ^ 3 * varX 0 ^ 3 * varY 1; ring
        rw [heq]; simpa using h1
      have hg1 : IsLocalizedInvariant (s2 2) (fun _ => 1) g1 := by
        refine ⟨2, varX 1 ^ 3 * varX 2 ^ 3 * varY 0, ?_, rfl⟩
        simpa [s1] using isSemiInvariant_s1 0
      have hg2 : IsLocalizedInvariant (s2 2) (fun _ => 1) g2 :=
        ⟨1, varX 0 * varX 1 * varX 2, by simpa [s0] using isSemiInvariant_s0, rfl⟩
      have hg3 : IsLocalizedInvariant (s2 2) (fun _ => 1) g3 :=
        ⟨0, tPoly, by
          have : (fun _ : Fin 3 => ((0 : ℕ) : ℤ) * 1) = 0 := by funext i; simp
          rw [this]; exact isSemiInvariant_tPoly, algebraMap_eq_mkAway _ _⟩
      exact isLocalizedInvariant_mul
        (isLocalizedInvariant_mul
          (isLocalizedInvariant_mul (isLocalizedInvariant_pow hg0 _)
            (isLocalizedInvariant_pow hg1 _))
          (isLocalizedInvariant_pow hg2 _))
        (isLocalizedInvariant_pow hg3 _)
    · rintro ⟨k, f, hf, rfl⟩
      rw [isSemiInvariant_iff] at hf
      rw [show Localization.mk (S := Submonoid.powers (s2 2)) f ⟨(s2 2) ^ k, ⟨k, rfl⟩⟩ =
        mkAway (s2 2) f k from rfl, mkAway_as_sum]
      have hterm : ∀ m ∈ f.support, ∃ P : MvPolynomial (Fin 4) ℂ,
          ψ P = mkAway (s2 2) (MvPolynomial.monomial m 1) k := by
        intro m hm
        have hw0 := congr_fun (hf m hm) 0
        have hw1 := congr_fun (hf m hm) 1
        have hw2 := congr_fun (hf m hm) 2
        rw [monWeight_0] at hw0; rw [monWeight_1] at hw1; rw [monWeight_2] at hw2
        simp only [mul_one] at hw0 hw1 hw2
        by_cases hle : m 1 ≤ m 0
        · let p := (m 0 - m 1) / 3
          let r := m 1
          let s := m 5
          refine ⟨MvPolynomial.X 0 ^ p * MvPolynomial.X 2 ^ r * MvPolynomial.X 3 ^ s, ?_⟩
          simp only [ψ, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val, g0, g2, g3, algebraMap_eq_mkAway,
            mkAway_pow, mkAway_mul, one_mul, zero_mul, add_zero]
          apply mkAway_eq_of_mul
          rw [monomial_eq_vars]
          simp only [s2, tPoly, mul_pow, ← pow_mul]
          have e0 : 3 * p + r = m 0 := by omega
          have e2 : 3 * p + r + 3 * k = m 2 + 3 * (2 * p + r) := by omega
          have eb0 : s + k = m 3 + (2 * p + r) := by omega
          have eb1 : p + s + k = m 4 + (2 * p + r) := by omega
          change (varX 0 ^ (3 * p) * varX 2 ^ (3 * p) * varY 1 ^ p) *
              (varX 0 ^ r * varX 1 ^ r * varX 2 ^ r) *
              (varY 0 ^ s * varY 1 ^ s * varY 2 ^ s) *
              (varX 2 ^ (3 * k) * varY 0 ^ k * varY 1 ^ k) =
            varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
              varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
              (varX 2 ^ (3 * (2 * p + r)) * varY 0 ^ (2 * p + r) * varY 1 ^ (2 * p + r))
          have hL : (varX 0 ^ (3 * p) * varX 2 ^ (3 * p) * varY 1 ^ p) *
              (varX 0 ^ r * varX 1 ^ r * varX 2 ^ r) *
              (varY 0 ^ s * varY 1 ^ s * varY 2 ^ s) *
              (varX 2 ^ (3 * k) * varY 0 ^ k * varY 1 ^ k) =
              varX 0 ^ (3 * p + r) * varX 1 ^ r * varX 2 ^ (3 * p + r + 3 * k) *
              varY 0 ^ (s + k) * varY 1 ^ (p + s + k) * varY 2 ^ s := by
            simp only [pow_add]; ring
          have hR : varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
              varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
              (varX 2 ^ (3 * (2 * p + r)) * varY 0 ^ (2 * p + r) * varY 1 ^ (2 * p + r)) =
              varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ (m 2 + 3 * (2 * p + r)) *
              varY 0 ^ (m 3 + (2 * p + r)) * varY 1 ^ (m 4 + (2 * p + r)) * varY 2 ^ m 5 := by
            simp only [pow_add]; ring
          rw [hL, hR, e2, e0, eb0, eb1]
        · let q := (m 1 - m 0) / 3
          let r := m 0
          let s := m 5
          refine ⟨MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r * MvPolynomial.X 3 ^ s, ?_⟩
          simp only [ψ, map_mul, map_pow, MvPolynomial.aeval_X,
            Matrix.cons_val_one, Matrix.cons_val, g1, g2, g3, algebraMap_eq_mkAway,
            mkAway_pow, mkAway_mul, one_mul, zero_mul, add_zero]
          apply mkAway_eq_of_mul
          rw [monomial_eq_vars]
          simp only [s2, tPoly, mul_pow, ← pow_mul]
          have e1 : 3 * q + r = m 1 := by omega
          have e2 : 3 * q + r + 3 * k = m 2 + 3 * (2 * q + r) := by omega
          have eb0 : q + s + k = m 3 + (2 * q + r) := by omega
          have eb1 : s + k = m 4 + (2 * q + r) := by omega
          change (varX 1 ^ (3 * q) * varX 2 ^ (3 * q) * varY 0 ^ q) *
              (varX 0 ^ r * varX 1 ^ r * varX 2 ^ r) *
              (varY 0 ^ s * varY 1 ^ s * varY 2 ^ s) *
              (varX 2 ^ (3 * k) * varY 0 ^ k * varY 1 ^ k) =
            varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
              varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
              (varX 2 ^ (3 * (2 * q + r)) * varY 0 ^ (2 * q + r) * varY 1 ^ (2 * q + r))
          have hL : (varX 1 ^ (3 * q) * varX 2 ^ (3 * q) * varY 0 ^ q) *
              (varX 0 ^ r * varX 1 ^ r * varX 2 ^ r) *
              (varY 0 ^ s * varY 1 ^ s * varY 2 ^ s) *
              (varX 2 ^ (3 * k) * varY 0 ^ k * varY 1 ^ k) =
              varX 0 ^ r * varX 1 ^ (3 * q + r) * varX 2 ^ (3 * q + r + 3 * k) *
              varY 0 ^ (q + s + k) * varY 1 ^ (s + k) * varY 2 ^ s := by
            simp only [pow_add]; ring
          have hR : varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ m 2 *
              varY 0 ^ m 3 * varY 1 ^ m 4 * varY 2 ^ m 5 *
              (varX 2 ^ (3 * (2 * q + r)) * varY 0 ^ (2 * q + r) * varY 1 ^ (2 * q + r)) =
              varX 0 ^ m 0 * varX 1 ^ m 1 * varX 2 ^ (m 2 + 3 * (2 * q + r)) *
              varY 0 ^ (m 3 + (2 * q + r)) * varY 1 ^ (m 4 + (2 * q + r)) * varY 2 ^ m 5 := by
            simp only [pow_add]; ring
          rw [hL, hR, e2, e1, eb0, eb1]
      choose P_of hP_of using hterm
      refine ⟨Ideal.Quotient.mk I_A2 (∑ m ∈ f.support.attach,
        MvPolynomial.C (MvPolynomial.coeff m.1 f) * P_of m.1 m.2), ?_⟩
      change ψ _ = _
      rw [map_sum, ← Finset.sum_attach f.support]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, MvPolynomial.aeval_C, hP_of m.1 m.2]
  · change ψ (MvPolynomial.X 3) = _
    simp [ψ, g3]

lemma chart_U2 (i : Fin 3) :
    ∃ φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 i),
      Function.Injective φ ∧
      Set.range φ = {a | IsLocalizedInvariant (s2 i) (fun _ => 1) a} ∧
      φ (Ideal.Quotient.mk _ (MvPolynomial.X 3)) =
        algebraMap R6 (Localization.Away (s2 i)) tPoly := by
  have step : ∀ j : Fin 3,
      (∃ φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 j),
        Function.Injective φ ∧
        Set.range φ = {a | IsLocalizedInvariant (s2 j) (fun _ => 1) a} ∧
        φ (Ideal.Quotient.mk _ (MvPolynomial.X 3)) =
          algebraMap R6 (Localization.Away (s2 j)) tPoly) →
      (∃ φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 (j + 1)),
        Function.Injective φ ∧
        Set.range φ = {a | IsLocalizedInvariant (s2 (j + 1)) (fun _ => 1) a} ∧
        φ (Ideal.Quotient.mk _ (MvPolynomial.X 3)) =
          algebraMap R6 (Localization.Away (s2 (j + 1))) tPoly) := by
    rintro j ⟨φ, hinj, hrange, ht⟩
    rw [← cycAlg_s2 j]
    refine ⟨(cycLoc (s2 j)).toAlgHom.comp φ, (cycLoc (s2 j)).injective.comp hinj, ?_, ?_⟩
    · ext a
      simp only [Set.mem_range, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Set.mem_ofPred_eq]
      rw [cycLoc_isLocalizedInvariant]
      have hmem_iff := Set.ext_iff.mp hrange ((cycLoc (s2 j)).symm a)
      simp only [Set.mem_range, Set.mem_ofPred_eq] at hmem_iff
      rw [← hmem_iff]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, ((cycLoc (s2 j)).symm_apply_apply _).symm⟩
      · rintro ⟨x, hx⟩; exact ⟨x, by rw [hx, (cycLoc (s2 j)).apply_symm_apply]⟩
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ht, cycLoc_algebraMap, cycAlg_tPoly]
  fin_cases i
  · exact step 2 chart_U2_two
  · exact step 0 (step 2 chart_U2_two)
  · exact chart_U2_two

/-! ### Section 6: Part (5) — Exact simplicial toric fan `Σ` in `ℤ^3` -/

lemma part5_dets :
    |(coneMat 0).det| = 1 ∧
    (∀ k ∈ ({1, 2, 3} : Finset (Fin 7)), |(coneMat k).det| = 2) ∧
    (∀ k ∈ ({4, 5, 6} : Finset (Fin 7)), |(coneMat k).det| = 3) := by
  decide

private def sepVecLt : Fin 7 → Fin 7 → (Fin 3 → ℤ)
  | ⟨0, _⟩, ⟨1, _⟩ => ![1, 0, 0]
  | ⟨0, _⟩, ⟨2, _⟩ => ![0, 1, 0]
  | ⟨0, _⟩, ⟨3, _⟩ => ![0, 0, 1]
  | ⟨0, _⟩, ⟨4, _⟩ => ![1, 1, 0]
  | ⟨0, _⟩, ⟨5, _⟩ => ![1, 0, 1]
  | ⟨0, _⟩, ⟨6, _⟩ => ![0, 1, 1]
  | ⟨1, _⟩, ⟨2, _⟩ => ![-1, 1, 0]
  | ⟨1, _⟩, ⟨3, _⟩ => ![-1, 0, 1]
  | ⟨1, _⟩, ⟨4, _⟩ => ![1, 2, 0]
  | ⟨1, _⟩, ⟨5, _⟩ => ![1, 0, 2]
  | ⟨1, _⟩, ⟨6, _⟩ => ![-2, 1, 1]
  | ⟨2, _⟩, ⟨3, _⟩ => ![0, -1, 1]
  | ⟨2, _⟩, ⟨4, _⟩ => ![2, 1, 0]
  | ⟨2, _⟩, ⟨5, _⟩ => ![1, -2, 1]
  | ⟨2, _⟩, ⟨6, _⟩ => ![0, 1, 2]
  | ⟨3, _⟩, ⟨4, _⟩ => ![1, 1, -2]
  | ⟨3, _⟩, ⟨5, _⟩ => ![2, 0, 1]
  | ⟨3, _⟩, ⟨6, _⟩ => ![0, 2, 1]
  | ⟨4, _⟩, ⟨5, _⟩ => ![0, -1, 1]
  | ⟨4, _⟩, ⟨6, _⟩ => ![-1, 0, 1]
  | ⟨5, _⟩, ⟨6, _⟩ => ![-1, 1, 0]
  | _, _ => ![0, 0, 0]

private def sepVec (a b : Fin 7) : Fin 3 → ℤ :=
  if a < b then sepVecLt a b else fun i => -sepVecLt b a i

private def dotRay (ℓ : Fin 3 → ℤ) (j : Fin 6) : ℤ :=
  ∑ i : Fin 3, ℓ i * ray j i

private lemma sepVec_valid :
    ∀ a b : Fin 7, a ≠ b →
      (∀ j ∈ maxCones a, 0 ≤ dotRay (sepVec a b) j) ∧
      (∀ j ∈ maxCones b, dotRay (sepVec a b) j ≤ 0) ∧
      (∀ j ∈ maxCones a, dotRay (sepVec a b) j = 0 → j ∈ maxCones b) ∧
      (∀ j ∈ maxCones b, dotRay (sepVec a b) j = 0 → j ∈ maxCones a) := by
  decide

lemma part5_fan_inter (a b : Fin 7) :
    coneHull (maxCones a) ∩ coneHull (maxCones b) = coneHull (maxCones a ∩ maxCones b) := by
  by_cases hab : a = b
  · subst hab; simp
  obtain ⟨hpos, hneg, hzA, _⟩ := sepVec_valid a b hab
  ext v
  constructor
  · rintro ⟨⟨c, hc0, hcout, hvc⟩, ⟨d, hd0, _, hvd⟩⟩
    let ℓ := sepVec a b
    have hdotA : ∑ i : Fin 3, (ℓ i : ℝ) * v i =
        ∑ j ∈ maxCones a, c j * (dotRay ℓ j : ℝ) := by
      simp_rw [hvc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotRay, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdotB : ∑ i : Fin 3, (ℓ i : ℝ) * v i =
        ∑ j ∈ maxCones b, d j * (dotRay ℓ j : ℝ) := by
      simp_rw [hvd, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotRay, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hge : 0 ≤ ∑ j ∈ maxCones a, c j * (dotRay ℓ j : ℝ) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hc0 j hj) (by exact_mod_cast hpos j hj)
    have hle : ∑ j ∈ maxCones b, d j * (dotRay ℓ j : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        mul_nonpos_of_nonneg_of_nonpos (hd0 j hj) (by exact_mod_cast hneg j hj)
    have hsum0 : ∑ j ∈ maxCones a, c j * (dotRay ℓ j : ℝ) = 0 :=
      le_antisymm (by linarith) hge
    have hterm0 : ∀ j ∈ maxCones a, c j * (dotRay ℓ j : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (hc0 j hj) (by exact_mod_cast hpos j hj)).mp hsum0
    have hsupp : ∀ j ∉ maxCones a ∩ maxCones b, c j = 0 := by
      intro j hj
      by_cases hja : j ∈ maxCones a
      · have hjb : j ∉ maxCones b := fun h => hj (Finset.mem_inter.mpr ⟨hja, h⟩)
        have hdotne : dotRay ℓ j ≠ 0 := fun h => hjb (hzA j hja h)
        have hdotneR : (dotRay ℓ j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdotne
        exact (mul_eq_zero.mp (hterm0 j hja)).resolve_right hdotneR
      · exact hcout j hja
    refine ⟨c, fun j hj => hc0 j (Finset.mem_inter.mp hj).1, hsupp, fun i => ?_⟩
    rw [hvc]
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun j _ hj => ?_
    rw [hsupp j hj, zero_mul]
  · rintro ⟨c, hc0, hcout, hvc⟩
    refine ⟨⟨c, fun j hj => ?_, fun j hj => hcout j (fun h => hj (Finset.mem_inter.mp h).1),
        fun i => ?_⟩,
      ⟨c, fun j hj => ?_, fun j hj => hcout j (fun h => hj (Finset.mem_inter.mp h).2),
        fun i => ?_⟩⟩
    · by_cases h : j ∈ maxCones a ∩ maxCones b
      · exact hc0 j h
      · rw [hcout j h]
    · rw [hvc]
      refine Finset.sum_subset Finset.inter_subset_left fun j _ hj => ?_
      rw [hcout j hj, zero_mul]
    · by_cases h : j ∈ maxCones a ∩ maxCones b
      · exact hc0 j h
      · rw [hcout j h]
    · rw [hvc]
      refine Finset.sum_subset Finset.inter_subset_right fun j _ hj => ?_
      rw [hcout j hj, zero_mul]

lemma part5_support :
    (⋃ k : Fin 7, coneHull (maxCones k)) = {v : Fin 3 → ℝ | 0 ≤ v 0 + v 1 + v 2} := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, c, hc0, _, hvc⟩
    have hsum : v 0 + v 1 + v 2 =
        ∑ j ∈ maxCones k, c j * ((ray j 0 : ℝ) + (ray j 1 : ℝ) + (ray j 2 : ℝ)) := by
      simp only [hvc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    refine Finset.sum_nonneg fun j hj => mul_nonneg (hc0 j hj) ?_
    fin_cases j <;> simp [ray] <;> norm_num
  · intro hS
    by_cases h0 : 0 ≤ v 0
    · by_cases h1 : 0 ≤ v 1
      · by_cases h2 : 0 ≤ v 2
        · refine ⟨0, ![0, 0, 0, v 0, v 1, v 2], ?_, ?_, ?_⟩
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
          · intro i; fin_cases i <;> simp [maxCones, ray]
        · by_cases c0 : 0 ≤ 2 * v 0 + v 2
          · by_cases c1 : 0 ≤ 2 * v 1 + v 2
            · refine ⟨3, ![0, 0, -v 2 / 2, v 0 + v 2 / 2, v 1 + v 2 / 2, 0], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
            · refine ⟨6, ![0, -(v 2 + 2 * v 1) / 3, -(2 * v 2 + v 1) / 3,
                v 0 + v 1 + v 2, 0, 0], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
          · refine ⟨5, ![-(v 2 + 2 * v 0) / 3, 0, -(2 * v 2 + v 0) / 3,
              0, v 0 + v 1 + v 2, 0], ?_, ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
            · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
      · by_cases h2 : 0 ≤ v 2
        · by_cases c0 : 0 ≤ 2 * v 0 + v 1
          · by_cases c2 : 0 ≤ 2 * v 2 + v 1
            · refine ⟨2, ![0, -v 1 / 2, 0, v 0 + v 1 / 2, 0, v 2 + v 1 / 2], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
            · refine ⟨6, ![0, -(2 * v 1 + v 2) / 3, -(v 1 + 2 * v 2) / 3,
                v 0 + v 1 + v 2, 0, 0], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
          · refine ⟨4, ![-(v 1 + 2 * v 0) / 3, -(2 * v 1 + v 0) / 3, 0,
              0, 0, v 0 + v 1 + v 2], ?_, ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
            · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
        · refine ⟨6, ![0, -(2 * v 1 + v 2) / 3, -(v 1 + 2 * v 2) / 3,
            v 0 + v 1 + v 2, 0, 0], ?_, ?_, ?_⟩
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
          · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
    · by_cases h1 : 0 ≤ v 1
      · by_cases h2 : 0 ≤ v 2
        · by_cases c1 : 0 ≤ 2 * v 1 + v 0
          · by_cases c2 : 0 ≤ 2 * v 2 + v 0
            · refine ⟨1, ![-v 0 / 2, 0, 0, 0, v 1 + v 0 / 2, v 2 + v 0 / 2], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
            · refine ⟨5, ![-(2 * v 0 + v 2) / 3, 0, -(v 0 + 2 * v 2) / 3,
                0, v 0 + v 1 + v 2, 0], ?_, ?_, ?_⟩
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
              · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
              · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
          · refine ⟨4, ![-(2 * v 0 + v 1) / 3, -(v 0 + 2 * v 1) / 3, 0,
              0, 0, v 0 + v 1 + v 2], ?_, ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
            · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
            · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
        · refine ⟨5, ![-(2 * v 0 + v 2) / 3, 0, -(v 0 + 2 * v 2) / 3,
            0, v 0 + v 1 + v 2, 0], ?_, ?_, ?_⟩
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
          · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
          · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring
      · refine ⟨4, ![-(2 * v 0 + v 1) / 3, -(v 0 + 2 * v 1) / 3, 0,
          0, 0, v 0 + v 1 + v 2], ?_, ?_, ?_⟩
        · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢ <;> linarith
        · intro j hj; fin_cases j <;> simp [maxCones] at hj ⊢
        · intro i; fin_cases i <;> simp [maxCones, ray] <;> ring

/-! ### Section 7: Part (6) — General fiber `f⁻¹(t) ≅ ℙ^2 / μ_3` -/

lemma part6_fiber (t : ℂ) (ht : t ≠ 0) :
    (∀ p : A6, p ∉ Z → p.2 0 * p.2 1 * p.2 2 = t →
      ∃ x : Fin 3 → ℂ, (∃ i : Fin 3, x i ≠ 0) ∧ SameOrbit p (x, ![1, 1, t])) ∧
    (∀ x x' : Fin 3 → ℂ, (∃ i : Fin 3, x i ≠ 0) → (∃ i : Fin 3, x' i ≠ 0) →
      (SameOrbit (x, ![1, 1, t]) (x', ![1, 1, t]) ↔ P2Mu3Equiv x x')) := by
  constructor
  · intro p hp hprod
    have hy0 : p.2 0 ≠ 0 := by intro h; apply ht; rw [← hprod, h]; ring
    have hy1 : p.2 1 ≠ 0 := by intro h; apply ht; rw [← hprod, h]; ring
    obtain ⟨z, hz⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((p.2 0 ^ 2 * p.2 1)⁻¹ : ℂ) (by norm_num : 0 < 3)
    have hz0 : z ≠ 0 := by
      intro h; rw [h, zero_pow (by norm_num)] at hz
      exact inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hy0) hy1) hz.symm
    let u0 : ℂˣ := Units.mk0 z hz0
    let u1 : ℂˣ := Units.mk0 (p.2 0 * z ^ 2) (mul_ne_zero hy0 (pow_ne_zero 2 hz0))
    let g : G := ![u0, u1, 1]
    have hxne : ∃ i : Fin 3, (torusAct g p).1 i ≠ 0 := by
      have hZ : ∃ i : Fin 3, p.1 i ≠ 0 := by
        by_contra hc; push Not at hc; exact hp (Or.inr hc)
      rcases hZ with ⟨i, hi⟩
      exact ⟨i, mul_ne_zero (Units.ne_zero _) hi⟩
    refine ⟨(torusAct g p).1, hxne, g, ?_⟩
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      · change (u0 : ℂ) ^ 2 / ((u1 : ℂ) * (1 : ℂ)) * p.2 0 = 1
        simp only [u0, u1, Units.val_mk0]; field_simp
      · change (u1 : ℂ) ^ 2 / ((1 : ℂ) * (u0 : ℂ)) * p.2 1 = 1
        simp only [u0, u1, Units.val_mk0, one_mul]
        have h1 : (p.2 0 * z ^ 2) ^ 2 / z * p.2 1 = (p.2 0 ^ 2 * p.2 1) * z ^ 3 := by
          field_simp
        rw [h1, hz, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hy0) hy1)]
      · change (1 : ℂ) ^ 2 / ((u0 : ℂ) * (u1 : ℂ)) * p.2 2 = t
        simp only [u0, u1, Units.val_mk0]
        have h2 : p.2 0 * z ^ 3 = (p.2 0 * p.2 1)⁻¹ := by
          rw [hz]; field_simp
        calc 1 ^ 2 / (z * (p.2 0 * z ^ 2)) * p.2 2
            = p.2 2 / (p.2 0 * z ^ 3) := by field_simp
          _ = p.2 2 / (p.2 0 * p.2 1)⁻¹ := by rw [h2]
          _ = p.2 0 * p.2 1 * p.2 2 := by field_simp
          _ = t := hprod
  · intro x x' _ _
    constructor
    · rintro ⟨g, hg⟩
      have hx0 := congr_fun (congr_arg Prod.fst hg) 0
      have hx1 := congr_fun (congr_arg Prod.fst hg) 1
      have hx2 := congr_fun (congr_arg Prod.fst hg) 2
      have hy0 := congr_fun (congr_arg Prod.snd hg) 0
      have hy1 := congr_fun (congr_arg Prod.snd hg) 1
      simp only [torusAct, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hx0 hx1 hx2 hy0 hy1
      have h0 : (g 0 : ℂ) ≠ 0 := Units.ne_zero _
      have h1 : (g 1 : ℂ) ≠ 0 := Units.ne_zero _
      have h2 : (g 2 : ℂ) ≠ 0 := Units.ne_zero _
      have e0 : (g 0 : ℂ) ^ 2 = (g 1 : ℂ) * (g 2 : ℂ) := by
        have : (g 0 : ℂ) ^ 2 / ((g 1 : ℂ) * (g 2 : ℂ)) = 1 := by simpa using hy0
        exact (div_eq_one_iff_eq (mul_ne_zero h1 h2)).mp this
      have e1 : (g 1 : ℂ) ^ 2 = (g 2 : ℂ) * (g 0 : ℂ) := by
        have : (g 1 : ℂ) ^ 2 / ((g 2 : ℂ) * (g 0 : ℂ)) = 1 := by simpa using hy1
        exact (div_eq_one_iff_eq (mul_ne_zero h2 h0)).mp this
      let om : ℂ := (g 1 : ℂ) / (g 0 : ℂ)
      have hom3 : om ^ 3 = 1 := by
        dsimp only [om]
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 h0)]
        have hmul : (g 1 : ℂ) ^ 3 * (g 2 : ℂ) = (g 0 : ℂ) ^ 3 * (g 2 : ℂ) := by
          calc (g 1 : ℂ) ^ 3 * (g 2 : ℂ)
              = (g 1 : ℂ) ^ 2 * ((g 1 : ℂ) * (g 2 : ℂ)) := by ring
            _ = ((g 2 : ℂ) * (g 0 : ℂ)) * (g 0 : ℂ) ^ 2 := by rw [e1, ← e0]
            _ = (g 0 : ℂ) ^ 3 * (g 2 : ℂ) := by ring
        exact mul_right_cancel₀ h2 hmul
      have hg1 : (g 1 : ℂ) = (g 0 : ℂ) * om := by dsimp [om]; field_simp
      have hg2 : (g 2 : ℂ) = (g 0 : ℂ) * om ^ 2 := by
        have : (g 1 : ℂ) * (g 2 : ℂ) = (g 1 : ℂ) * ((g 0 : ℂ) * om ^ 2) := by
          rw [← e0, hg1]
          calc (g 0 : ℂ) ^ 2 = (g 0 : ℂ) ^ 2 * 1 := (mul_one _).symm
            _ = (g 0 : ℂ) ^ 2 * om ^ 3 := by rw [hom3]
            _ = (g 0 : ℂ) * om * ((g 0 : ℂ) * om ^ 2) := by ring
        exact mul_left_cancel₀ h1 this
      refine ⟨g 0, om, hom3, hx0.symm, ?_, ?_⟩
      · rw [← hx1, hg1]
      · rw [← hx2, hg2]
    · rintro ⟨lam, om, hom3, hx0, hx1, hx2⟩
      have hom0 : om ≠ 0 := by
        intro h; rw [h, zero_pow (by norm_num)] at hom3; exact zero_ne_one hom3
      let uom : ℂˣ := Units.mk0 om hom0
      let g : G := ![lam, lam * uom, lam * uom ^ 2]
      refine ⟨g, ?_⟩
      apply Prod.ext
      · funext i
        fin_cases i
        · simp [torusAct, g, hx0]
        · simp [torusAct, g, uom, hx1]
        · simp [torusAct, g, uom, hx2]
      · funext i
        have hlam : (lam : ℂ) ≠ 0 := Units.ne_zero lam
        fin_cases i
        · change (lam : ℂ) ^ 2 / (((lam : ℂ) * om) * ((lam : ℂ) * om ^ 2)) * 1 = 1
          field_simp; linear_combination -hom3
        · change ((lam : ℂ) * om) ^ 2 / (((lam : ℂ) * om ^ 2) * (lam : ℂ)) * 1 = 1
          field_simp
        · change ((lam : ℂ) * om ^ 2) ^ 2 / ((lam : ℂ) * ((lam : ℂ) * om)) * t = t
          field_simp; linear_combination hom3

end OMA.P_mo_370959

theorem OMA.solution : type_of% @OMA.S_mo_370959.main :=
  ⟨⟨OMA.P_mo_370959.torusAct_one, OMA.P_mo_370959.torusAct_mul,
    OMA.P_mo_370959.part1_affine_quotient⟩,
   ⟨OMA.P_mo_370959.part2_semistable, OMA.P_mo_370959.not_mem_Z_iff_seven⟩,
   OMA.P_mo_370959.part3_stabilizers,
   ⟨OMA.P_mo_370959.chart_U0, OMA.P_mo_370959.chart_U1, OMA.P_mo_370959.chart_U2⟩,
   ⟨OMA.P_mo_370959.part5_dets, OMA.P_mo_370959.part5_fan_inter, OMA.P_mo_370959.part5_support⟩,
   ⟨OMA.P_mo_370959.torusAct_prod_y, OMA.P_mo_370959.part6_fiber⟩⟩
