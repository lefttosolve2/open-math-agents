import OMAStatements.S_mo_264738

/-!
# Disproof of MO 264738 via an explicit `4 × 4` Abel–Ruffini system

We construct an explicit `4 × 4` rational system `A x + b + diag(c) x^{∘ -1} = 0` with
non-negative invertible `A` (`A * A0Inv = 1`, entries in `{0, 1}`) and positive diagonal
`C = diag(6, 1, 1, 1)` which admits real solutions in `(ℝ \ {0})^4`, yet every real solution
forces `x 0` to be a root of the Eisenstein quintic `P(X) = X^5 - 27 X + 6`. We prove `P` is
irreducible over `ℚ` (Eisenstein at `p = 3`) and has exactly 3 real roots (by IVT and Rolle's
theorem on `P'(x) = 5 x^4 - 27`), hence full Galois group `S_5` and no root in
`solvableByRad ℚ ℝ`.
-/

namespace MO264738Proof

open Polynomial OMA.S_mo_264738

/-! ### Part 1: The Eisenstein quintic `P(X) = X^5 - 27 X + 6` -/

private noncomputable def pInt : ℤ[X] :=
  X ^ 5 - C 27 * X + C 6

private noncomputable def pRat : ℚ[X] :=
  X ^ 5 - C 27 * X + C 6

private def fReal (x : ℝ) : ℝ :=
  x ^ 5 - 27 * x + 6

private lemma pRat_eq_map : pRat = pInt.map (Int.castRingHom ℚ) := by
  simp only [pRat, pInt, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  norm_num

private lemma aeval_pRat (x : ℝ) : aeval x pRat = fReal x := by
  simp [pRat, fReal]

private lemma pInt_coeff_five : pInt.coeff 5 = 1 := by
  simp [pInt, coeff_X_pow, coeff_X]

private lemma pInt_natDegree : pInt.natDegree = 5 := by
  unfold pInt
  compute_degree!

private lemma pRat_natDegree : pRat.natDegree = 5 := by
  unfold pRat
  compute_degree!

private lemma pInt_monic : pInt.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, pInt_natDegree, pInt_coeff_five]

private lemma pRat_ne_zero : pRat ≠ 0 := by
  intro h
  have := pRat_natDegree
  rw [h, natDegree_zero] at this
  omega

private lemma pInt_irreducible : Irreducible pInt := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.2 (by decide)
  have hP_ne_top : P ≠ ⊤ := hP_prime.ne_top
  have hEis : pInt.IsEisensteinAt P := by
    refine pInt_monic.isEisensteinAt_of_mem_of_notMem hP_ne_top ?_ ?_
    · intro n hn
      rw [pInt_natDegree] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [pInt, coeff_X_pow, coeff_X]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have h0 : pInt.coeff 0 = 6 := by simp [pInt, coeff_X_pow, coeff_X]
      rw [h0]
      norm_num
  exact hEis.irreducible hP_prime pInt_monic.isPrimitive (by rw [pInt_natDegree]; omega)

private lemma pRat_irreducible : Irreducible pRat := by
  rw [pRat_eq_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    pInt_monic.isPrimitive).1 pInt_irreducible

private lemma aeval_ne_zero_of_natDegree_lt {r : ℝ} (hr : fReal r = 0)
    {q : ℚ[X]} (hq0 : q ≠ 0) (hqdeg : q.natDegree < 5) : aeval r q ≠ 0 := by
  intro hqr
  have hp_root : aeval r pRat = 0 := by rwa [aeval_pRat]
  have hmon : pRat.Monic := by
    rw [pRat_eq_map]
    exact pInt_monic.map (Int.castRingHom ℚ)
  have hmin : minpoly ℚ r = pRat :=
    (minpoly.eq_of_irreducible_of_monic pRat_irreducible hp_root hmon).symm
  have hdvd : pRat ∣ q := hmin ▸ minpoly.dvd ℚ r hqr
  have hle : pRat.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq0
  rw [pRat_natDegree] at hle
  omega

/-! ### Part 2: Exact real root count and unsolvable Galois group -/

private lemma hasDerivAt_fReal (x : ℝ) : HasDerivAt fReal (5 * x ^ 4 - 27) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  have h2 : HasDerivAt (fun t : ℝ => (27 : ℝ) * t) 27 x := by
    simpa using (hasDerivAt_id x).const_mul (27 : ℝ)
  exact (h1.sub h2).add_const (6 : ℝ)

private lemma exists_root_Ioo {a b : ℝ} (hab : a < b)
    (hsign : (fReal a < 0 ∧ 0 < fReal b) ∨ (0 < fReal a ∧ fReal b < 0)) :
    ∃ r : ℝ, r ∈ Set.Ioo a b ∧ fReal r = 0 := by
  have hcont : ContinuousOn fReal (Set.Icc a b) := by
    unfold fReal
    fun_prop
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (fReal a) (fReal b) := ⟨le_of_lt ha, le_of_lt hb⟩
    rcases intermediate_value_Icc (le_of_lt hab) hcont hmem with ⟨r, ⟨hra, hrb⟩, hr⟩
    refine ⟨r, ⟨lt_of_le_of_ne hra ?_, lt_of_le_of_ne hrb ?_⟩, hr⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (fReal b) (fReal a) := ⟨le_of_lt hb, le_of_lt ha⟩
    rcases intermediate_value_Icc' (le_of_lt hab) hcont hmem with ⟨r, ⟨hra, hrb⟩, hr⟩
    refine ⟨r, ⟨lt_of_le_of_ne hra ?_, lt_of_le_of_ne hrb ?_⟩, hr⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

private lemma exists_real_root : ∃ r : ℝ, fReal r = 0 := by
  have h1 : fReal (-3) = -156 := by norm_num [fReal]
  have h2 : fReal (-1) = 32 := by norm_num [fReal]
  rcases exists_root_Ioo (a := -3) (b := -1) (by norm_num) (Or.inl ⟨by linarith, by linarith⟩)
    with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

private lemma card_real_roots_ge_three : 3 ≤ Fintype.card (pRat.rootSet ℝ) := by
  have h1 : fReal (-3) = -156 := by norm_num [fReal]
  have h2 : fReal (-1) = 32 := by norm_num [fReal]
  have h3 : fReal 1 = -20 := by norm_num [fReal]
  have h4 : fReal 3 = 168 := by norm_num [fReal]
  rcases exists_root_Ioo (a := -3) (b := -1) (by norm_num) (Or.inl ⟨by linarith, by linarith⟩)
    with ⟨r₁, ⟨_, hr₁_hi⟩, hfr₁⟩
  rcases exists_root_Ioo (a := -1) (b := 1) (by norm_num) (Or.inr ⟨by linarith, by linarith⟩)
    with ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hfr₂⟩
  rcases exists_root_Ioo (a := 1) (b := 3) (by norm_num) (Or.inl ⟨by linarith, by linarith⟩)
    with ⟨r₃, ⟨hr₃_lo, _⟩, hfr₃⟩
  have hmem : ∀ r : ℝ, fReal r = 0 → r ∈ pRat.rootSet ℝ := by
    intro r hr
    rw [Polynomial.mem_rootSet_of_ne pRat_ne_zero, aeval_pRat]
    exact hr
  let g : Fin 3 → pRat.rootSet ℝ := ![⟨r₁, hmem r₁ hfr₁⟩, ⟨r₂, hmem r₂ hfr₂⟩, ⟨r₃, hmem r₃ hfr₃⟩]
  have hginj : Function.Injective g := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [g] at hval ⊢ <;> linarith
  simpa using Fintype.card_le_of_injective g hginj

private lemma card_real_roots_le_three : Fintype.card (pRat.rootSet ℝ) ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let S : Finset ℝ := (pRat.rootSet ℝ).toFinset
  have hScard : S.card = Fintype.card (pRat.rootSet ℝ) := Set.toFinset_card _
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have h01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
    e.strictMono (show (⟨0, by omega⟩ : Fin S.card) < ⟨1, by omega⟩ by simp)
  have h12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ :=
    e.strictMono (show (⟨1, by omega⟩ : Fin S.card) < ⟨2, by omega⟩ by simp)
  have h23 : e ⟨2, by omega⟩ < e ⟨3, by omega⟩ :=
    e.strictMono (show (⟨2, by omega⟩ : Fin S.card) < ⟨3, by omega⟩ by simp)
  have hroot : ∀ i : Fin S.card, fReal (e i) = 0 := by
    intro i
    have hmem : e i ∈ S := S.orderEmbOfFin_mem rfl i
    rw [Set.mem_toFinset, Polynomial.mem_rootSet_of_ne pRat_ne_zero, aeval_pRat] at hmem
    exact hmem
  have hrolle : ∀ {a b : ℝ}, a < b → fReal a = 0 → fReal b = 0 →
      ∃ s ∈ Set.Ioo a b, 5 * s ^ 4 - 27 = 0 := by
    intro a b hab ha hb
    have hcont : ContinuousOn fReal (Set.Icc a b) := by unfold fReal; fun_prop
    rcases exists_hasDerivAt_eq_zero hab hcont (ha.trans hb.symm)
      (fun x _ => hasDerivAt_fReal x) with ⟨s, hs, hds⟩
    exact ⟨s, hs, hds⟩
  rcases hrolle h01 (hroot ⟨0, by omega⟩) (hroot ⟨1, by omega⟩) with ⟨s₁, ⟨_, hs₁_hi⟩, hds₁⟩
  rcases hrolle h12 (hroot ⟨1, by omega⟩) (hroot ⟨2, by omega⟩) with ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hds₂⟩
  rcases hrolle h23 (hroot ⟨2, by omega⟩) (hroot ⟨3, by omega⟩) with ⟨s₃, ⟨hs₃_lo, _⟩, hds₃⟩
  have hs12 : s₁ < s₂ := lt_trans hs₁_hi hs₂_lo
  have hs23 : s₂ < s₃ := lt_trans hs₂_hi hs₃_lo
  have hsq12 : s₁ ^ 2 = s₂ ^ 2 := by
    have h4 : s₁ ^ 4 = s₂ ^ 4 := by linarith
    have hfac : (s₁ ^ 2 - s₂ ^ 2) * (s₁ ^ 2 + s₂ ^ 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · exfalso; nlinarith [sq_nonneg s₁, sq_nonneg s₂]
  have hsq23 : s₂ ^ 2 = s₃ ^ 2 := by
    have h4 : s₂ ^ 4 = s₃ ^ 4 := by linarith
    have hfac : (s₂ ^ 2 - s₃ ^ 2) * (s₂ ^ 2 + s₃ ^ 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · exfalso; nlinarith [sq_nonneg s₂, sq_nonneg s₃]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq12 with h | h
  · linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq23 with h' | h'
    · linarith
    · linarith

private lemma card_complex_roots : Fintype.card (pRat.rootSet ℂ) = 5 := by
  have h1 : Fintype.card (pRat.rootSet ℂ) = pRat.natDegree := by
    simp_rw [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup, ← Polynomial.Splits.natDegree_eq_card_roots,
      Polynomial.natDegree_map]
    · exact IsAlgClosed.splits _
    · exact Polynomial.nodup_roots
        ((Polynomial.separable_map (algebraMap ℚ ℂ)).2 pRat_irreducible.separable)
  rw [h1, pRat_natDegree]

private lemma not_isSolvable_gal_pRat : ¬ Group.IsSolvable pRat.Gal := by
  have : Fact (Polynomial.map (algebraMap ℚ ℂ) pRat).Splits := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom pRat ℂ) := by
    refine Polynomial.Gal.galActionHom_bijective_of_prime_degree' pRat_irreducible ?_ ?_ ?_
    · rw [pRat_natDegree]; decide
    · rw [card_complex_roots]; linarith [card_real_roots_le_three]
    · rw [card_complex_roots]; linarith [card_real_roots_ge_three]
  intro hsolv
  have hperm_solv : Group.IsSolvable (Equiv.Perm (pRat.rootSet ℂ)) :=
    Group.isSolvable_of_surjective hbij.2
  exact Equiv.Perm.not_isSolvable (pRat.rootSet ℂ)
    (by rw [Cardinal.mk_fintype, card_complex_roots]; norm_num) hperm_solv

private lemma root_not_solvableByRad {r : ℝ} (hr : fReal r = 0) :
    r ∉ solvableByRad ℚ ℝ := by
  intro hmem
  have hsolv : Group.IsSolvable pRat.Gal :=
    isSolvable_gal_of_irreducible hmem pRat_irreducible (by rwa [aeval_pRat])
  exact not_isSolvable_gal_pRat hsolv

/-! ### Part 3: The `4 × 4` non-negative invertible system -/

private def A0 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 1;
     1, 0, 0, 0;
     1, 1, 0, 0;
     1, 0, 1, 0]

private def b0 : Fin 4 → ℚ := ![0, 2, -1, -1]
private def c0 : Fin 4 → ℚ := ![6, 1, 1, 1]

private lemma A0_nonneg : ∀ i j : Fin 4, 0 ≤ A0 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A0]

private def A0Inv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0;
     0, -1, 1, 0;
     0, -1, 0, 1;
     1, -1, 0, 0]

private lemma A0_det_ne_zero : A0.det ≠ 0 := by
  have hmul : A0 * A0Inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [A0, A0Inv]
  intro h0
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  norm_num at hdet

private lemma c0_pos : ∀ i : Fin 4, 0 < c0 i := by
  intro i
  fin_cases i <;> norm_num [c0]

private lemma isSolution_iff (x : Fin 4 → ℝ) :
    IsSolution A0 b0 c0 x ↔
      (x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧
      (x 0 + x 3 + 6 * (x 0)⁻¹ = 0) ∧
      (x 0 + 2 + (x 1)⁻¹ = 0) ∧
      (x 0 + x 1 - 1 + (x 2)⁻¹ = 0) ∧
      (x 0 + x 2 - 1 + (x 3)⁻¹ = 0) := by
  constructor
  · rintro ⟨hnz, heq⟩
    refine ⟨⟨hnz 0, hnz 1, hnz 2, hnz 3⟩, ?_, ?_, ?_, ?_⟩
    · have h0 := congrFun heq 0
      simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
    · have h1 := congrFun heq 1
      simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1
    · have h2 := congrFun heq 2
      have h2' : x 0 + x 1 + -1 + (x 2)⁻¹ = 0 := by
        simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h2
      linarith
    · have h3 := congrFun heq 3
      have h3' : x 0 + x 2 + -1 + (x 3)⁻¹ = 0 := by
        simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3
      linarith
  · rintro ⟨⟨h0, h1, h2, h3⟩, e0, e1, e2, e3⟩
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · funext i
      fin_cases i
      · simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e0
      · simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e1
      · have h2' : x 0 + x 1 + -1 + (x 2)⁻¹ = 0 := by linarith
        simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h2'
      · have h3' : x 0 + x 2 + -1 + (x 3)⁻¹ = 0 := by linarith
        simpa [A0, b0, c0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3'

private lemma exists_real_solution : ∃ x : Fin 4 → ℝ, IsSolution A0 b0 c0 x := by
  rcases exists_real_root with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    have hq : (X : ℚ[X]) ≠ 0 := X_ne_zero
    have hd : (X : ℚ[X]).natDegree < 5 := by simp
    simpa using aeval_ne_zero_of_natDegree_lt hr hq hd
  have hd1 : r + 2 ≠ 0 := by
    let q : ℚ[X] := X + C 2
    have hq : q ≠ 0 := by
      intro h; have := congrArg (fun p => p.coeff 1) h; simp [q, coeff_X] at this
    have hd : q.natDegree < 5 := by unfold q; compute_degree!
    simpa [q] using aeval_ne_zero_of_natDegree_lt hr hq hd
  have hd2 : r ^ 2 + r - 3 ≠ 0 := by
    let q : ℚ[X] := X ^ 2 + X - C 3
    have hq : q ≠ 0 := by
      intro h; have := congrArg (fun p => p.coeff 2) h; simp [q, coeff_X_pow, coeff_X] at this
    have hd : q.natDegree < 5 := by unfold q; compute_degree!
    simpa [q] using aeval_ne_zero_of_natDegree_lt hr hq hd
  have hd3 : r ^ 3 - 5 * r + 1 ≠ 0 := by
    let q : ℚ[X] := X ^ 3 - C 5 * X + C 1
    have hq : q ≠ 0 := by
      intro h; have := congrArg (fun p => p.coeff 3) h; simp [q, coeff_X_pow, coeff_one] at this
    have hd : q.natDegree < 5 := by unfold q; compute_degree!
    simpa [q] using aeval_ne_zero_of_natDegree_lt hr hq hd
  let x : Fin 4 → ℝ :=
    ![r, -(r + 2)⁻¹, -(r + 2) / (r ^ 2 + r - 3), -(r ^ 2 + r - 3) / (r ^ 3 - 5 * r + 1)]
  have hx0 : x 0 = r := rfl
  have hx1 : x 1 = -(r + 2)⁻¹ := rfl
  have hx2 : x 2 = -(r + 2) / (r ^ 2 + r - 3) := rfl
  have hx3 : x 3 = -(r ^ 2 + r - 3) / (r ^ 3 - 5 * r + 1) := rfl
  refine ⟨x, (isSolution_iff x).2 ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hx0]; exact hr0
  · rw [hx1]; exact neg_ne_zero.2 (inv_ne_zero hd1)
  · rw [hx2]; exact div_ne_zero (neg_ne_zero.2 hd1) hd2
  · rw [hx3]; exact div_ne_zero (neg_ne_zero.2 hd2) hd3
  · rw [hx0, hx3]
    apply mul_right_cancel₀ (mul_ne_zero hr0 hd3)
    rw [zero_mul]
    have hi0 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
    have hdiv3 : (-(r ^ 2 + r - 3) / (r ^ 3 - 5 * r + 1)) * (r ^ 3 - 5 * r + 1) =
        -(r ^ 2 + r - 3) := div_mul_cancel₀ _ hd3
    unfold fReal at hr
    linear_combination hr + r * hdiv3 + 6 * (r ^ 3 - 5 * r + 1) * hi0
  · rw [hx0, hx1]
    simp [inv_neg, inv_inv]
  · rw [hx0, hx1, hx2]
    rw [inv_div]
    apply mul_right_cancel₀ (mul_ne_zero hd1 (neg_ne_zero.2 hd1))
    rw [zero_mul]
    have hi1 : (r + 2)⁻¹ * (r + 2) = 1 := inv_mul_cancel₀ hd1
    have hdiv1 : ((r ^ 2 + r - 3) / -(r + 2)) * -(r + 2) = r ^ 2 + r - 3 :=
      div_mul_cancel₀ _ (neg_ne_zero.2 hd1)
    linear_combination (r + 2) * hdiv1 - -(r + 2) * hi1
  · rw [hx0, hx2, hx3]
    rw [inv_div]
    apply mul_right_cancel₀ (mul_ne_zero hd2 (neg_ne_zero.2 hd2))
    rw [zero_mul]
    have hdiv2 : (-(r + 2) / (r ^ 2 + r - 3)) * (r ^ 2 + r - 3) = -(r + 2) :=
      div_mul_cancel₀ _ hd2
    have hdiv2' : ((r ^ 3 - 5 * r + 1) / -(r ^ 2 + r - 3)) * -(r ^ 2 + r - 3) =
        r ^ 3 - 5 * r + 1 := div_mul_cancel₀ _ (neg_ne_zero.2 hd2)
    linear_combination -(r ^ 2 + r - 3) * hdiv2 + (r ^ 2 + r - 3) * hdiv2'

private lemma fReal_eq_zero_of_isSolution {x : Fin 4 → ℝ} (hx : IsSolution A0 b0 c0 x) :
    fReal (x 0) = 0 := by
  rcases (isSolution_iff x).1 hx with ⟨⟨h0, h1, h2, h3⟩, e0, e1, e2, e3⟩
  have eq1 : (x 0 + 2) * x 1 + 1 = 0 := by
    have hmul := congrArg (· * x 1) e1
    have hsimp : (x 0 + 2 + (x 1)⁻¹) * x 1 = (x 0 + 2) * x 1 + 1 := by
      rw [add_mul, inv_mul_cancel₀ h1]
    rw [hsimp, zero_mul] at hmul
    exact hmul
  have hd1 : x 0 + 2 ≠ 0 := by
    intro h; rw [h, zero_mul, zero_add] at eq1; norm_num at eq1
  have hx1 : x 1 = -(x 0 + 2)⁻¹ := by
    rw [← one_div, ← neg_div, eq_div_iff hd1]
    linarith
  rw [hx1] at e2
  have eq2 : (x 0 ^ 2 + x 0 - 3) * x 2 + (x 0 + 2) = 0 := by
    have hmul := congrArg (· * ((x 0 + 2) * x 2)) e2
    have hi1 : (x 0 + 2)⁻¹ * (x 0 + 2) = 1 := inv_mul_cancel₀ hd1
    have hi2 : (x 2)⁻¹ * x 2 = 1 := inv_mul_cancel₀ h2
    have hsimp : (x 0 + -(x 0 + 2)⁻¹ - 1 + (x 2)⁻¹) * ((x 0 + 2) * x 2) =
        (x 0 ^ 2 + x 0 - 3) * x 2 + (x 0 + 2) := by
      linear_combination -x 2 * hi1 + (x 0 + 2) * hi2
    rw [hsimp, zero_mul] at hmul
    exact hmul
  have hd2 : x 0 ^ 2 + x 0 - 3 ≠ 0 := by
    intro h; rw [h, zero_mul, zero_add] at eq2; exact hd1 eq2
  have hx2 : x 2 = -(x 0 + 2) / (x 0 ^ 2 + x 0 - 3) := by
    rw [eq_div_iff hd2]
    linear_combination eq2
  rw [hx2] at e3
  have eq3 : (x 0 ^ 3 - 5 * x 0 + 1) * x 3 + (x 0 ^ 2 + x 0 - 3) = 0 := by
    have hmul := congrArg (· * ((x 0 ^ 2 + x 0 - 3) * x 3)) e3
    have hdiv2 : (-(x 0 + 2) / (x 0 ^ 2 + x 0 - 3)) * (x 0 ^ 2 + x 0 - 3) = -(x 0 + 2) :=
      div_mul_cancel₀ _ hd2
    have hi3 : (x 3)⁻¹ * x 3 = 1 := inv_mul_cancel₀ h3
    have hsimp : (x 0 + -(x 0 + 2) / (x 0 ^ 2 + x 0 - 3) - 1 + (x 3)⁻¹) *
        ((x 0 ^ 2 + x 0 - 3) * x 3) =
        (x 0 ^ 3 - 5 * x 0 + 1) * x 3 + (x 0 ^ 2 + x 0 - 3) := by
      linear_combination x 3 * hdiv2 + (x 0 ^ 2 + x 0 - 3) * hi3
    rw [hsimp, zero_mul] at hmul
    exact hmul
  have hd3 : x 0 ^ 3 - 5 * x 0 + 1 ≠ 0 := by
    intro h; rw [h, zero_mul, zero_add] at eq3; exact hd2 eq3
  have hx3 : x 3 = -(x 0 ^ 2 + x 0 - 3) / (x 0 ^ 3 - 5 * x 0 + 1) := by
    rw [eq_div_iff hd3]
    linear_combination eq3
  rw [hx3] at e0
  have eq0 := congrArg (· * (x 0 * (x 0 ^ 3 - 5 * x 0 + 1))) e0
  have hdiv3 : (-(x 0 ^ 2 + x 0 - 3) / (x 0 ^ 3 - 5 * x 0 + 1)) * (x 0 ^ 3 - 5 * x 0 + 1) =
      -(x 0 ^ 2 + x 0 - 3) := div_mul_cancel₀ _ hd3
  have hi0 : (x 0)⁻¹ * x 0 = 1 := inv_mul_cancel₀ h0
  have hsimp : (x 0 + -(x 0 ^ 2 + x 0 - 3) / (x 0 ^ 3 - 5 * x 0 + 1) + 6 * (x 0)⁻¹) *
      (x 0 * (x 0 ^ 3 - 5 * x 0 + 1)) = fReal (x 0) := by
    unfold fReal
    linear_combination x 0 * hdiv3 + 6 * (x 0 ^ 3 - 5 * x 0 + 1) * hi0
  rw [hsimp, zero_mul] at eq0
  exact eq0

end MO264738Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264738.main) := by
  intro hmain
  rcases hmain 4 MO264738Proof.A0 MO264738Proof.b0 MO264738Proof.c0
      MO264738Proof.A0_nonneg MO264738Proof.A0_det_ne_zero MO264738Proof.c0_pos
      MO264738Proof.exists_real_solution with ⟨x, hx_sol, hx_rad⟩
  exact MO264738Proof.root_not_solvableByRad
    (MO264738Proof.fReal_eq_zero_of_isSolution hx_sol) (hx_rad 0)
