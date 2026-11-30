import OMAStatements.S_mo_504430

open Polynomial

namespace MO504430

open scoped Classical

abbrev P2 := Polynomial (Polynomial ℚ)

noncomputable def toPoly2 : MvPolynomial (Fin 2) ℤ →+* P2 :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Polynomial.C.comp (Int.castRingHom ℚ)))
    ![Polynomial.C Polynomial.X, Polynomial.X]

noncomputable def evalX (t : ℝ) : Polynomial ℚ →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℚ ℝ) t

noncomputable def evalY (q : P2) (t : ℝ) : Polynomial ℝ :=
  q.map (evalX t)

noncomputable def eval2R (t y : ℝ) : P2 →+* ℝ :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (evalX t))

lemma eval2R_apply (t y : ℝ) (q : P2) : eval2R t y q = (evalY q t).eval y := rfl

lemma eval2R_C (t y : ℝ) (g : Polynomial ℚ) : eval2R t y (C g) = evalX t g := by
  simp [eval2R]

lemma eval2R_X (t y : ℝ) : eval2R t y X = y := by
  simp [eval2R]

lemma evalX_eq_eval_map (t : ℝ) (g : Polynomial ℚ) :
    evalX t g = (g.map (algebraMap ℚ ℝ)).eval t := by
  simp [evalX, Polynomial.eval_map]

lemma eval2R_toPoly2 (P : MvPolynomial (Fin 2) ℤ) (m z : ℤ) :
    eval2R (m : ℝ) (z : ℝ) (toPoly2 P) = (MvPolynomial.eval ![m, z] P : ℝ) := by
  have h : ((eval2R (m : ℝ) (z : ℝ)).comp toPoly2) =
      (Int.castRingHom ℝ).comp (MvPolynomial.eval ![m, z]) := by
    apply MvPolynomial.ringHom_ext'
    · ext; simp [toPoly2, eval2R, evalX]
    · intro i; fin_cases i <;> simp [toPoly2, eval2R, evalX]
  exact RingHom.congr_fun h P

noncomputable def derivX (q : P2) : P2 :=
  q.sum fun n g => Polynomial.monomial n g.derivative

lemma coeff_derivX (q : P2) (n : ℕ) : (derivX q).coeff n = (q.coeff n).derivative := by
  classical
  simp only [derivX, Polynomial.sum, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, Polynomial.derivative_zero]

lemma derivX_zero : derivX 0 = 0 := by
  ext n; simp [coeff_derivX]

lemma derivX_add (p q : P2) : derivX (p + q) = derivX p + derivX q := by
  ext n; simp [coeff_derivX]

lemma derivX_C_mul_X_pow (g : Polynomial ℚ) (n : ℕ) :
    derivX (C g * X ^ n) = C g.derivative * X ^ n := by
  ext k
  simp [coeff_derivX]
  split_ifs <;> simp

lemma hasDerivAt_evalX (g : Polynomial ℚ) (t : ℝ) :
    HasDerivAt (fun s => evalX s g) (evalX t g.derivative) t := by
  have h1 : (fun s => evalX s g) = fun s => (g.map (algebraMap ℚ ℝ)).eval s := by
    ext s; exact evalX_eq_eval_map s g
  rw [h1, evalX_eq_eval_map, ← Polynomial.derivative_map]
  exact (g.map (algebraMap ℚ ℝ)).hasDerivAt t

lemma hasDerivAt_eval2R (h : P2) {y : ℝ → ℝ} {t y' : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => eval2R s (y s) h)
      (eval2R t (y t) (derivX h) + eval2R t (y t) h.derivative * y') t := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun s => eval2R s (y s) (p + q)) =
        (fun s => eval2R s (y s) p) + (fun s => eval2R s (y s) q) := by
      ext s; simp
    rw [hfun]
    refine (hp.add hq).congr_deriv ?_
    rw [derivX_add, Polynomial.derivative_add]; simp; ring
  | monomial n g =>
    have hmon : Polynomial.monomial n g = C g * X ^ n := by rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, derivX_C_mul_X_pow]
    have h1 : HasDerivAt (fun s => evalX s g) (evalX t g.derivative) t := hasDerivAt_evalX g t
    have h2 : HasDerivAt (fun s => (y s) ^ n) (↑n * (y t) ^ (n - 1) * y') t := hy.pow n
    have hfun : (fun s => eval2R s (y s) (C g * X ^ n)) =
        (fun s => evalX s g) * (fun s => (y s) ^ n) := by
      ext s; simp [eval2R_C, eval2R_X]
    rw [hfun]
    refine (h1.mul h2).congr_deriv ?_
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, map_mul, map_pow, map_natCast, eval2R_C, eval2R_X]
    ring

lemma exists_nonzero_gt (g : Polynomial ℚ) (hg : g ≠ 0) :
    ∃ T : ℝ, ∀ t > T, evalX t g ≠ 0 := by
  let gR : Polynomial ℝ := g.map (algebraMap ℚ ℝ)
  have hgR : gR ≠ 0 := by
    intro h0
    exact hg (Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa [gR] using h0))
  let S : Finset ℝ := insert 0 gR.roots.toFinset
  refine ⟨S.max' (Finset.insert_nonempty _ _), fun t ht h0 => ?_⟩
  rw [evalX_eq_eval_map] at h0
  have hmem : t ∈ gR.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hgR]
    exact h0
  have hle : t ≤ S.max' (Finset.insert_nonempty _ _) :=
    Finset.le_max' S t (Finset.mem_insert_of_mem hmem)
  linarith

lemma exists_upper_bound_ge (g : Polynomial ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ (1 : ℝ), |evalX t g| ≤ C * t ^ g.natDegree := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (g.natDegree + 1), |(g.coeff i : ℝ)|
  refine ⟨C, by positivity, fun t ht => ?_⟩
  rw [evalX_eq_eval_map, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  calc |∑ i ∈ Finset.range (g.natDegree + 1), (g.map (algebraMap ℚ ℝ)).coeff i * t ^ i|
      ≤ ∑ i ∈ Finset.range (g.natDegree + 1), |(g.map (algebraMap ℚ ℝ)).coeff i * t ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), |(g.coeff i : ℝ)| * t ^ g.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Polynomial.coeff_map, abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (g.natDegree + 1), |(g.coeff i : ℝ)|) * t ^ g.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ C * t ^ g.natDegree := by
        have ht0 : 0 ≤ t ^ g.natDegree := pow_nonneg (by linarith) _
        have hC : ∑ i ∈ Finset.range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ C := by
          dsimp [C]; linarith
        exact mul_le_mul_of_nonneg_right hC ht0

lemma exists_lower_bound_gt (g : Polynomial ℚ) (hg : g ≠ 0) :
    ∃ T c : ℝ, 1 ≤ T ∧ 0 < c ∧ ∀ t ≥ T, c ≤ |evalX t g| := by
  let n := g.natDegree
  let a : ℝ := |(g.leadingCoeff : ℝ)|
  have ha : 0 < a := by
    have : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    exact abs_pos.mpr (by exact_mod_cast this)
  by_cases hn : n = 0
  · refine ⟨1, a, le_refl 1, ha, fun t _ => ?_⟩
    have hg0 : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hlc : g.leadingCoeff = g.coeff 0 := by rw [Polynomial.leadingCoeff]; exact congrArg g.coeff hn
    rw [hg0, evalX_eq_eval_map, Polynomial.map_C, Polynomial.eval_C, ← hlc]
    exact le_refl _
  · let M : ℝ := ∑ i ∈ Finset.range n, |(g.coeff i : ℝ)|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let T : ℝ := max 1 (2 * M / a + 1)
    refine ⟨T, a / 2, le_max_left _ _, by linarith, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * M / a < t := by
      have : 2 * M / a + 1 ≤ t := le_trans (le_max_right _ _) ht
      linarith
    have hsum : evalX t g = (g.leadingCoeff : ℝ) * t ^ n +
        ∑ i ∈ Finset.range n, (g.coeff i : ℝ) * t ^ i := by
      rw [evalX_eq_eval_map,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
        Finset.sum_range_succ, add_comm]
      congr 1
      · rw [Polynomial.coeff_map, Polynomial.leadingCoeff]; rfl
      · apply Finset.sum_congr rfl; intro i _; simp
    have htail : |∑ i ∈ Finset.range n, (g.coeff i : ℝ) * t ^ i| ≤ M * t ^ (n - 1) := by
      calc |∑ i ∈ Finset.range n, (g.coeff i : ℝ) * t ^ i|
          ≤ ∑ i ∈ Finset.range n, |(g.coeff i : ℝ) * t ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, |(g.coeff i : ℝ)| * t ^ (n - 1) := by
            apply Finset.sum_le_sum; intro i hi
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
            have hi' : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hi') (abs_nonneg _)
        _ = M * t ^ (n - 1) := by rw [Finset.sum_mul]
    have htn : t ^ n = t ^ (n - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    have hMt : M ≤ a / 2 * t := by
      have := (div_lt_iff₀ ha).mp ht2
      linarith
    have htn1 : 1 ≤ t ^ (n - 1) := one_le_pow₀ ht1
    have h1 : a / 2 * t ^ n ≤ |evalX t g| := by
      rw [hsum]
      have htri := abs_sub_abs_le_abs_add ((g.leadingCoeff : ℝ) * t ^ n)
        (∑ i ∈ Finset.range n, (g.coeff i : ℝ) * t ^ i)
      have hlead : |(g.leadingCoeff : ℝ) * t ^ n| = a * t ^ n := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      rw [hlead] at htri
      have hcmp : M * t ^ (n - 1) ≤ a / 2 * t ^ n := by
        rw [htn]; nlinarith
      linarith
    have htn_ge : 1 ≤ t ^ n := one_le_pow₀ ht1
    nlinarith

lemma exists_int_poly (g : Polynomial ℚ) :
    ∃ (D : ℕ) (G : Polynomial ℤ), 0 < D ∧
      G.map (Int.castRingHom ℚ) = C (D : ℚ) * g := by
  let D : ℕ := ∏ i ∈ g.support, (g.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (g.coeff i).pos
  let G : Polynomial ℤ :=
    ∑ i ∈ g.support, Polynomial.monomial i
      ((g.coeff i).num * (∏ j ∈ g.support.erase i, ((g.coeff j).den : ℤ)))
  refine ⟨D, G, hD, ?_⟩
  ext k
  classical
  simp only [G, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · have hprod : (D : ℚ) = ((g.coeff k).den : ℚ) *
        ∏ j ∈ g.support.erase k, ((g.coeff j).den : ℚ) := by
      dsimp [D]; push_cast
      rw [← Finset.mul_prod_erase g.support (fun j => ((g.coeff j).den : ℚ)) hk]
    rw [hprod]
    simp only [eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    have hrat : ((g.coeff k).den : ℚ) * g.coeff k = ((g.coeff k).num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc ((g.coeff k).num : ℚ) * ∏ x ∈ g.support.erase k, ((g.coeff x).den : ℚ)
        = (((g.coeff k).den : ℚ) * g.coeff k) * ∏ x ∈ g.support.erase k, ((g.coeff x).den : ℚ) := by
          rw [hrat]
      _ = ((g.coeff k).den : ℚ) * (∏ x ∈ g.support.erase k, ((g.coeff x).den : ℚ)) * g.coeff k := by
          ring
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]

lemma isPrimitive_of_irreducible {q : P2} (hq : Irreducible q) (hd : 1 ≤ q.natDegree) :
    q.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨w, rfl⟩
  rcases hq.isUnit_or_isUnit rfl with h1 | h2
  · exact Polynomial.isUnit_C.mp h1
  · exfalso
    rw [Polynomial.isUnit_iff] at h2
    rcases h2 with ⟨s, _, rfl⟩
    rw [← map_mul, Polynomial.natDegree_C] at hd
    omega

lemma bezout_P2 {q h : P2} (hq : Irreducible q) (hd : 1 ≤ q.natDegree) (hndvd : ¬ q ∣ h) :
    ∃ R : Polynomial ℚ, R ≠ 0 ∧
      ∀ t y : ℝ, eval2R t y q = 0 → eval2R t y h = 0 → evalX t R = 0 := by
  let K := FractionRing (Polynomial ℚ)
  let φ : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hprim : q.IsPrimitive := isPrimitive_of_irreducible hq hd
  have hqK : Irreducible (q.map φ) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hq
  have hndvdK : ¬ q.map φ ∣ h.map φ := by
    intro hdvd
    exact hndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map (K := K)).mpr hdvd)
  have hcop : IsCoprime (q.map φ) (h.map φ) := hqK.coprime_iff_not_dvd.mpr hndvdK
  rcases hcop with ⟨uK, vK, huv⟩
  -- Clear denominators of uK and vK in Polynomial ℚ
  classical
  let coeffs : Finset K := uK.support.image uK.coeff ∪ vK.support.image vK.coeff
  obtain ⟨⟨R, hRmem⟩, hRint⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial ℚ)) coeffs id
  have hRne : R ≠ 0 := nonZeroDivisors.ne_zero hRmem
  have liftPoly : ∀ p : Polynomial K,
      (∀ i ∈ p.support, p.coeff i ∈ coeffs) →
      ∃ P' : P2, P'.map φ = C (φ R) * p := by
    intro p hp
    choose f hf using fun i (hi : i ∈ p.support) => hRint (p.coeff i) (hp i hi)
    refine ⟨∑ i ∈ p.support.attach, Polynomial.monomial i.1 (f i.1 i.2), ?_⟩
    ext k
    simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte]
        have := hf k hk
        simpa [Algebra.smul_def, φ] using this
      · intro b _ hb
        have : b.1 ≠ k := fun h => hb (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      · intro b _
        have : b.1 ≠ k := fun h => hk (h ▸ b.2)
        simp [this]
  obtain ⟨U, hU⟩ := liftPoly uK (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨V, hV⟩ := liftPoly vK (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  have hcomb : (U * q + V * h).map φ = (C R).map φ := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU, hV, Polynomial.map_C]
    calc C (φ R) * uK * q.map φ + C (φ R) * vK * h.map φ
        = C (φ R) * (uK * q.map φ + vK * h.map φ) := by ring
      _ = C (φ R) * 1 := by rw [huv]
      _ = C (φ R) := mul_one _
  have hcomb' : U * q + V * h = C R :=
    Polynomial.map_injective φ (IsFractionRing.injective (Polynomial ℚ) K) hcomb
  refine ⟨R, hRne, fun t y hqt hht => ?_⟩
  have := congrArg (eval2R t y) hcomb'
  simp only [map_add, map_mul, eval2R_C, hqt, hht, mul_zero, add_zero] at this
  exact this.symm

lemma elim_deg0 {q : P2} (hq : Irreducible q) (hd : q.natDegree = 0) :
    ∃ T : ℤ, ∀ m ≥ T, ∀ z : ℤ, eval2R (m : ℝ) (z : ℝ) q ≠ 0 := by
  have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0; exact hq.ne_zero (by rw [hqC, h0, map_zero])
  obtain ⟨T, hT⟩ := exists_nonzero_gt (q.coeff 0) hc0
  refine ⟨⌈T⌉ + 1, fun m hm z => ?_⟩
  rw [hqC, eval2R_C]
  apply hT
  have : (T : ℝ) < (m : ℝ) := by
    have h1 : (⌈T⌉ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
    linarith
  exact this

lemma evalX_map_int (A : Polynomial ℤ) (m : ℤ) :
    evalX (m : ℝ) (A.map (Int.castRingHom ℚ)) = ((A.eval m : ℤ) : ℝ) := by
  have hcomp : (evalX (m : ℝ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      (Int.castRingHom ℝ).comp (Polynomial.evalRingHom (R := ℤ) m) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [evalX]
    · simp [evalX]
  exact RingHom.congr_fun hcomp A

lemma exists_int_poly_pair (a b : Polynomial ℚ) :
    ∃ (D : ℕ) (A B : Polynomial ℤ), 0 < D ∧
      A.map (Int.castRingHom ℚ) = C (D : ℚ) * a ∧
      B.map (Int.castRingHom ℚ) = C (D : ℚ) * b := by
  obtain ⟨D1, A1, hD1, hA1⟩ := exists_int_poly a
  obtain ⟨D2, B2, hD2, hB2⟩ := exists_int_poly b
  refine ⟨D1 * D2, C (D2 : ℤ) * A1, C (D1 : ℤ) * B2, Nat.mul_pos hD1 hD2, ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_C, hA1]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]; ring
  · rw [Polynomial.map_mul, Polynomial.map_C, hB2]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]; ring

lemma elim_deg1_pos {q : P2} (hq : Irreducible q) (hd : q.natDegree = 1)
    (ha : 1 ≤ (q.coeff 1).natDegree) :
    ∃ T : ℤ, ∀ m ≥ T, ∀ z : ℤ, eval2R (m : ℝ) (z : ℝ) q ≠ 0 := by
  let a := q.coeff 1
  let b := q.coeff 0
  have hqeq : q = C a * X + C b := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [b]
    · by_cases hk1 : k = 1
      · subst hk1; simp [a]
      · have hgt : q.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, hk, Ne.symm hk1]
  have ha0 : a ≠ 0 := by
    intro h0
    change 1 ≤ a.natDegree at ha
    rw [h0] at ha; simp at ha
  have hcop : IsCoprime a b := by
    have hprim := isPrimitive_of_irreducible hq (by omega)
    let g := EuclideanDomain.gcd a b
    have hga : g ∣ a := EuclideanDomain.gcd_dvd_left a b
    have hgb : g ∣ b := EuclideanDomain.gcd_dvd_right a b
    have hgq : C g ∣ q := by
      rw [hqeq]
      exact dvd_add (dvd_mul_of_dvd_left (_root_.map_dvd C hga) X) (_root_.map_dvd C hgb)
    have hgu : IsUnit g := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) g hgq
    rcases hgu.exists_right_inv with ⟨g', hg'⟩
    refine ⟨g' * EuclideanDomain.gcdA a b, g' * EuclideanDomain.gcdB a b, ?_⟩
    calc g' * EuclideanDomain.gcdA a b * a + g' * EuclideanDomain.gcdB a b * b
        = g' * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
      _ = g' * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = 1 := by rw [mul_comm, hg']
  rcases hcop with ⟨u, v, huv⟩
  obtain ⟨D, A, B, hD, hAmap, hBmap⟩ := exists_int_poly_pair a b
  obtain ⟨E, U, V, hE, hUmap, hVmap⟩ := exists_int_poly_pair u v
  let R : ℤ := (E * D : ℕ)
  have hRpos : 0 < R := Nat.cast_pos.mpr (Nat.mul_pos hE hD)
  have hUV : U * A + V * B = C R := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      hUmap, hAmap, hVmap, hBmap]
    simp only [R, eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
    calc C (E : ℚ) * u * (C (D : ℚ) * a) + C (E : ℚ) * v * (C (D : ℚ) * b)
        = C (E : ℚ) * C (D : ℚ) * (u * a + v * b) := by ring
      _ = C (E : ℚ) * C (D : ℚ) * 1 := by rw [huv]
      _ = C (E : ℚ) * C (D : ℚ) := mul_one _
  have hAdeg : 1 ≤ A.natDegree := by
    have hdeg1 : A.natDegree = (A.map (Int.castRingHom ℚ)).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective Int.cast_injective A).symm
    rw [hdeg1, hAmap, Polynomial.natDegree_C_mul (by exact_mod_cast hD.ne')]
    exact ha
  -- Since A.natDegree ≥ 1, for each k ∈ Icc (-R) R, A - C k ≠ 0, so it has finitely many roots
  have hne : ∀ k : ℤ, A - C k ≠ 0 := by
    intro k hk
    have h1 : A = C k := sub_eq_zero.mp hk
    rw [h1, Polynomial.natDegree_C] at hAdeg
    omega
  let bad : Finset ℤ := (Finset.Icc (-R) R).biUnion fun k => (A - C k).roots.toFinset
  let T : ℤ := (insert 0 bad).max' (Finset.insert_nonempty _ _) + 1
  refine ⟨T, fun m hm z hqz => ?_⟩
  -- From eval2R m z q = 0, deduce A.eval m * z + B.eval m = 0
  have hAzB : A.eval m * z + B.eval m = 0 := by
    have h1 : (A.eval m * z + B.eval m : ℝ) = 0 := by
      have hqR : evalX (m : ℝ) a * (z : ℝ) + evalX (m : ℝ) b = 0 := by
        simpa [hqeq, eval2R_C, eval2R_X] using hqz
      have hAe : ((A.eval m : ℤ) : ℝ) = (D : ℝ) * evalX (m : ℝ) a := by
        have := congrArg (evalX (m : ℝ)) hAmap
        rw [evalX_map_int] at this
        simpa [evalX] using this
      have hBe : ((B.eval m : ℤ) : ℝ) = (D : ℝ) * evalX (m : ℝ) b := by
        have := congrArg (evalX (m : ℝ)) hBmap
        rw [evalX_map_int] at this
        simpa [evalX] using this
      rw [hAe, hBe]
      calc (D : ℝ) * evalX (m : ℝ) a * (z : ℝ) + (D : ℝ) * evalX (m : ℝ) b
          = (D : ℝ) * (evalX (m : ℝ) a * (z : ℝ) + evalX (m : ℝ) b) := by ring
        _ = 0 := by rw [hqR, mul_zero]
    exact_mod_cast h1
  have hdvdB : A.eval m ∣ B.eval m := ⟨-z, by linarith⟩
  have hdvdR : A.eval m ∣ R := by
    have hval := congrArg (Polynomial.eval m) hUV
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hval
    rw [← hval]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvdB _)
  have habs : |A.eval m| ≤ R := by
    apply Int.le_of_dvd hRpos
    rcases abs_choice (A.eval m) with h | h <;> rw [h]
    · exact hdvdR
    · exact neg_dvd.mpr hdvdR
  have hmemIcc : A.eval m ∈ Finset.Icc (-R) R := by
    rw [Finset.mem_Icc]
    exact abs_le.mp habs
  have hm_bad : m ∈ bad := by
    rw [Finset.mem_biUnion]
    refine ⟨A.eval m, hmemIcc, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne _), Polynomial.IsRoot.def]
    simp
  have hm_le : m ≤ (insert 0 bad).max' (Finset.insert_nonempty _ _) :=
    Finset.le_max' _ m (Finset.mem_insert_of_mem hm_bad)
  omega

lemma elim_deg1_zero {q : P2} (_hq : Irreducible q) (hd : q.natDegree = 1)
    (ha : (q.coeff 1).natDegree = 0) (h0 : ∀ z : ℤ, eval2R 0 (z : ℝ) q ≠ 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ m : ℤ, c ∣ m → ∀ z : ℤ, eval2R (m : ℝ) (z : ℝ) q ≠ 0 := by
  let a := q.coeff 1
  let b := q.coeff 0
  have hqeq : q = C a * X + C b := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [b]
    · by_cases hk1 : k = 1
      · subst hk1; simp [a]
      · have hgt : q.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, hk, Ne.symm hk1]
  have ha0 : a ≠ 0 := by
    intro h
    have : q.natDegree = 0 := by
      rw [hqeq, h, map_zero, zero_mul, zero_add]; exact Polynomial.natDegree_C b
    omega
  obtain ⟨D, A, B, hD, hAmap, hBmap⟩ := exists_int_poly_pair a b
  have hAdeg : A.natDegree = 0 := by
    have hdeg1 : A.natDegree = (A.map (Int.castRingHom ℚ)).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective Int.cast_injective A).symm
    rw [hdeg1, hAmap, Polynomial.natDegree_C_mul (by exact_mod_cast hD.ne'), ha]
  let c : ℤ := A.coeff 0
  have hAC : A = C c := Polynomial.eq_C_of_natDegree_eq_zero hAdeg
  have hc0 : c ≠ 0 := by
    intro hc
    have hA0 : A = 0 := by rw [hAC, hc, map_zero]
    rw [hA0, Polynomial.map_zero] at hAmap
    have : C (D : ℚ) * a = 0 := hAmap.symm
    rcases mul_eq_zero.mp this with h1 | h2
    · exact (Nat.cast_ne_zero.mpr hD.ne') (Polynomial.C_eq_zero.mp h1)
    · exact ha0 h2
  have eval_rel : ∀ m z : ℤ, eval2R (m : ℝ) (z : ℝ) q = 0 ↔ c * z + B.eval m = 0 := by
    intro m z
    have hAe : (c : ℝ) = (D : ℝ) * evalX (m : ℝ) a := by
      have := congrArg (evalX (m : ℝ)) hAmap
      rw [evalX_map_int, hAC, Polynomial.eval_C] at this
      simpa [evalX] using this
    have hBe : ((B.eval m : ℤ) : ℝ) = (D : ℝ) * evalX (m : ℝ) b := by
      have := congrArg (evalX (m : ℝ)) hBmap
      rw [evalX_map_int] at this
      simpa [evalX] using this
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hqR : eval2R (m : ℝ) (z : ℝ) q = evalX (m : ℝ) a * (z : ℝ) + evalX (m : ℝ) b := by
      simp [hqeq, eval2R_C, eval2R_X]
    rw [hqR]
    constructor
    · intro h
      have hR : ((c * z + B.eval m : ℤ) : ℝ) = 0 := by
        push_cast; rw [hAe, hBe]
        calc (D : ℝ) * evalX (m : ℝ) a * (z : ℝ) + (D : ℝ) * evalX (m : ℝ) b
            = (D : ℝ) * (evalX (m : ℝ) a * (z : ℝ) + evalX (m : ℝ) b) := by ring
          _ = 0 := by rw [h, mul_zero]
      exact_mod_cast hR
    · intro h
      have hR : (D : ℝ) * (evalX (m : ℝ) a * (z : ℝ) + evalX (m : ℝ) b) = 0 := by
        have h1 : ((c * z + B.eval m : ℤ) : ℝ) = 0 := by exact_mod_cast h
        push_cast at h1; rw [hAe, hBe] at h1
        linarith
      exact (mul_eq_zero.mp hR).resolve_left hDR
  have hndvd0 : ¬ c ∣ B.eval 0 := by
    rintro ⟨k, hk⟩
    have := (eval_rel 0 (-k)).mpr (by linarith)
    exact h0 (-k) (by simpa using this)
  refine ⟨c, hc0, fun m hcm z hqz => ?_⟩
  have hcz := (eval_rel m z).mp hqz
  have hcmB : c ∣ B.eval m := ⟨-z, by linarith⟩
  have hsub : m - 0 ∣ B.eval m - B.eval 0 := Polynomial.sub_dvd_eval_sub m 0 B
  rw [sub_zero] at hsub
  have hcsub : c ∣ B.eval m - B.eval 0 := dvd_trans hcm hsub
  have hc0B : c ∣ B.eval 0 := by
    have := dvd_sub hcmB hcsub
    simpa using this
  exact hndvd0 hc0B

noncomputable def scaleX (M : ℚ) (hM : M ≠ 0) : Polynomial ℚ ≃+* Polynomial ℚ :=
  RingEquiv.ofRingHom
    (Polynomial.eval₂RingHom C (C M * X))
    (Polynomial.eval₂RingHom C (C M⁻¹ * X))
    (by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hM, map_one, one_mul])
    (by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hM, map_one, one_mul])

noncomputable def scaleY (M : ℚ) (hM : M ≠ 0) : P2 ≃+* P2 :=
  Polynomial.mapEquiv (scaleX M hM)

lemma evalX_scaleX (M : ℚ) (hM : M ≠ 0) (t : ℝ) (g : Polynomial ℚ) :
    evalX t (scaleX M hM g) = evalX ((M : ℝ) * t) g := by
  have h : (evalX t).comp (scaleX M hM).toRingHom = evalX ((M : ℝ) * t) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [evalX, scaleX]
    · simp [evalX, scaleX]
  exact RingHom.congr_fun h g

lemma eval2R_scaleY (M : ℚ) (hM : M ≠ 0) (t y : ℝ) (q : P2) :
    eval2R t y (scaleY M hM q) = eval2R ((M : ℝ) * t) y q := by
  simp only [eval2R_apply, evalY, scaleY, Polynomial.mapEquiv_apply, Polynomial.map_map]
  have hcomp : (evalX t).comp (scaleX M hM).toRingHom = evalX ((M : ℝ) * t) :=
    RingHom.ext fun g => evalX_scaleX M hM t g
  exact congrArg (fun φ => (q.map φ).eval y) hcomp

/-! ### Section 4: Global smooth real-root branches and higher derivative recursion -/

lemma continuous_eval2R (h : P2) : Continuous (fun x : ℝ × ℝ => eval2R x.1 x.2 h) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun x : ℝ × ℝ => eval2R x.1 x.2 (p + q)) =
        fun x => eval2R x.1 x.2 p + eval2R x.1 x.2 q := by ext x; simp
    rw [hfun]; exact hp.add hq
  | monomial n g =>
    have hfun : (fun x : ℝ × ℝ => eval2R x.1 x.2 (Polynomial.monomial n g)) =
        fun x => (g.map (algebraMap ℚ ℝ)).eval x.1 * x.2 ^ n := by
      ext x
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eval2R_C, eval2R_X,
        evalX_eq_eval_map]
    rw [hfun]
    exact ((g.map (algebraMap ℚ ℝ)).continuous.comp continuous_fst).mul (continuous_snd.pow n)

lemma hasDerivAt_eval2R_y (h : P2) (t y : ℝ) :
    HasDerivAt (fun u => eval2R t u h) (eval2R t y h.derivative) y := by
  change HasDerivAt (fun u => (evalY h t).eval u) ((evalY h.derivative t).eval y) y
  rw [evalY, evalY, ← Polynomial.derivative_map]
  exact (evalY h t).hasDerivAt y

lemma hasDerivAt_eval2R_t (h : P2) (t y : ℝ) :
    HasDerivAt (fun s => eval2R s y h) (eval2R t y (derivX h)) t := by
  simpa using hasDerivAt_eval2R h (hasDerivAt_const t y)

lemma cauchy_root_bound (q : P2) (hq : q ≠ 0) :
    ∃ T C : ℝ, ∃ K : ℕ, 1 ≤ T ∧ 0 < C ∧
      ∀ t ≥ T, evalX t q.leadingCoeff ≠ 0 ∧
        ∀ y : ℝ, eval2R t y q = 0 → |y| ≤ C * t ^ K := by
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  obtain ⟨T, c, hT1, hcpos, hclow⟩ := exists_lower_bound_gt q.leadingCoeff hlc
  let d := q.natDegree
  choose Ci hCi_pos hCi_bd using fun i => exists_upper_bound_ge (q.coeff i)
  let K : ℕ := (Finset.range d).sup fun i => (q.coeff i).natDegree
  let S : ℝ := ∑ i ∈ Finset.range d, Ci i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => le_of_lt (hCi_pos i)
  let Cb : ℝ := 1 + S / c
  have hC : 0 < Cb := by positivity
  refine ⟨T, Cb, K, hT1, hC, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans hT1 ht
  have ht0 : 0 ≤ t := by linarith
  have hlt_c : c ≤ |evalX t q.leadingCoeff| := hclow t ht
  have hlc_ne : evalX t q.leadingCoeff ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hlt_c; linarith
  refine ⟨hlc_ne, fun y hy => ?_⟩
  by_cases hd0 : d = 0
  · exfalso
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hlc0 : q.leadingCoeff = q.coeff 0 := by
      rw [Polynomial.leadingCoeff]; exact congrArg q.coeff hd0
    rw [hqC, eval2R_C, ← hlc0] at hy
    exact hlc_ne hy
  · by_cases hy1 : |y| ≤ 1
    · have hSc : 0 ≤ S / c := div_nonneg hS (le_of_lt hcpos)
      have h1 : (1 : ℝ) ≤ Cb := by dsimp [Cb]; linarith
      have h2 : (1 : ℝ) ≤ t ^ K := one_le_pow₀ ht1
      nlinarith
    · push Not at hy1
      have hsum : eval2R t y q = evalX t q.leadingCoeff * y ^ d +
          ∑ i ∈ Finset.range d, evalX t (q.coeff i) * y ^ i := by
        rw [eval2R_apply, evalY,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
          Finset.sum_range_succ, add_comm]
        congr 1
        · rw [Polynomial.coeff_map, Polynomial.leadingCoeff]
        · apply Finset.sum_congr rfl; intro i _; rw [Polynomial.coeff_map]
      have heq : evalX t q.leadingCoeff * y ^ d =
          -(∑ i ∈ Finset.range d, evalX t (q.coeff i) * y ^ i) := by linarith
      have h1 : |evalX t q.leadingCoeff| * |y| ^ d ≤ S * t ^ K * |y| ^ (d - 1) := by
        calc |evalX t q.leadingCoeff| * |y| ^ d
            = |evalX t q.leadingCoeff * y ^ d| := by rw [abs_mul, abs_pow]
          _ = |∑ i ∈ Finset.range d, evalX t (q.coeff i) * y ^ i| := by rw [heq, abs_neg]
          _ ≤ ∑ i ∈ Finset.range d, |evalX t (q.coeff i) * y ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range d, (Ci i * t ^ K) * |y| ^ (d - 1) := by
              apply Finset.sum_le_sum; intro i hi
              rw [abs_mul, abs_pow]
              have hleK : (q.coeff i).natDegree ≤ K :=
                Finset.le_sup (f := fun j => (q.coeff j).natDegree) hi
              have hci : |evalX t (q.coeff i)| ≤ Ci i * t ^ K := by
                calc |evalX t (q.coeff i)| ≤ Ci i * t ^ (q.coeff i).natDegree := hCi_bd i t ht1
                  _ ≤ Ci i * t ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hleK)
                        (le_of_lt (hCi_pos i))
              have hyi : |y| ^ i ≤ |y| ^ (d - 1) :=
                pow_le_pow_right₀ (le_of_lt hy1) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
              exact mul_le_mul hci hyi (pow_nonneg (abs_nonneg _) _)
                (mul_nonneg (le_of_lt (hCi_pos i)) (pow_nonneg ht0 _))
          _ = S * t ^ K * |y| ^ (d - 1) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hyd : |y| ^ d = |y| * |y| ^ (d - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
      have hypos : 0 < |y| ^ (d - 1) := pow_pos (by linarith) _
      have h2 : c * |y| ≤ S * t ^ K := by
        have h3 : c * |y| * |y| ^ (d - 1) ≤ |evalX t q.leadingCoeff| * |y| ^ d := by
          rw [hyd, mul_assoc]; exact mul_le_mul_of_nonneg_right hlt_c (by positivity)
        have h4 : c * |y| * |y| ^ (d - 1) ≤ S * t ^ K * |y| ^ (d - 1) := le_trans h3 h1
        exact le_of_mul_le_mul_right h4 hypos
      have h3 : |y| ≤ (S / c) * t ^ K := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]; linarith
      have htk : 0 ≤ t ^ K := pow_nonneg ht0 _
      have h4 : (S / c) * t ^ K ≤ Cb * t ^ K := by
        dsimp [Cb]; nlinarith
      exact le_trans h3 h4

lemma local_unique_root_pos {q : P2} {t₀ y₀ : ℝ}
    (hF0 : eval2R t₀ y₀ q = 0) (hFy0 : 0 < eval2R t₀ y₀ q.derivative) :
    ∀ ε₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧ ∃ δ > 0,
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        ∃! y, y ∈ Set.Icc (y₀ - ε) (y₀ + ε) ∧ eval2R t y q = 0) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε),
        eval2R t y q = 0 → y ∈ Set.Ioo (y₀ - ε) (y₀ + ε)) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε),
        0 < eval2R t y q.derivative) := by
  intro ε₀ hε₀
  have hcont_y := (continuous_eval2R q.derivative).continuousAt (x := (t₀, y₀))
  have hev : ∀ᶠ p : ℝ × ℝ in nhds (t₀, y₀), 0 < eval2R p.1 p.2 q.derivative :=
    hcont_y.eventually (Ioi_mem_nhds hFy0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := hev
  let ε : ℝ := min ε₀ (r / 2)
  have hεpos : 0 < ε := lt_min hε₀ (by linarith)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεr : ε < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpos_box : ∀ t y, |t - t₀| < r → y ∈ Set.Icc (y₀ - ε) (y₀ + ε) →
      0 < eval2R t y q.derivative := by
    intro t y ht hy
    refine hr (y := (t, y)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ht (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hmono : ∀ t, |t - t₀| < r →
      StrictMonoOn (fun u => eval2R t u q) (Set.Icc (y₀ - ε) (y₀ + ε)) := by
    intro t ht
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (evalY q t).continuous.continuousOn
    · intro u hu
      rw [(hasDerivAt_eval2R_y q t u).deriv]
      exact hpos_box t u ht (interior_subset hu)
  have hlo0 : eval2R t₀ (y₀ - ε) q < 0 := by
    rw [← hF0]
    exact hmono t₀ (by simp [hrpos]) ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhi0 : 0 < eval2R t₀ (y₀ + ε) q := by
    rw [← hF0]
    exact hmono t₀ (by simp [hrpos]) ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  have hcont_lo : ContinuousAt (fun s => eval2R s (y₀ - ε) q) t₀ :=
    ((continuous_eval2R q).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_hi : ContinuousAt (fun s => eval2R s (y₀ + ε) q) t₀ :=
    ((continuous_eval2R q).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hev_lo := Metric.eventually_nhds_iff.mp (hcont_lo.eventually (Iio_mem_nhds hlo0))
  have hev_hi := Metric.eventually_nhds_iff.mp (hcont_hi.eventually (Ioi_mem_nhds hhi0))
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hev_lo
  obtain ⟨δ2, hδ2pos, hδ2⟩ := hev_hi
  let δ : ℝ := min r (min δ1 δ2)
  have hδpos : 0 < δ := lt_min hrpos (lt_min hδ1pos hδ2pos)
  refine ⟨ε, hεpos, hεle, δ, hδpos, ?_, ?_, ?_⟩
  · intro t ht
    have htr : |t - t₀| < r := by
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hlo : eval2R t (y₀ - ε) q < 0 := by
      apply hδ1; rw [Real.dist_eq]
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (min_le_left _ _))
    have hhi : 0 < eval2R t (y₀ + ε) q := by
      apply hδ2; rw [Real.dist_eq]
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (min_le_right _ _))
    have hivt := intermediate_value_Icc (by linarith : y₀ - ε ≤ y₀ + ε)
      ((evalY q t).continuous.continuousOn (s := Set.Icc (y₀ - ε) (y₀ + ε)))
    obtain ⟨y, hyIcc, hy0⟩ := hivt ⟨le_of_lt hlo, le_of_lt hhi⟩
    refine ⟨y, ⟨hyIcc, hy0⟩, fun y' ⟨hy'Icc, hy'0⟩ => ?_⟩
    exact (hmono t htr).injOn hy'Icc hyIcc (hy'0.trans hy0.symm)
  · intro t ht y hyIcc hy0
    have hlo : eval2R t (y₀ - ε) q < 0 := by
      apply hδ1; rw [Real.dist_eq]
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (min_le_left _ _))
    have hhi : 0 < eval2R t (y₀ + ε) q := by
      apply hδ2; rw [Real.dist_eq]
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨lt_of_le_of_ne hyIcc.1 (fun h => by rw [h, hy0] at hlo; linarith),
            lt_of_le_of_ne hyIcc.2 (fun h => by rw [← h, hy0] at hhi; linarith)⟩
  · intro t ht y hyIcc
    have htr : |t - t₀| < r := by
      have : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact lt_of_lt_of_le this (min_le_left _ _)
    exact hpos_box t y htr hyIcc

lemma local_unique_root {q : P2} {t₀ y₀ : ℝ}
    (hF0 : eval2R t₀ y₀ q = 0) (hFy0 : eval2R t₀ y₀ q.derivative ≠ 0) :
    ∀ ε₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧ ∃ δ > 0,
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        ∃! y, y ∈ Set.Icc (y₀ - ε) (y₀ + ε) ∧ eval2R t y q = 0) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε),
        eval2R t y q = 0 → y ∈ Set.Ioo (y₀ - ε) (y₀ + ε)) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ y ∈ Set.Icc (y₀ - ε) (y₀ + ε),
        eval2R t y q.derivative ≠ 0) := by
  intro ε₀ hε₀
  rcases lt_or_gt_of_ne hFy0 with hneg | hpos
  · have hF0' : eval2R t₀ y₀ (-q) = 0 := by simp [hF0]
    have hFy0' : 0 < eval2R t₀ y₀ (-q).derivative := by simp [hneg]
    obtain ⟨ε, hεpos, hεle, δ, hδpos, h1, h2, h3⟩ := local_unique_root_pos hF0' hFy0' ε₀ hε₀
    refine ⟨ε, hεpos, hεle, δ, hδpos, ?_, ?_, ?_⟩
    · intro t ht
      simpa using h1 t ht
    · intro t ht y hy hy0
      exact h2 t ht y hy (by simp [hy0])
    · intro t ht y hy h0
      have := h3 t ht y hy
      simp [h0] at this
  · obtain ⟨ε, hεpos, hεle, δ, hδpos, h1, h2, h3⟩ := local_unique_root_pos hF0 hpos ε₀ hε₀
    exact ⟨ε, hεpos, hεle, δ, hδpos, h1, h2, fun t ht y hy => ne_of_gt (h3 t ht y hy)⟩

lemma hasDerivAt_of_root_branch {q : P2} {y : ℝ → ℝ} {t₀ : ℝ}
    (hy_cont : ContinuousAt y t₀)
    (hy_root : ∀ᶠ s in nhds t₀, eval2R s (y s) q = 0)
    (hFy0 : eval2R t₀ (y t₀) q.derivative ≠ 0) :
    HasDerivAt y (- eval2R t₀ (y t₀) (derivX q) / eval2R t₀ (y t₀) q.derivative) t₀ := by
  have hF0 : eval2R t₀ (y t₀) q = 0 := hy_root.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  -- Choose MVT midpoint η s between y t₀ and y s
  have hex_η : ∀ s : ℝ, ∃ η : ℝ,
      |η - y t₀| ≤ |y s - y t₀| ∧
      eval2R s (y s) q - eval2R s (y t₀) q = eval2R s η q.derivative * (y s - y t₀) := by
    intro s
    rcases lt_trichotomy (y t₀) (y s) with hlt | heq | hgt
    · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => eval2R s u q)
        (fun u => eval2R s u q.derivative) hlt
        (evalY q s).continuous.continuousOn
        (fun u _ => hasDerivAt_eval2R_y q s u)
      refine ⟨η, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith [hη.1]), abs_of_nonneg (by linarith)]
        linarith [hη.2]
      · have hne : y s - y t₀ ≠ 0 := by linarith
        exact ((eq_div_iff hne).mp hslope).symm
    · exact ⟨y t₀, by simp [heq], by simp [heq]⟩
    · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => eval2R s u q)
        (fun u => eval2R s u q.derivative) hgt
        (evalY q s).continuous.continuousOn
        (fun u _ => hasDerivAt_eval2R_y q s u)
      refine ⟨η, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith [hη.2]), abs_of_nonpos (by linarith)]
        linarith [hη.1]
      · have hne : y t₀ - y s ≠ 0 := by linarith
        have h1 := (eq_div_iff hne).mp hslope
        linarith
  choose η hη_dist hη_eq using hex_η
  have hη_tend : Filter.Tendsto η (nhds t₀) (nhds (y t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hy_cont ε hε] with s hs
    rw [Real.dist_eq] at hs ⊢
    exact lt_of_le_of_lt (hη_dist s) hs
  have hFy_tend : Filter.Tendsto (fun s => eval2R s (η s) q.derivative) (nhds t₀)
      (nhds (eval2R t₀ (y t₀) q.derivative)) := by
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => eval2R p.1 p.2 q.derivative) (t₀, y t₀) :=
      (continuous_eval2R q.derivative).continuousAt
    exact hcomp.tendsto.comp (Filter.tendsto_id.prodMk_nhds hη_tend)
  have hFy_ne : ∀ᶠ s in nhds t₀, eval2R s (η s) q.derivative ≠ 0 :=
    hFy_tend.eventually_ne hFy0
  have hFt_tend : Filter.Tendsto (slope (fun s => eval2R s (y t₀) q) t₀)
      (nhdsWithin t₀ {t₀}ᶜ) (nhds (eval2R t₀ (y t₀) (derivX q))) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_eval2R_t q t₀ (y t₀))
  have hrhs_tend : Filter.Tendsto
      (fun s => - slope (fun u => eval2R u (y t₀) q) t₀ s / eval2R s (η s) q.derivative)
      (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (- eval2R t₀ (y t₀) (derivX q) / eval2R t₀ (y t₀) q.derivative)) :=
    (hFt_tend.neg).div (hFy_tend.mono_left nhdsWithin_le_nhds) hFy0
  refine hrhs_tend.congr' ?_
  have hmem : ∀ᶠ s in nhdsWithin t₀ {t₀}ᶜ,
      eval2R s (y s) q = 0 ∧ eval2R s (η s) q.derivative ≠ 0 ∧ s ≠ t₀ := by
    filter_upwards [hy_root.filter_mono nhdsWithin_le_nhds,
      hFy_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hmem] with s ⟨hs0, hFy_s, hst⟩
  simp only [slope_def_field]
  have hsub : s - t₀ ≠ 0 := sub_ne_zero.mpr hst
  have heq := hη_eq s
  rw [hs0, zero_sub] at heq
  have heq2 : eval2R s (y t₀) q - eval2R t₀ (y t₀) q =
      - (eval2R s (η s) q.derivative * (y s - y t₀)) := by linarith
  rw [heq2]
  field_simp [hsub, hFy_s]

noncomputable def rootFinset (q : P2) (t : ℝ) : Finset ℝ :=
  (evalY q t).roots.toFinset

noncomputable def rootList (q : P2) (t : ℝ) : List ℝ :=
  (rootFinset q t).sort (· ≤ ·)

noncomputable def rootBranch (q : P2) (j : ℕ) (t : ℝ) : ℝ :=
  (rootList q t).getD j 0

lemma mem_rootFinset_iff {q : P2} {t y : ℝ} (hne : evalY q t ≠ 0) :
    y ∈ rootFinset q t ↔ eval2R t y q = 0 := by
  simp [rootFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval2R_apply]

lemma evalY_ne_zero_of_leadingCoeff {q : P2} {t : ℝ} (hlc : evalX t q.leadingCoeff ≠ 0) :
    evalY q t ≠ 0 := by
  intro h0
  have := congrArg (fun p : Polynomial ℝ => p.coeff q.natDegree) h0
  simp only [evalY, Polynomial.coeff_map, Polynomial.coeff_zero] at this
  exact hlc this

lemma local_root_branches {q : P2} {T₀ C : ℝ} {K : ℕ}
    (hT₀ : 1 ≤ T₀)
    (hlc : ∀ t > T₀, evalX t q.leadingCoeff ≠ 0)
    (hbd : ∀ t > T₀, ∀ y : ℝ, eval2R t y q = 0 → |y| ≤ C * t ^ K)
    (hsimple : ∀ t > T₀, ∀ y : ℝ, eval2R t y q = 0 → eval2R t y q.derivative ≠ 0)
    {t₀ : ℝ} (ht₀ : T₀ < t₀) :
    ∃ δ > 0,
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), (rootFinset q t).card = (rootFinset q t₀).card) ∧
      (∀ j < (rootFinset q t₀).card,
        HasDerivAt (rootBranch q j)
          (- eval2R t₀ (rootBranch q j t₀) (derivX q) /
            eval2R t₀ (rootBranch q j t₀) q.derivative) t₀) := by
  let k := (rootFinset q t₀).card
  let L₀ := rootList q t₀
  have hlen₀ : L₀.length = k := Finset.length_sort _
  have hnodup₀ : L₀.Nodup := Finset.sort_nodup _ _
  have hsorted₀ : L₀.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict₀ : L₀.Pairwise (· < ·) :=
    (hsorted₀.and hnodup₀).imp fun h => lt_of_le_of_ne h.1 h.2
  let r : Fin k → ℝ := fun i => L₀[i.1]'(by omega)
  have hr_mono : StrictMono r := fun i j hij =>
    List.pairwise_iff_getElem.mp hstrict₀ i.1 j.1 (by omega) (by omega) hij
  have hr_eq_branch : ∀ i : Fin k, r i = rootBranch q i.1 t₀ := by
    intro i
    dsimp [r, rootBranch]
    change L₀[i.1]'(by omega) = L₀.getD i.1 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < L₀.length)]
    rfl
  have hr_mem : ∀ i : Fin k, r i ∈ rootFinset q t₀ := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hr_root : ∀ i : Fin k, eval2R t₀ (r i) q = 0 := fun i =>
    (mem_rootFinset_iff (evalY_ne_zero_of_leadingCoeff (hlc t₀ ht₀))).mp (hr_mem i)
  have hr_simple : ∀ i : Fin k, eval2R t₀ (r i) q.derivative ≠ 0 := fun i =>
    hsimple t₀ ht₀ (r i) (hr_root i)
  -- Choose ε₀ > 0 strictly smaller than a third of every gap between distinct roots
  have hex_ε₀ : ∃ ε₀ > 0, ∀ i j : Fin k, i < j → 3 * ε₀ < r j - r i := by
    let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp fun p => r p.2 - r p.1
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp'
        exact sub_pos.mpr (hr_mono (Finset.mem_filter.mp hp').2)
      refine ⟨m / 4, by linarith, fun i j hij => ?_⟩
      have hle : m ≤ r j - r i :=
        Finset.inf'_le (f := fun p : Fin k × Fin k => r p.2 - r p.1) (b := (i, j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun i j hij => ?_⟩
      exfalso; exact hp ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_gap⟩ := hex_ε₀
  -- Apply local_unique_root to each root r i
  have hloc : ∀ i : Fin k, ∃ ε > 0, ε ≤ ε₀ ∧ ∃ δ > 0,
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        ∃! y, y ∈ Set.Icc (r i - ε) (r i + ε) ∧ eval2R t y q = 0) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ y ∈ Set.Icc (r i - ε) (r i + ε),
        eval2R t y q = 0 → y ∈ Set.Ioo (r i - ε) (r i + ε)) := by
    intro i
    obtain ⟨ε, hεp, hεle, δ, hδp, h1, h2, _⟩ :=
      local_unique_root (hr_root i) (hr_simple i) ε₀ hε₀_pos
    exact ⟨ε, hεp, hεle, δ, hδp, h1, h2⟩
  choose ε hε_pos hε_le δi hδi_pos huniq hinter using hloc
  -- Compactness outside the open intervals around the roots
  let M₀ : ℝ := max 1 (C * (t₀ + 1) ^ K + 1)
  let U_roots : Set ℝ := ⋃ i : Fin k, Set.Ioo (r i - ε i) (r i + ε i)
  let K_out : Set ℝ := Set.Icc (-M₀) M₀ \ U_roots
  have hK_comp : IsCompact K_out :=
    isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have hK_ne0 : ∀ y ∈ K_out, eval2R t₀ y q ≠ 0 := by
    intro y hy hy0
    have hy_mem : y ∈ rootFinset q t₀ :=
      (mem_rootFinset_iff (evalY_ne_zero_of_leadingCoeff (hlc t₀ ht₀))).mpr hy0
    have hy_list : y ∈ L₀ := (Finset.mem_sort (· ≤ ·)).mpr hy_mem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy_list
    have hi_mem : L₀[idx] ∈ U_roots := Set.mem_iUnion.mpr
      ⟨⟨idx, by omega⟩, by dsimp [r]; constructor <;> linarith [hε_pos ⟨idx, by omega⟩]⟩
    exact hy.2 hi_mem
  have hex_nbhd : ∀ y ∈ K_out, ∃ δy > 0, ∃ ηy > 0,
      ∀ t y', |t - t₀| < δy → |y' - y| < ηy → eval2R t y' q ≠ 0 := by
    intro y hy
    have hcont := (continuous_eval2R q).continuousAt (x := (t₀, y))
    have hev := Metric.eventually_nhds_iff.mp (hcont.eventually_ne (hK_ne0 y hy))
    obtain ⟨ρ, hρp, hρ⟩ := hev
    refine ⟨ρ, hρp, ρ, hρp, fun t y' ht hy' => hρ (y := (t, y')) ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ht hy'
  -- Finite subcover of K_out
  have hex_δout : ∃ δout > 0, ∀ t ∈ Set.Ioo (t₀ - δout) (t₀ + δout),
      ∀ y ∈ K_out, eval2R t y q ≠ 0 := by
    have hopen_cov : ∀ y : ℝ, ∃ U : Set ℝ, IsOpen U ∧
        (y ∈ K_out → y ∈ U ∧ ∃ δy > 0, ∀ t y', |t - t₀| < δy → y' ∈ U → eval2R t y' q ≠ 0) := by
      intro y
      by_cases hy : y ∈ K_out
      · obtain ⟨δy, hδyp, ηy, hηyp, hne⟩ := hex_nbhd y hy
        refine ⟨Set.Ioo (y - ηy) (y + ηy), isOpen_Ioo, fun _ => ⟨⟨by linarith, by linarith⟩,
          δy, hδyp, fun t y' ht hy' => hne t y' ht
            (abs_sub_lt_iff.mpr ⟨by linarith [hy'.2], by linarith [hy'.1]⟩)⟩⟩
      · exact ⟨∅, isOpen_empty, fun h => absurd h hy⟩
    choose U hU_open hU_prop using hopen_cov
    obtain ⟨F, hFK, hFfin, hFcov⟩ := hK_comp.elim_finite_subcover_image
      (fun y _ => hU_open y) (fun y hy => Set.mem_biUnion hy (hU_prop y hy).1)
    let Fs : Finset ℝ := hFfin.toFinset
    have hFδ : ∀ y ∈ Fs, ∃ δy > 0, ∀ t y', |t - t₀| < δy → y' ∈ U y → eval2R t y' q ≠ 0 :=
      fun y hy => (hU_prop y (hFK (hFfin.mem_toFinset.mp hy))).2
    choose δF hδF_pos hδF_ne using hFδ
    by_cases hFn : Fs.Nonempty
    · let δout := Fs.attach.inf' (Finset.Nonempty.attach hFn) fun y => δF y.1 y.2
      have hδout_pos : 0 < δout := by
        rw [Finset.lt_inf'_iff]; intro y _; exact hδF_pos y.1 y.2
      refine ⟨δout, hδout_pos, fun t ht y hyK => ?_⟩
      obtain ⟨z, hzF, hyUz⟩ := Set.mem_iUnion₂.mp (hFcov hyK)
      have hzFs : z ∈ Fs := hFfin.mem_toFinset.mpr hzF
      have hle : δout ≤ δF z hzFs :=
        Finset.inf'_le (f := fun x : {x // x ∈ Fs} => δF x.1 x.2) (Finset.mem_attach Fs ⟨z, hzFs⟩)
      have htd : |t - t₀| < δF z hzFs :=
        lt_of_lt_of_le (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) hle
      exact hδF_ne z hzFs t y htd hyUz
    · rw [Finset.not_nonempty_iff_eq_empty] at hFn
      refine ⟨1, zero_lt_one, fun t _ y hyK => ?_⟩
      obtain ⟨z, hzF, _⟩ := Set.mem_iUnion₂.mp (hFcov hyK)
      have hzFs : z ∈ Fs := hFfin.mem_toFinset.mpr hzF
      rw [hFn] at hzFs
      exact absurd hzFs (Finset.notMem_empty _)
  obtain ⟨δout, hδout_pos, hδout_ne⟩ := hex_δout
  -- Combine all δ's into a single δ > 0
  have hex_δi : ∃ δmin > 0, ∀ i : Fin k, δmin ≤ δi i := by
    by_cases hk0 : k = 0
    · exact ⟨1, zero_lt_one, fun i => absurd i.2 (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne δi, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
      show 0 < Finset.univ.inf' hne δi
      rw [Finset.lt_inf'_iff]; intro i _; exact hδi_pos i
  obtain ⟨δmin, hδmin_pos, hδmin_le⟩ := hex_δi
  let δ : ℝ := min (min (t₀ - T₀) 1) (min δout δmin)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) zero_lt_one) (lt_min hδout_pos hδmin_pos)
  -- Key property on Ioo (t₀ - δ) (t₀ + δ)
  have hlocal : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      (rootFinset q t).card = k ∧
      ∀ i : Fin k, rootBranch q i.1 t ∈ Set.Icc (r i - ε i) (r i + ε i) ∧
        eval2R t (rootBranch q i.1 t) q = 0 := by
    intro t ht
    have htT : T₀ < t := by
      have : δ ≤ t₀ - T₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [ht.1]
    have ht1 : t < t₀ + 1 := by
      have : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [ht.2]
    have htout : t ∈ Set.Ioo (t₀ - δout) (t₀ + δout) := by
      have : δ ≤ δout := le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hti : ∀ i : Fin k, t ∈ Set.Ioo (t₀ - δi i) (t₀ + δi i) := fun i => by
      have : δ ≤ δi i := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hδmin_le i))
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hex_u : ∀ i : Fin k, ∃ y, y ∈ Set.Icc (r i - ε i) (r i + ε i) ∧ eval2R t y q = 0 :=
      fun i => (huniq i t (hti i)).exists
    choose u hu_Icc hu_root using hex_u
    have hu_mono : StrictMono u := by
      intro i j hij
      have hgap := hε₀_gap i j hij
      have h1 : u i ≤ r i + ε i := (hu_Icc i).2
      have h2 : r j - ε j ≤ u j := (hu_Icc j).1
      linarith [hε_le i, hε_le j, hε₀_pos]
    have hmem_iff : ∀ y, y ∈ rootFinset q t ↔ y ∈ List.ofFn u := by
      intro y
      rw [mem_rootFinset_iff (evalY_ne_zero_of_leadingCoeff (hlc t htT)), List.mem_ofFn]
      constructor
      · intro hy0
        have hybd : |y| ≤ C * t ^ K := hbd t htT y hy0
        have ht_pos : 0 ≤ t := by linarith
        have hC_nonneg : 0 ≤ C * t ^ K := le_trans (abs_nonneg y) hybd
        have hM0_ge : C * t ^ K ≤ M₀ := by
          have hpow : t ^ K ≤ (t₀ + 1) ^ K := pow_le_pow_left₀ ht_pos (le_of_lt ht1) K
          have hC0 : 0 ≤ C := by
            have : 0 < t ^ K := pow_pos (by linarith) K
            nlinarith
          have : C * t ^ K ≤ C * (t₀ + 1) ^ K := mul_le_mul_of_nonneg_left hpow hC0
          exact le_trans (by linarith) (le_max_right 1 (C * (t₀ + 1) ^ K + 1))
        have hyM : y ∈ Set.Icc (-M₀) M₀ := abs_le.mp (le_trans hybd hM0_ge)
        have hyU : y ∈ U_roots := by
          by_contra hnot
          exact hδout_ne t htout y ⟨hyM, hnot⟩ hy0
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyU
        refine ⟨i, ?_⟩
        exact ((huniq i t (hti i)).unique ⟨hu_Icc i, hu_root i⟩
          ⟨Set.Ioo_subset_Icc_self hi, hy0⟩)
      · rintro ⟨i, rfl⟩; exact hu_root i
    have hlist_eq : rootList q t = List.ofFn u := by
      have hnd1 : (rootList q t).Nodup := Finset.sort_nodup _ _
      have hnd2 : (List.ofFn u).Nodup := List.nodup_ofFn.mpr hu_mono.injective
      have hperm : (rootList q t).Perm (List.ofFn u) :=
        (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun y => by
          rw [rootList, Finset.mem_sort, hmem_iff]
      have hp1 : (rootList q t).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hp2 : (List.ofFn u).Pairwise (· ≤ ·) :=
        List.pairwise_ofFn.mpr fun i j hij => le_of_lt (hu_mono hij)
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hp1 hp2
    have hcard : (rootFinset q t).card = k := by
      rw [← Finset.length_sort (· ≤ ·), show (rootFinset q t).sort (· ≤ ·) = rootList q t from rfl,
        hlist_eq, List.length_ofFn]
    refine ⟨hcard, fun i => ?_⟩
    have hbr : rootBranch q i.1 t = u i := by
      dsimp [rootBranch]
      rw [hlist_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp : i.1 < (List.ofFn u).length)]
      simp
    rw [hbr]
    exact ⟨hu_Icc i, hu_root i⟩
  refine ⟨δ, hδ_pos, fun t ht => (hlocal t ht).1, fun j hj => ?_⟩
  let ji : Fin k := ⟨j, hj⟩
  have hbr_root : ∀ᶠ s in nhds t₀, eval2R s (rootBranch q j s) q = 0 := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun s hs => ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hs
    exact ((hlocal s ⟨by linarith [hs.2], by linarith [hs.1]⟩).2 ji).2
  have hbr_cont : ContinuousAt (rootBranch q j) t₀ := by
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨ε', hε'p, hε'le, δ', hδ'p, huniq', _, _⟩ :=
      local_unique_root (hr_root ji) (hr_simple ji) (min (η / 2) (ε ji))
        (lt_min (by linarith) (hε_pos ji))
    refine ⟨min δ δ', lt_min hδ_pos hδ'p, fun s hs => ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hs
    have hsδ : s ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith [hs.2, min_le_left δ δ'], by linarith [hs.1, min_le_left δ δ']⟩
    have hsδ' : s ∈ Set.Ioo (t₀ - δ') (t₀ + δ') :=
      ⟨by linarith [hs.2, min_le_right δ δ'], by linarith [hs.1, min_le_right δ δ']⟩
    obtain ⟨y', ⟨hy'Icc, hy'0⟩, _⟩ := huniq' s hsδ'
    have hy'Icc_big : y' ∈ Set.Icc (r ji - ε ji) (r ji + ε ji) := by
      have hε'le2 : ε' ≤ ε ji := le_trans hε'le (min_le_right _ _)
      exact ⟨by linarith [hy'Icc.1], by linarith [hy'Icc.2]⟩
    have hsi : s ∈ Set.Ioo (t₀ - δi ji) (t₀ + δi ji) := by
      have : δ ≤ δi ji := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hδmin_le ji))
      exact ⟨by linarith [hsδ.1], by linarith [hsδ.2]⟩
    have hbr_Icc := ((hlocal s hsδ).2 ji).1
    have hbr_0 := ((hlocal s hsδ).2 ji).2
    have heq : rootBranch q j s = y' :=
      (huniq ji s hsi).unique ⟨hbr_Icc, hbr_0⟩ ⟨hy'Icc_big, hy'0⟩
    rw [Real.dist_eq, heq, ← hr_eq_branch ji]
    have hε'le1 : ε' ≤ η / 2 := le_trans hε'le (min_le_left _ _)
    rw [abs_lt]; constructor <;> linarith [hy'Icc.1, hy'Icc.2]
  have hFy0 : eval2R t₀ (rootBranch q j t₀) q.derivative ≠ 0 := by
    rw [← hr_eq_branch ji]; exact hr_simple ji
  exact hasDerivAt_of_root_branch hbr_cont hbr_root hFy0

lemma locally_const_on_Ioi {f : ℝ → ℕ} {T₀ : ℝ}
    (hloc : ∀ t₀ > T₀, ∃ δ > 0, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), f t = f t₀)
    {t₁ t₂ : ℝ} (ht₁ : T₀ < t₁) (ht₂ : T₀ < t₂) : f t₁ = f t₂ := by
  let A : Set ℝ := {t | T₀ < t ∧ f t = f t₁}
  let B : Set ℝ := {t | T₀ < t ∧ f t ≠ f t₁}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδp, hδ⟩ := hloc t ht.1
    rw [Metric.mem_nhds_iff]
    refine ⟨min δ (t - T₀), lt_min hδp (by linarith [ht.1]), fun s hs => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    refine ⟨by linarith [hs.2, min_le_right δ (t - T₀)], ?_⟩
    rw [hδ s ⟨by linarith [hs.2, min_le_left δ (t - T₀)],
      by linarith [hs.1, min_le_left δ (t - T₀)]⟩, ht.2]
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδp, hδ⟩ := hloc t ht.1
    rw [Metric.mem_nhds_iff]
    refine ⟨min δ (t - T₀), lt_min hδp (by linarith [ht.1]), fun s hs => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    refine ⟨by linarith [hs.2, min_le_right δ (t - T₀)], ?_⟩
    rw [hδ s ⟨by linarith [hs.2, min_le_left δ (t - T₀)],
      by linarith [hs.1, min_le_left δ (t - T₀)]⟩]
    exact ht.2
  by_contra hne
  have hcov : Set.Ioi T₀ ⊆ A ∪ B := fun t ht => by
    by_cases h : f t = f t₁
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have h1 : (Set.Ioi T₀ ∩ A).Nonempty := ⟨t₁, ht₁, ht₁, rfl⟩
  have h2 : (Set.Ioi T₀ ∩ B).Nonempty := ⟨t₂, ht₂, ht₂, Ne.symm hne⟩
  obtain ⟨x, _, hxA, hxB⟩ := isPreconnected_Ioi A B hAopen hBopen hcov h1 h2
  exact hxB.2 hxA.2

noncomputable def derivNum (q : P2) : ℕ → P2
  | 0 => X
  | m + 1 =>
    (derivX (derivNum q m) * q.derivative - (derivNum q m).derivative * derivX q) * q.derivative -
      C (C (2 * m : ℚ)) * derivNum q m *
        (derivX q.derivative * q.derivative - q.derivative.derivative * derivX q)

lemma iteratedDeriv_rootBranch {q : P2} {T₀ : ℝ} {y : ℝ → ℝ}
    (hsimple : ∀ t > T₀, eval2R t (y t) q.derivative ≠ 0)
    (hderiv : ∀ t > T₀, HasDerivAt y
      (- eval2R t (y t) (derivX q) / eval2R t (y t) q.derivative) t) :
    ∀ m : ℕ, ∀ t > T₀,
      iteratedDeriv m y t =
        eval2R t (y t) (derivNum q m) / (eval2R t (y t) q.derivative) ^ (2 * m) ∧
      HasDerivAt (iteratedDeriv m y)
        (eval2R t (y t) (derivNum q (m + 1)) / (eval2R t (y t) q.derivative) ^ (2 * (m + 1))) t := by
  intro m
  induction m with
  | zero =>
    intro t ht
    have hval : iteratedDeriv 0 y t =
        eval2R t (y t) (derivNum q 0) / (eval2R t (y t) q.derivative) ^ (2 * 0) := by
      simp [derivNum, eval2R_X]
    refine ⟨hval, ?_⟩
    have hd0 : iteratedDeriv 0 y = y := rfl
    rw [hd0]
    refine (hderiv t ht).congr_deriv ?_
    have hv : eval2R t (y t) q.derivative ≠ 0 := hsimple t ht
    simp only [derivNum, derivX, Polynomial.sum_X_index, Polynomial.derivative_one,
      Polynomial.derivative_X, one_mul, zero_mul, zero_sub,
      Nat.cast_zero, mul_zero, map_zero, sub_zero, map_neg, map_mul]
    field_simp [hv]
  | succ m ih =>
    intro t ht
    have hval : iteratedDeriv (m + 1) y t =
        eval2R t (y t) (derivNum q (m + 1)) / (eval2R t (y t) q.derivative) ^ (2 * (m + 1)) := by
      rw [iteratedDeriv_succ]
      exact (ih t ht).2.deriv
    refine ⟨hval, ?_⟩
    -- On the open set Ioi T₀, iteratedDeriv (m+1) y agrees with g(s) = N_{m+1}(s, y s) / v(s)^(2*(m+1))
    let g : ℝ → ℝ := fun s =>
      eval2R s (y s) (derivNum q (m + 1)) / (eval2R s (y s) q.derivative) ^ (2 * (m + 1))
    have heq : iteratedDeriv (m + 1) y =ᶠ[nhds t] g := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [iteratedDeriv_succ]
      exact (ih s hs).2.deriv
    rw [heq.hasDerivAt_iff]
    let k := m + 1
    let N := derivNum q k
    let v : ℝ → ℝ := fun s => eval2R s (y s) q.derivative
    let y' : ℝ := - eval2R t (y t) (derivX q) / v t
    have hy' : HasDerivAt y y' t := hderiv t ht
    have hvne : v t ≠ 0 := hsimple t ht
    have hu : HasDerivAt (fun s => eval2R s (y s) N)
        (eval2R t (y t) (derivX N) + eval2R t (y t) N.derivative * y') t :=
      hasDerivAt_eval2R N hy'
    have hv : HasDerivAt v
        (eval2R t (y t) (derivX q.derivative) + eval2R t (y t) q.derivative.derivative * y') t :=
      hasDerivAt_eval2R q.derivative hy'
    have hvpow : HasDerivAt (fun s => (v s) ^ (2 * k))
        (↑(2 * k) * (v t) ^ (2 * k - 1) *
          (eval2R t (y t) (derivX q.derivative) + eval2R t (y t) q.derivative.derivative * y')) t :=
      hv.pow (2 * k)
    have hdiv := hu.div hvpow (pow_ne_zero (2 * k) hvne)
    have hg : g = (fun s => eval2R s (y s) N) / (fun s => (v s) ^ (2 * k)) := rfl
    rw [hg]
    refine hdiv.congr_deriv ?_
    change _ = eval2R t (y t) (derivNum q (k + 1)) / (v t) ^ (2 * (k + 1))
    simp only [derivNum, map_sub, map_mul, eval2R_C, evalX, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, eq_ratCast, Rat.cast_ofNat, Rat.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [y', N, v]
    set V : ℝ := eval2R t (y t) q.derivative
    have hVne : V ≠ 0 := hvne
    have hpow_split : V ^ (2 * k) = V ^ (2 * k - 1) * V := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    have hpow_next : V ^ (2 * (k + 1)) = V ^ (2 * k - 1) * V ^ 3 := by
      conv_lhs => rw [show 2 * (k + 1) = (2 * k - 1) + 3 by omega, pow_add]
    rw [hpow_split, hpow_next]
    have hpow1_ne : V ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ hVne
    field_simp [hVne, hpow1_ne]
    ring

/-! ### Section 5: Interpolation, MVT decay, iterated Rolle, and single-factor bound -/

lemma prod_linear_coeff {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]
    (A : Finset ι) (c d : ι → F) :
    (∀ k > A.card, (∏ j ∈ A, (C (c j) * (X - C (d j)))).coeff k = 0) ∧
    (∏ j ∈ A, (C (c j) * (X - C (d j)))).coeff A.card = ∏ j ∈ A, c j := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk => ?_, by simp⟩
    simp only [Finset.card_empty] at hk
    simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    set P := ∏ j ∈ s, (C (c j) * (X - C (d j)))
    have hcoeff : ∀ k, (C (c a) * (X - C (d a)) * P).coeff k =
        if k = 0 then -(c a * d a * P.coeff 0)
        else c a * P.coeff (k - 1) - c a * d a * P.coeff k := by
      intro k
      have h1 : C (c a) * (X - C (d a)) * P = C (c a) * (X * P) - C (c a * d a) * P := by
        rw [map_mul]; ring
      rw [h1, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hcoeff k]
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      rw [ih.1 (k - 1) (by omega), ih.1 k (by omega)]
      ring
    · rw [hcoeff (s.card + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih.2, ih.1 (s.card + 1) (by omega)]
      ring

noncomputable def myInterp {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]
    (S : Finset ι) (v z : ι → F) : Polynomial F :=
  ∑ i ∈ S, C (z i) * ∏ j ∈ S.erase i, (C ((v i - v j)⁻¹) * (X - C (v j)))

lemma eval_myInterp {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]
    {S : Finset ι} {v z : ι → F} (hv : Set.InjOn v S) {i : ι} (hi : i ∈ S) :
    (myInterp S v z).eval (v i) = z i := by
  simp only [myInterp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Finset.sum_eq_single i]
  · have hprod : ∏ j ∈ S.erase i, (v i - v j)⁻¹ * (v i - v j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
      have hsub : v i - v j ≠ 0 := sub_ne_zero.mpr (fun h => hjne (hv hjS hi h.symm))
      exact inv_mul_cancel₀ hsub
    rw [hprod, mul_one]
  · intro k hk hki
    have hi_mem : i ∈ S.erase k := Finset.mem_erase.mpr ⟨Ne.symm hki, hi⟩
    have hprod : ∏ j ∈ S.erase k, (v k - v j)⁻¹ * (v i - v j) = 0 :=
      Finset.prod_eq_zero hi_mem (by simp)
    rw [hprod, mul_zero]
  · intro h; exact absurd hi h

lemma coeff_myInterp_ge {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]
    (S : Finset ι) (v z : ι → F) {k : ℕ} (hk : S.card ≤ k) :
    (myInterp S v z).coeff k = 0 := by
  simp only [myInterp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hcard : (S.erase i).card < k := by
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [(prod_linear_coeff (S.erase i) (fun j => (v i - v j)⁻¹) v).1 k hcard, mul_zero]

lemma coeff_myInterp_top {r : ℕ} (v z : Fin (r + 1) → ℝ) :
    (myInterp Finset.univ v z).coeff r =
      ∑ i : Fin (r + 1), z i * ∏ j ∈ Finset.univ.erase i, (v i - v j)⁻¹ := by
  simp only [myInterp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hcard : (Finset.univ.erase i).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have h := (prod_linear_coeff (Finset.univ.erase i) (fun j => (v i - v j)⁻¹) v).2
  rw [hcard] at h
  rw [h]

lemma poly_of_iteratedDeriv_eq_zero {T₀ : ℝ} :
    ∀ (m : ℕ) (f : ℝ → ℝ),
      (∀ k < m, ∀ t > T₀, DifferentiableAt ℝ (iteratedDeriv k f) t) →
      (∀ t > T₀, iteratedDeriv m f t = 0) →
      ∃ g : Polynomial ℝ, (∀ k ≥ m, g.coeff k = 0) ∧ ∀ t > T₀, f t = g.eval t := by
  intro m
  induction m with
  | zero =>
    intro f _ hf0
    refine ⟨0, fun k _ => by simp, fun t ht => ?_⟩
    simpa using hf0 t ht
  | succ m ih =>
    intro f hdiff hf0
    have hdiff' : ∀ k < m, ∀ t > T₀, DifferentiableAt ℝ (iteratedDeriv k (deriv f)) t := by
      intro k hk t ht
      rw [← iteratedDeriv_succ']
      exact hdiff (k + 1) (by omega) t ht
    have hf0' : ∀ t > T₀, iteratedDeriv m (deriv f) t = 0 := by
      intro t ht
      rw [← iteratedDeriv_succ']
      exact hf0 t ht
    obtain ⟨g', hg'deg, hg'eq⟩ := ih (deriv f) hdiff' hf0'
    let G : Polynomial ℝ :=
      ∑ i ∈ Finset.range m, Polynomial.monomial (i + 1) (g'.coeff i / (i + 1 : ℝ))
    have hG_coeff : ∀ k, G.coeff k = if k = 0 then 0 else
        if k - 1 < m then g'.coeff (k - 1) / (k : ℝ) else 0 := by
      intro k
      simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have : ∑ x ∈ Finset.range m, (if x + 1 = n + 1 then g'.coeff x / (↑x + 1) else 0) =
            ∑ x ∈ Finset.range m, (if x = n then g'.coeff x / (↑x + 1) else 0) := by
          apply Finset.sum_congr rfl; intro x _
          simp
        rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_range]
        split_ifs with h
        · push_cast; rfl
        · rfl
    have hG_deriv : G.derivative = g' := by
      ext k
      rw [Polynomial.coeff_derivative, hG_coeff (k + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hk
      · have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hne]; push_cast; ring
      · push Not at hk
        rw [hg'deg k hk, zero_mul]
    have hconst : ∀ t > T₀, f t - G.eval t = f (T₀ + 1) - G.eval (T₀ + 1) := by
      let h : ℝ → ℝ := fun s => f s - G.eval s
      have hh_deriv : ∀ x > T₀, HasDerivAt h 0 x := fun x hx => by
        have hd1 : HasDerivAt f (deriv f x) x := (hdiff 0 (by omega) x hx).hasDerivAt
        have hd2 : HasDerivAt (fun s => G.eval s) (G.derivative.eval x) x := G.hasDerivAt x
        refine (hd1.sub hd2).congr_deriv ?_
        rw [hg'eq x hx, hG_deriv, sub_self]
      intro t ht
      change h t = h (T₀ + 1)
      rcases lt_trichotomy t (T₀ + 1) with hlt | heq | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hlt
          (fun x hx => (hh_deriv x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => hh_deriv x (lt_trans ht hx.1))
        have hne : (T₀ + 1) - t ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        linarith
      · rw [heq]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hgt
          (fun x hx => (hh_deriv x (lt_of_lt_of_le (lt_add_one T₀) hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => hh_deriv x (lt_trans (lt_add_one T₀) hx.1))
        have hne : t - (T₀ + 1) ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        linarith
    let c : ℝ := f (T₀ + 1) - G.eval (T₀ + 1)
    refine ⟨G + C c, fun k hk => ?_, fun t ht => ?_⟩
    · rw [Polynomial.coeff_add, hG_coeff k, Polynomial.coeff_C]
      have hk0 : k ≠ 0 := by omega
      have hkm : ¬ k - 1 < m := by omega
      simp [hk0, hkm]
    · simp only [Polynomial.eval_add, Polynomial.eval_C, c]
      linarith [hconst t ht]

lemma branch_caseA {q : P2} (hq : Irreducible q) (hd : 2 ≤ q.natDegree)
    {T₀ : ℝ} {y : ℝ → ℝ} {m : ℕ}
    (hroot : ∀ t > T₀, eval2R t (y t) q = 0)
    (hdiff : ∀ k < m, ∀ t > T₀, DifferentiableAt ℝ (iteratedDeriv k y) t)
    (hzero : ∀ t > T₀, iteratedDeriv m y t = 0)
    {S : Finset ℕ} (hS : ∀ t ∈ S, T₀ < (t : ℝ) ∧ ∃ z : ℤ, y (t : ℝ) = (z : ℝ)) :
    S.card < m := by
  by_contra hge
  push Not at hge
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hge
  have hS' : ∀ t ∈ S', T₀ < (t : ℝ) ∧ ∃ z : ℤ, y (t : ℝ) = (z : ℝ) :=
    fun t ht => hS t (hS'sub ht)
  choose z hz using fun t (ht : t ∈ S') => (hS' t ht).2
  classical
  let zf : ℕ → ℚ := fun t => if ht : t ∈ S' then (z t ht : ℚ) else 0
  let gQ : Polynomial ℚ := myInterp S' (fun t : ℕ => (t : ℚ)) zf
  obtain ⟨g, hg_deg, hg_eq⟩ := poly_of_iteratedDeriv_eq_zero m y hdiff hzero
  have hdiff_zero : g - gQ.map (algebraMap ℚ ℝ) = 0 := by
    by_contra hne
    let D := g - gQ.map (algebraMap ℚ ℝ)
    have hD_deg : ∀ k ≥ m, D.coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, hg_deg k hk,
        coeff_myInterp_ge S' _ _ (by omega : S'.card ≤ k), map_zero, sub_self]
    have hD_natdeg : D.natDegree < m := by
      by_contra hlt
      push Not at hlt
      have hlc : D.coeff D.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      exact hlc (hD_deg D.natDegree hlt)
    have hroots : S'.image (Nat.cast : ℕ → ℝ) ⊆ D.roots.toFinset := by
      intro x hx
      obtain ⟨t, htS', rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, ← hg_eq (t : ℝ) (hS' t htS').1, hz t htS']
      have hev : (gQ.map (algebraMap ℚ ℝ)).eval (t : ℝ) = ((gQ.eval (t : ℚ) : ℚ) : ℝ) := by
        rw [← evalX_eq_eval_map]
        have hcomp : (evalX (t : ℝ)) = (algebraMap ℚ ℝ).comp (Polynomial.evalRingHom (t : ℚ)) := by
          apply Polynomial.ringHom_ext
          · intro a; simp [evalX]
          · simp [evalX]
        exact RingHom.congr_fun hcomp gQ
      rw [hev]
      have hint : gQ.eval (t : ℚ) = zf t :=
        eval_myInterp (fun a _ b _ hab => Nat.cast_injective hab) htS'
      rw [hint]
      simp [zf, htS']
    have hcard_le : m ≤ D.natDegree := by
      calc m = S'.card := hS'card.symm
        _ = (S'.image (Nat.cast : ℕ → ℝ)).card :=
            (Finset.card_image_of_injective S' Nat.cast_injective).symm
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ D.roots.card := Multiset.toFinset_card_le _
        _ ≤ D.natDegree := Polynomial.card_roots' D
    omega
  have hg_eq_Q : g = gQ.map (algebraMap ℚ ℝ) := sub_eq_zero.mp hdiff_zero
  let p : Polynomial ℚ := q.eval gQ
  have hp_zero : p = 0 := by
    by_contra hpne
    obtain ⟨T₁, hT₁⟩ := exists_nonzero_gt p hpne
    let t : ℝ := max T₀ T₁ + 1
    have ht0 : T₀ < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have ht1 : T₁ < t := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hp_t : evalX t p = 0 := by
      have heval : evalX t (q.eval gQ) = eval2R t (evalX t gQ) q := by
        change evalX t (q.eval₂ (RingHom.id _) gQ) = _
        rw [Polynomial.hom_eval₂]
        simp [eval2R_apply, evalY, Polynomial.eval_map]
      rw [show p = q.eval gQ from rfl, heval, evalX_eq_eval_map, ← hg_eq_Q, ← hg_eq t ht0]
      exact hroot t ht0
    exact hT₁ t ht1 hp_t
  have hdvd : (X - C gQ) ∣ q := Polynomial.dvd_iff_isRoot.mpr hp_zero
  rcases hdvd with ⟨w, hw⟩
  rcases hq.isUnit_or_isUnit hw with hu1 | hu2
  · rw [Polynomial.isUnit_iff] at hu1
    rcases hu1 with ⟨s, _, hs⟩
    have hdeg1 : (X - C gQ).natDegree = 1 := Polynomial.natDegree_X_sub_C gQ
    rw [← hs, Polynomial.natDegree_C] at hdeg1
    omega
  · rw [Polynomial.isUnit_iff] at hu2
    rcases hu2 with ⟨s, _, rfl⟩
    have hle : q.natDegree ≤ (X - C gQ).natDegree + (C s).natDegree := by
      rw [hw]; exact Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C] at hle
    omega

lemma const_sign_on_Ioi {T : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi T)) (hne : ∀ t > T, f t ≠ 0) :
    (∀ t > T, 0 < f t) ∨ (∀ t > T, f t < 0) := by
  rcases lt_or_gt_of_ne (hne (T + 1) (lt_add_one T)) with hneg | hpos
  · right
    intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with h | h
    · exact h
    · exfalso
      have hsub : Set.uIcc (T + 1) t ⊆ Set.Ioi T := by
        intro x hx
        have h1 : min (T + 1) t ≤ x := hx.1
        exact lt_of_lt_of_le (lt_min (lt_add_one T) ht) h1
      have hivt := intermediate_value_uIcc (hcont.mono hsub)
      have h0mem : (0 : ℝ) ∈ Set.uIcc (f (T + 1)) (f t) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨le_of_lt hneg, le_of_lt h⟩
      obtain ⟨c, hc, hfc⟩ := hivt h0mem
      exact hne c (hsub hc) hfc
  · left
    intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with h | h
    · exfalso
      have hsub : Set.uIcc t (T + 1) ⊆ Set.Ioi T := by
        intro x hx
        have h1 : min t (T + 1) ≤ x := hx.1
        exact lt_of_lt_of_le (lt_min ht (lt_add_one T)) h1
      have hivt := intermediate_value_uIcc (hcont.mono hsub)
      have h0mem : (0 : ℝ) ∈ Set.uIcc (f t) (f (T + 1)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨le_of_lt h, le_of_lt hpos⟩
      obtain ⟨c, hc, hfc⟩ := hivt h0mem
      exact hne c (hsub hc) hfc
    · exact h

lemma abs_mono_or_anti_of_const_sign {T : ℝ} {f : ℝ → ℝ}
    (hdiff : ∀ t > T, DifferentiableAt ℝ f t)
    (hf_sign : (∀ t > T, 0 < f t) ∨ (∀ t > T, f t < 0))
    (hf'_sign : (∀ t > T, 0 < deriv f t) ∨ (∀ t > T, deriv f t < 0)) :
    MonotoneOn (fun t => |f t|) (Set.Ioi T) ∨ AntitoneOn (fun t => |f t|) (Set.Ioi T) := by
  have hcont : ContinuousOn f (Set.Ioi T) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ f (interior (Set.Ioi T)) :=
    fun t ht => (hdiff t (interior_subset ht)).differentiableWithinAt
  rcases hf_sign with hpos | hneg
  · rcases hf'_sign with hdpos | hdneg
    · left
      have hm : MonotoneOn f (Set.Ioi T) :=
        monotoneOn_of_deriv_nonneg (convex_Ioi T) hcont hdiffOn
          (fun t ht => le_of_lt (hdpos t (interior_subset ht)))
      intro a ha b hb hab
      dsimp only
      rw [abs_of_pos (hpos a ha), abs_of_pos (hpos b hb)]
      exact hm ha hb hab
    · right
      have ha' : AntitoneOn f (Set.Ioi T) :=
        antitoneOn_of_deriv_nonpos (convex_Ioi T) hcont hdiffOn
          (fun t ht => le_of_lt (hdneg t (interior_subset ht)))
      intro a ha b hb hab
      dsimp only
      rw [abs_of_pos (hpos a ha), abs_of_pos (hpos b hb)]
      exact ha' ha hb hab
  · rcases hf'_sign with hdpos | hdneg
    · right
      have hm : MonotoneOn f (Set.Ioi T) :=
        monotoneOn_of_deriv_nonneg (convex_Ioi T) hcont hdiffOn
          (fun t ht => le_of_lt (hdpos t (interior_subset ht)))
      intro a ha b hb hab
      dsimp only
      rw [abs_of_neg (hneg a ha), abs_of_neg (hneg b hb)]
      linarith [hm ha hb hab]
    · left
      have ha' : AntitoneOn f (Set.Ioi T) :=
        antitoneOn_of_deriv_nonpos (convex_Ioi T) hcont hdiffOn
          (fun t ht => le_of_lt (hdneg t (interior_subset ht)))
      intro a ha b hb hab
      dsimp only
      rw [abs_of_neg (hneg a ha), abs_of_neg (hneg b hb)]
      linarith [ha' ha hb hab]

lemma mvt_decay_step {T C : ℝ} {a : ℤ} {f : ℝ → ℝ}
    (hT : 0 < T) (hC : 0 < C)
    (hdiff : ∀ t > T, DifferentiableAt ℝ f t)
    (hbd : ∀ t > T, |f t| ≤ C * t ^ a)
    (hmono : MonotoneOn (fun t => |deriv f t|) (Set.Ioi T) ∨
             AntitoneOn (fun t => |deriv f t|) (Set.Ioi T)) :
    ∃ C' > 0, ∀ t > 2 * T, |deriv f t| ≤ C' * t ^ (a - 1) := by
  rcases hmono with hm | ha
  · refine ⟨C * ((2 : ℝ) ^ a + 1), by positivity, fun t ht => ?_⟩
    have htT : T < t := by linarith
    have htpos : 0 < t := by linarith
    have hcont : ContinuousOn f (Set.Icc t (2 * t)) := fun x hx =>
      (hdiff x (lt_of_lt_of_le htT hx.1)).continuousAt.continuousWithinAt
    have hdiffIoo : DifferentiableOn ℝ f (Set.Ioo t (2 * t)) := fun x hx =>
      (hdiff x (lt_trans htT hx.1)).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : t < 2 * t) hcont hdiffIoo
    have hcT : T < c := lt_trans htT hc.1
    have hle_c : |deriv f t| ≤ |deriv f c| := hm htT hcT (le_of_lt hc.1)
    have hsub : 2 * t - t = t := by ring
    rw [hslope, hsub, abs_div, abs_of_pos htpos] at hle_c
    have hnum : |f (2 * t) - f t| ≤ C * ((2 : ℝ) ^ a + 1) * t ^ a := by
      have h1 : |f (2 * t)| ≤ C * (2 * t) ^ a := hbd (2 * t) (by linarith)
      have h2 : |f t| ≤ C * t ^ a := hbd t htT
      have hpow : (2 * t) ^ a = (2 : ℝ) ^ a * t ^ a := mul_zpow 2 t a
      calc |f (2 * t) - f t| ≤ |f (2 * t)| + |f t| := abs_sub _ _
        _ ≤ C * (2 * t) ^ a + C * t ^ a := add_le_add h1 h2
        _ = C * ((2 : ℝ) ^ a + 1) * t ^ a := by rw [hpow]; ring
    have hdiv : |f (2 * t) - f t| / t ≤ C * ((2 : ℝ) ^ a + 1) * t ^ (a - 1) := by
      rw [zpow_sub_one₀ (ne_of_gt htpos), ← div_eq_mul_inv, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (le_of_lt htpos)
    exact le_trans hle_c hdiv
  · refine ⟨2 * C * (1 + (2 : ℝ) ^ (-a)), by positivity, fun t ht => ?_⟩
    have htT : T < t := by linarith
    have ht2T : T < t / 2 := by linarith
    have htpos : 0 < t := by linarith
    have hcont : ContinuousOn f (Set.Icc (t / 2) t) := fun x hx =>
      (hdiff x (lt_of_lt_of_le ht2T hx.1)).continuousAt.continuousWithinAt
    have hdiffIoo : DifferentiableOn ℝ f (Set.Ioo (t / 2) t) := fun x hx =>
      (hdiff x (lt_trans ht2T hx.1)).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : t / 2 < t) hcont hdiffIoo
    have hcT : T < c := lt_trans ht2T hc.1
    have hle_c : |deriv f t| ≤ |deriv f c| := ha hcT htT (le_of_lt hc.2)
    have hsub : t - t / 2 = t / 2 := by ring
    rw [hslope, hsub, abs_div, abs_of_pos (by linarith : 0 < t / 2)] at hle_c
    have hnum : |f t - f (t / 2)| ≤ C * (1 + (2 : ℝ) ^ (-a)) * t ^ a := by
      have h1 : |f t| ≤ C * t ^ a := hbd t htT
      have h2 : |f (t / 2)| ≤ C * (t / 2) ^ a := hbd (t / 2) ht2T
      have hpow : (t / 2) ^ a = (2 : ℝ) ^ (-a) * t ^ a := by
        rw [div_eq_mul_inv, mul_zpow, inv_zpow, zpow_neg, mul_comm]
      calc |f t - f (t / 2)| ≤ |f t| + |f (t / 2)| := abs_sub _ _
        _ ≤ C * t ^ a + C * (t / 2) ^ a := add_le_add h1 h2
        _ = C * (1 + (2 : ℝ) ^ (-a)) * t ^ a := by rw [hpow]; ring
    have hdiv : |f t - f (t / 2)| / (t / 2) ≤ 2 * C * (1 + (2 : ℝ) ^ (-a)) * t ^ (a - 1) := by
      rw [div_div_eq_mul_div, mul_comm, zpow_sub_one₀ (ne_of_gt htpos), ← div_eq_mul_inv]
      have : 2 * |f t - f (t / 2)| ≤ 2 * (C * (1 + (2 : ℝ) ^ (-a)) * t ^ a) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
      calc 2 * |f t - f (t / 2)| / t
          ≤ 2 * (C * (1 + (2 : ℝ) ^ (-a)) * t ^ a) / t :=
            div_le_div_of_nonneg_right this (le_of_lt htpos)
        _ = 2 * C * (1 + (2 : ℝ) ^ (-a)) * (t ^ a / t) := by ring
    exact le_trans hle_c hdiv

lemma iterated_mvt_decay {T C : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hC : 0 < C) :
    ∀ (m : ℕ) (a : ℤ),
      (∀ k ≤ m, ∀ t > T, DifferentiableAt ℝ (iteratedDeriv k f) t) →
      (∀ t > T, |f t| ≤ C * t ^ a) →
      (∀ k, 1 ≤ k → k ≤ m →
        MonotoneOn (fun t => |iteratedDeriv k f t|) (Set.Ioi T) ∨
        AntitoneOn (fun t => |iteratedDeriv k f t|) (Set.Ioi T)) →
      ∃ T' C' : ℝ, T ≤ T' ∧ 0 < C' ∧
        ∀ t > T', |iteratedDeriv m f t| ≤ C' * t ^ (a - (m : ℤ)) := by
  intro m
  induction m with
  | zero =>
    intro a _ hbd _
    refine ⟨T, C, le_refl T, hC, fun t ht => ?_⟩
    simpa using hbd t ht
  | succ m ih =>
    intro a hdiff hbd hmono
    obtain ⟨T1, C1, hT1ge, hC1pos, hbd1⟩ := ih a
      (fun k hk => hdiff k (by omega)) hbd (fun k hk1 hk2 => hmono k hk1 (by omega))
    have hT1pos : 0 < T1 := lt_of_lt_of_le hT hT1ge
    have hsub : Set.Ioi T1 ⊆ Set.Ioi T := Set.Ioi_subset_Ioi hT1ge
    have hmono1 : MonotoneOn (fun t => |deriv (iteratedDeriv m f) t|) (Set.Ioi T1) ∨
        AntitoneOn (fun t => |deriv (iteratedDeriv m f) t|) (Set.Ioi T1) := by
      have hm := hmono (m + 1) (by omega) (le_refl _)
      have heq : (fun t => |deriv (iteratedDeriv m f) t|) =
          (fun t => |iteratedDeriv (m + 1) f t|) := by
        ext t; rw [iteratedDeriv_succ]
      rw [heq]
      rcases hm with h | h
      · exact Or.inl (h.mono hsub)
      · exact Or.inr (h.mono hsub)
    obtain ⟨C2, hC2pos, hbd2⟩ := mvt_decay_step hT1pos hC1pos
      (fun t ht => hdiff m (by omega) t (lt_of_le_of_lt hT1ge ht)) hbd1 hmono1
    refine ⟨2 * T1, C2, by linarith, hC2pos, fun t ht => ?_⟩
    rw [iteratedDeriv_succ]
    have hexp : (a - (m : ℤ)) - 1 = a - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← hexp]
    exact hbd2 t ht

lemma iterated_rolle {T : ℝ} :
    ∀ (k : ℕ) (g : ℝ → ℝ),
      (∀ j < k, ∀ x > T, DifferentiableAt ℝ (iteratedDeriv j g) x) →
      ∀ s : Fin (k + 1) → ℝ, StrictMono s → (∀ i, T < s i) → (∀ i, g (s i) = 0) →
      ∃ ξ ∈ Set.Icc (s 0) (s (Fin.last k)), iteratedDeriv k g ξ = 0 := by
  intro k
  induction k with
  | zero =>
    intro g _ s _ _ hs0
    refine ⟨s 0, ⟨le_refl _, le_refl _⟩, ?_⟩
    simpa using hs0 0
  | succ k ih =>
    intro g hdiff s hs_mono hsT hs0
    have hex : ∀ i : Fin (k + 1), ∃ c ∈ Set.Ioo (s i.castSucc) (s i.succ), deriv g c = 0 := by
      intro i
      have hlt : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn g (Set.Icc (s i.castSucc) (s i.succ)) := fun x hx =>
        (hdiff 0 (by omega) x (lt_of_lt_of_le (hsT _) hx.1)).continuousAt.continuousWithinAt
      exact exists_deriv_eq_zero hlt hcont ((hs0 i.castSucc).trans (hs0 i.succ).symm)
    choose s' hs'_Ioo hs'_zero using hex
    have hs'_mono : StrictMono s' := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      calc s' i < s i.succ := (hs'_Ioo i).2
        _ ≤ s j.castSucc := hs_mono.monotone hle
        _ < s' j := (hs'_Ioo j).1
    have hs'_T : ∀ i : Fin (k + 1), T < s' i := fun i => lt_trans (hsT i.castSucc) (hs'_Ioo i).1
    have hdiff' : ∀ j < k, ∀ x > T, DifferentiableAt ℝ (iteratedDeriv j (deriv g)) x := by
      intro j hj x hx
      rw [← iteratedDeriv_succ']
      exact hdiff (j + 1) (by omega) x hx
    obtain ⟨ξ, hξIcc, hξ0⟩ := ih (deriv g) hdiff' s' hs'_mono hs'_T hs'_zero
    refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
    · exact le_trans (le_of_lt (hs'_Ioo 0).1) hξIcc.1
    · exact le_trans hξIcc.2 (le_of_lt (hs'_Ioo (Fin.last k)).2)
    · rw [iteratedDeriv_succ']
      exact hξ0

lemma iteratedDeriv_eval_poly (p : Polynomial ℝ) :
    ∀ k : ℕ, iteratedDeriv k (fun t => p.eval t) = fun t => (Polynomial.derivative^[k] p).eval t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact ((Polynomial.derivative^[k] p).hasDerivAt x).deriv

lemma coeff_iterate_derivative (p : Polynomial ℝ) :
    ∀ (k n : ℕ), (Polynomial.derivative^[k] p).coeff n =
      ((n + k).descFactorial k : ℝ) * p.coeff (n + k) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (n + 1)]
    have heq : n + 1 + k = n + (k + 1) := by omega
    rw [heq]
    have hdesc : (n + (k + 1)).descFactorial (k + 1) =
        (n + (k + 1)).descFactorial k * (n + 1) := by
      rw [Nat.descFactorial_succ]
      have : n + (k + 1) - k = n + 1 := by omega
      rw [this, mul_comm]
    rw [hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma iteratedDeriv_eval_poly_top {r : ℕ} {p : Polynomial ℝ}
    (hdeg : ∀ k > r, p.coeff k = 0) (x : ℝ) :
    iteratedDeriv r (fun t => p.eval t) x = (r.factorial : ℝ) * p.coeff r := by
  rw [iteratedDeriv_eval_poly]
  have hconst : Polynomial.derivative^[r] p = C ((r.factorial : ℝ) * p.coeff r) := by
    ext n
    rw [coeff_iterate_derivative, Polynomial.coeff_C]
    cases n with
    | zero => simp [Nat.descFactorial_self]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hdeg (n + 1 + r) (by omega), mul_zero]
  dsimp only
  rw [hconst, Polynomial.eval_C]

lemma iteratedDeriv_sub_on_Ioi {T : ℝ} {f g : ℝ → ℝ} :
    ∀ (k : ℕ),
      (∀ j < k, ∀ x > T, DifferentiableAt ℝ (iteratedDeriv j f) x) →
      (∀ j < k, ∀ x > T, DifferentiableAt ℝ (iteratedDeriv j g) x) →
      ∀ x > T, iteratedDeriv k (fun t => f t - g t) x =
        iteratedDeriv k f x - iteratedDeriv k g x := by
  intro k
  induction k with
  | zero => intro _ _ x _; rfl
  | succ k ih =>
    intro hf hg x hx
    have heq : iteratedDeriv k (fun t => f t - g t) =ᶠ[nhds x]
        fun t => iteratedDeriv k f t - iteratedDeriv k g t := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd1 := (hf k (by omega) x hx).hasDerivAt
    have hd2 := (hg k (by omega) x hx).hasDerivAt
    change deriv (iteratedDeriv k f - iteratedDeriv k g) x = _
    rw [(hd1.sub hd2).deriv, iteratedDeriv_succ, iteratedDeriv_succ]

lemma branch_caseB {T₂ C_r : ℝ} {r : ℕ} {y : ℝ → ℝ}
    (hT₂ : 1 ≤ T₂) (hCr : 0 < C_r)
    (hdiff : ∀ k < r, ∀ t > T₂, DifferentiableAt ℝ (iteratedDeriv k y) t)
    (hne : ∀ t > T₂, iteratedDeriv r y t ≠ 0)
    (hdecay : ∀ t > T₂, |iteratedDeriv r y t| ≤ C_r / t) :
    ∀ L : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((Finset.Ico X (X + L)).filter (fun t : ℕ => ∃ z : ℤ, y (t : ℝ) = (z : ℝ))).card ≤ r := by
  intro L
  let X₀ : ℕ := Nat.ceil (max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r)) + 1
  refine ⟨X₀, fun X hX => ?_⟩
  by_contra hgt
  push Not at hgt
  let S := (Finset.Ico X (X + L)).filter (fun t : ℕ => ∃ z : ℤ, y (t : ℝ) = (z : ℝ))
  have hSge : r + 1 ≤ S.card := hgt
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hSge
  let SL := S'.sort (· ≤ ·)
  have hSL_len : SL.length = r + 1 := by rw [Finset.length_sort, hS'card]
  have hSL_strict : SL.Pairwise (· < ·) :=
    ((Finset.pairwise_sort S' (· ≤ ·)).and (Finset.sort_nodup S' (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  let t : Fin (r + 1) → ℕ := fun i => SL[i.1]'(by omega)
  have ht_mono : StrictMono t := fun i j hij =>
    List.pairwise_iff_getElem.mp hSL_strict i.1 j.1 (by omega) (by omega) hij
  have ht_mem : ∀ i : Fin (r + 1), t i ∈ S := fun i =>
    hS'sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  have ht_range : ∀ i : Fin (r + 1), X ≤ t i ∧ t i < X + L := fun i =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem i)).1
  have ht_int : ∀ i : Fin (r + 1), ∃ z : ℤ, y (t i : ℝ) = (z : ℝ) := fun i =>
    (Finset.mem_filter.mp (ht_mem i)).2
  choose z hz using ht_int
  have hX_gt_T₂ : T₂ < (X : ℝ) := by
    have h1 : (X₀ : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
    have h2 : max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r) ≤ (Nat.ceil (max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r)) : ℝ) :=
      Nat.le_ceil _
    have h3 : T₂ ≤ max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r) := le_max_left _ _
    dsimp [X₀] at h1; push_cast at h1; linarith
  have hX_gt_bd : (L : ℝ) ^ (r * (r + 1)) * C_r < (X : ℝ) := by
    have h1 : (X₀ : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
    have h2 : max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r) ≤ (Nat.ceil (max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r)) : ℝ) :=
      Nat.le_ceil _
    have h3 : (L : ℝ) ^ (r * (r + 1)) * C_r ≤ max T₂ ((L : ℝ) ^ (r * (r + 1)) * C_r) := le_max_right _ _
    dsimp [X₀] at h1; push_cast at h1; linarith
  have ht_gt_T₂ : ∀ i : Fin (r + 1), T₂ < (t i : ℝ) := fun i => by
    have : (X : ℝ) ≤ (t i : ℝ) := Nat.cast_le.mpr (ht_range i).1
    linarith
  let H : Polynomial ℝ := myInterp Finset.univ (fun i => (t i : ℝ)) (fun i => (z i : ℝ))
  have hH_eval : ∀ i : Fin (r + 1), H.eval (t i : ℝ) = (z i : ℝ) := fun i =>
    eval_myInterp (fun a _ b _ hab => ht_mono.injective (Nat.cast_injective hab)) (Finset.mem_univ i)
  have hg_diff : ∀ j < r, ∀ x > T₂,
      DifferentiableAt ℝ (iteratedDeriv j (fun s => y s - H.eval s)) x := by
    intro j hj x hx
    have heq : iteratedDeriv j (fun s => y s - H.eval s) =ᶠ[nhds x]
        fun s => iteratedDeriv j y s - iteratedDeriv j (fun u => H.eval u) s := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      exact iteratedDeriv_sub_on_Ioi j (fun k hk => hdiff k (by omega))
        (fun k _ u _ => by rw [iteratedDeriv_eval_poly]; exact (Polynomial.derivative^[k] H).differentiableAt) s hs
    rw [heq.differentiableAt_iff]
    refine (hdiff j hj x hx).sub ?_
    rw [iteratedDeriv_eval_poly]
    exact (Polynomial.derivative^[j] H).differentiableAt
  obtain ⟨ξ, hξIcc, hξ0⟩ := iterated_rolle r (fun s => y s - H.eval s) hg_diff
    (fun i => (t i : ℝ)) (fun i j hij => Nat.cast_lt.mpr (ht_mono hij))
    ht_gt_T₂ (fun i => by rw [hz i, hH_eval i, sub_self])
  have hξ_gt_T₂ : T₂ < ξ := lt_of_lt_of_le (ht_gt_T₂ 0) hξIcc.1
  have hξ_ge_X : (X : ℝ) ≤ ξ := le_trans (Nat.cast_le.mpr (ht_range 0).1) hξIcc.1
  have hξ_pos : 0 < ξ := by linarith
  have hsub_ξ := iteratedDeriv_sub_on_Ioi r hdiff
    (fun k _ u _ => by rw [iteratedDeriv_eval_poly]; exact (Polynomial.derivative^[k] H).differentiableAt)
    ξ hξ_gt_T₂
  have hH_deg : ∀ k > r, H.coeff k = 0 := fun k hk =>
    coeff_myInterp_ge Finset.univ _ _ (by rw [Finset.card_fin]; omega)
  have hy_eq_H : iteratedDeriv r y ξ = (r.factorial : ℝ) * H.coeff r := by
    rw [hsub_ξ] at hξ0
    rw [iteratedDeriv_eval_poly_top hH_deg ξ] at hξ0
    linarith
  -- Clear denominators of H.coeff r using D' = ∏ i, d i
  let d : Fin (r + 1) → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, ((t i : ℤ) - (t j : ℤ))
  let D' : ℤ := ∏ i : Fin (r + 1), d i
  have hd_ne : ∀ i, d i ≠ 0 := by
    intro i
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    intro h0
    exact hji (ht_mono.injective (by omega : t j = t i))
  have hD'_ne : D' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  let N_int : ℤ := ∑ i : Fin (r + 1), z i * ∏ k ∈ Finset.univ.erase i, d k
  have hDN : (D' : ℝ) * H.coeff r = (N_int : ℝ) := by
    rw [coeff_myInterp_top, Finset.mul_sum]
    simp only [N_int, Int.cast_sum, Int.cast_mul, Int.cast_prod]
    apply Finset.sum_congr rfl
    intro i _
    have hD_split : (D' : ℝ) = (d i : ℝ) * ∏ k ∈ Finset.univ.erase i, (d k : ℝ) := by
      dsimp [D']; push_cast
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (d k : ℝ)) (Finset.mem_univ i)]
    have hdi_inv : (d i : ℝ) * ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ))⁻¹ = 1 := by
      have hdi_cast : (d i : ℝ) = ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ)) := by
        dsimp [d]; push_cast; rfl
      rw [hdi_cast, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsub : (t i : ℝ) - (t j : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hji (ht_mono.injective (Nat.cast_injective h.symm)))
      exact mul_inv_cancel₀ hsub
    calc (D' : ℝ) * ((z i : ℝ) * ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ))⁻¹)
        = (z i : ℝ) * (∏ k ∈ Finset.univ.erase i, (d k : ℝ)) *
            ((d i : ℝ) * ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ))⁻¹) := by
          rw [hD_split]; ring
      _ = (z i : ℝ) * ∏ k ∈ Finset.univ.erase i, (d k : ℝ) := by rw [hdi_inv, mul_one]
  have hH_ne : H.coeff r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy_eq_H
    exact hne ξ hξ_gt_T₂ hy_eq_H
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have : (D' : ℝ) * H.coeff r = 0 := by rw [hDN, h0, Int.cast_zero]
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hD'_ne (Int.cast_eq_zero.mp h1)
    · exact hH_ne h2
  have h1_le_N : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    exact_mod_cast this
  have hd_abs : ∀ i, |(d i : ℝ)| ≤ (L : ℝ) ^ r := by
    intro i
    have hcast : (d i : ℝ) = ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ)) := by
      dsimp [d]; push_cast; rfl
    rw [hcast, Finset.abs_prod]
    calc ∏ j ∈ Finset.univ.erase i, |(t i : ℝ) - (t j : ℝ)|
        ≤ ∏ _j ∈ Finset.univ.erase i, (L : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro j _
          have hi1 := (ht_range i).1; have hi2 := (ht_range i).2
          have hj1 := (ht_range j).1; have hj2 := (ht_range j).2
          have h1 : (X : ℝ) ≤ (t i : ℝ) := Nat.cast_le.mpr hi1
          have h2 : (t i : ℝ) < (X : ℝ) + (L : ℝ) := by exact_mod_cast hi2
          have h3 : (X : ℝ) ≤ (t j : ℝ) := Nat.cast_le.mpr hj1
          have h4 : (t j : ℝ) < (X : ℝ) + (L : ℝ) := by exact_mod_cast hj2
          rw [abs_le]; constructor <;> linarith
      _ = (L : ℝ) ^ (Finset.univ.erase i).card := Finset.prod_const _
      _ = (L : ℝ) ^ r := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; rfl
  have hD'_abs : |(D' : ℝ)| ≤ (L : ℝ) ^ (r * (r + 1)) := by
    have hcast : (D' : ℝ) = ∏ i : Fin (r + 1), (d i : ℝ) := by dsimp [D']; push_cast; rfl
    rw [hcast, Finset.abs_prod]
    calc ∏ i : Fin (r + 1), |(d i : ℝ)|
        ≤ ∏ _i : Fin (r + 1), (L : ℝ) ^ r := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hd_abs i)
      _ = ((L : ℝ) ^ r) ^ (r + 1) := by rw [Finset.prod_const, Finset.card_fin]
      _ = (L : ℝ) ^ (r * (r + 1)) := by rw [← pow_mul]
  have hH_abs : |H.coeff r| ≤ C_r / (X : ℝ) := by
    have hfac_ge : (1 : ℝ) ≤ (r.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos r)
    have h1 : |H.coeff r| ≤ |iteratedDeriv r y ξ| := by
      rw [hy_eq_H, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (r.factorial : ℝ))]
      nlinarith [abs_nonneg (H.coeff r)]
    have h2 : |iteratedDeriv r y ξ| ≤ C_r / ξ := hdecay ξ hξ_gt_T₂
    have h3 : C_r / ξ ≤ C_r / (X : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hCr) (by linarith) hξ_ge_X
    exact le_trans h1 (le_trans h2 h3)
  have hN_le : |(N_int : ℝ)| ≤ (L : ℝ) ^ (r * (r + 1)) * (C_r / (X : ℝ)) := by
    rw [← hDN, abs_mul]
    exact mul_le_mul hD'_abs hH_abs (abs_nonneg _) (by positivity)
  have hlt1 : (L : ℝ) ^ (r * (r + 1)) * (C_r / (X : ℝ)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith : (0 : ℝ) < (X : ℝ))]
    exact hX_gt_bd
  linarith

lemma single_factor_bound {q : P2} (hq : Irreducible q) (hd : 2 ≤ q.natDegree) :
    ∃ B : ℕ, ∀ L : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((Finset.Ico X (X + L)).filter
        (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) q = 0)).card ≤ B := by
  have hqne : q ≠ 0 := hq.ne_zero
  obtain ⟨Tc, C, K, hTc1, hCpos, hcauchy⟩ := cauchy_root_bound q hqne
  -- q does not divide q.derivative since char ℚ = 0 and deg q ≥ 2
  have hderiv_ne : q.derivative ≠ 0 := by
    intro h0
    have h1 : (q.derivative).coeff (q.natDegree - 1) = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_derivative] at h1
    have hsub : q.natDegree - 1 + 1 = q.natDegree := by omega
    rw [hsub] at h1
    have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
    have hnat : ((q.natDegree : ℕ) : Polynomial ℚ) ≠ 0 := by
      intro hc
      have : (q.natDegree : ℚ) = 0 := by
        have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hc
        simpa using this
      have : q.natDegree = 0 := Nat.cast_eq_zero.mp this
      omega
    rcases mul_eq_zero.mp h1 with h | h
    · exact hlc h
    · exact hnat (by rw [← hsub, Nat.cast_add, Nat.cast_one]; exact h)
  have hndvd_deriv : ¬ q ∣ q.derivative := by
    intro hdvd
    have hle : q.natDegree ≤ q.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt : q.derivative.natDegree < q.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
    omega
  obtain ⟨R₀, hR₀ne, hR₀⟩ := bezout_P2 hq (by omega) hndvd_deriv
  obtain ⟨TR₀, hTR₀⟩ := exists_nonzero_gt R₀ hR₀ne
  let T₀ : ℝ := max Tc TR₀
  have hT₀1 : 1 ≤ T₀ := le_trans hTc1 (le_max_left _ _)
  have hlc_gt : ∀ t > T₀, evalX t q.leadingCoeff ≠ 0 := fun t ht =>
    (hcauchy t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))).1
  have hbd_gt : ∀ t > T₀, ∀ y : ℝ, eval2R t y q = 0 → |y| ≤ C * t ^ K := fun t ht =>
    (hcauchy t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))).2
  have hsimple_gt : ∀ t > T₀, ∀ y : ℝ, eval2R t y q = 0 → eval2R t y q.derivative ≠ 0 := by
    intro t ht y hqy hdy
    exact hTR₀ t (lt_of_le_of_lt (le_max_right _ _) ht) (hR₀ t y hqy hdy)
  have hloc := fun t₀ (ht₀ : T₀ < t₀) =>
    local_root_branches hT₀1 hlc_gt hbd_gt hsimple_gt ht₀
  let s : ℕ := (rootFinset q (T₀ + 1)).card
  have hcard_const : ∀ t > T₀, (rootFinset q t).card = s := fun t ht =>
    locally_const_on_Ioi (fun t₀ ht₀ => ⟨(hloc t₀ ht₀).choose, (hloc t₀ ht₀).choose_spec.1,
      (hloc t₀ ht₀).choose_spec.2.1⟩) ht (lt_add_one T₀)
  let r : ℕ := K + 1
  -- For each branch j < s, prove bound ≤ r on [X, X + L) for X large
  have hbranch_bound : ∀ j : Fin s, ∀ L : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((Finset.Ico X (X + L)).filter
        (fun t : ℕ => ∃ z : ℤ, rootBranch q j.1 (t : ℝ) = (z : ℝ))).card ≤ r := by
    intro j
    let y : ℝ → ℝ := rootBranch q j.1
    have hy_root : ∀ t > T₀, eval2R t (y t) q = 0 := by
      intro t ht
      have hlen : (rootList q t).length = s := by rw [rootList, Finset.length_sort, hcard_const t ht]
      have hmem : y t ∈ rootList q t := by
        dsimp [y, rootBranch]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.1 < (rootList q t).length)]
        exact List.getElem_mem _
      exact (mem_rootFinset_iff (evalY_ne_zero_of_leadingCoeff (hlc_gt t ht))).mp
        ((Finset.mem_sort (· ≤ ·)).mp hmem)
    have hy_simple : ∀ t > T₀, eval2R t (y t) q.derivative ≠ 0 :=
      fun t ht => hsimple_gt t ht (y t) (hy_root t ht)
    have hy_deriv : ∀ t > T₀, HasDerivAt y
        (- eval2R t (y t) (derivX q) / eval2R t (y t) q.derivative) t := fun t ht => by
      have hj : j.1 < (rootFinset q t).card := by rw [hcard_const t ht]; exact j.2
      exact (hloc t ht).choose_spec.2.2 j.1 hj
    have hy_iter := iteratedDeriv_rootBranch hy_simple hy_deriv
    by_cases hcaseA : ∃ m ≤ r + 1, q ∣ derivNum q m
    · obtain ⟨m, hmle, hqdvd⟩ := hcaseA
      have hm_zero : ∀ t > T₀, iteratedDeriv m y t = 0 := by
        intro t ht
        rw [(hy_iter m t ht).1]
        rcases hqdvd with ⟨w, hw⟩
        rw [hw, map_mul, hy_root t ht, zero_mul, zero_div]
      intro L
      refine ⟨Nat.ceil T₀ + 1, fun X hX => ?_⟩
      let S := (Finset.Ico X (X + L)).filter (fun t : ℕ => ∃ z : ℤ, y (t : ℝ) = (z : ℝ))
      have hS_lt : S.card < m := branch_caseA hq hd hy_root
        (fun k _ t ht => (hy_iter k t ht).2.differentiableAt) hm_zero
        (fun t ht => by
          have hmem := Finset.mem_filter.mp ht
          have htX : X ≤ t := (Finset.mem_Ico.mp hmem.1).1
          have hTlt : T₀ < (t : ℝ) := by
            have h1 : (Nat.ceil T₀ + 1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            have h2 : (X : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr htX
            have h3 : T₀ ≤ (Nat.ceil T₀ : ℝ) := Nat.le_ceil T₀
            linarith
          exact ⟨hTlt, hmem.2⟩)
      change S.card ≤ r
      omega
    · push Not at hcaseA
      -- Case B: for every m ≤ r + 1, ¬ q ∣ derivNum q m
      have hex_Rm : ∀ m : Fin (r + 2), ∃ R : Polynomial ℚ, R ≠ 0 ∧
          ∀ t y' : ℝ, eval2R t y' q = 0 → eval2R t y' (derivNum q m.1) = 0 → evalX t R = 0 :=
        fun m => bezout_P2 hq (by omega) (hcaseA m.1 (by omega))
      choose Rm hRm_ne hRm using hex_Rm
      choose TRm hTRm using fun m : Fin (r + 2) => exists_nonzero_gt (Rm m) (hRm_ne m)
      let Tstar : ℝ := max T₀ (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ TRm)
      have hTstar_ge : T₀ ≤ Tstar := le_max_left _ _
      have hTstar1 : 1 ≤ Tstar := le_trans hT₀1 hTstar_ge
      have hiter_ne : ∀ m ≤ r + 1, ∀ t > Tstar, iteratedDeriv m y t ≠ 0 := by
        intro m hm t ht h0
        have htT₀ : T₀ < t := lt_of_le_of_lt hTstar_ge ht
        rw [(hy_iter m t htT₀).1] at h0
        have hvne : (eval2R t (y t) q.derivative) ^ (2 * m) ≠ 0 :=
          pow_ne_zero _ (hy_simple t htT₀)
        have hnum0 : eval2R t (y t) (derivNum q m) = 0 := (div_eq_zero_iff.mp h0).resolve_right hvne
        let mi : Fin (r + 2) := ⟨m, by omega⟩
        have hTRm_lt : TRm mi < t := lt_of_le_of_lt
          (le_trans (Finset.le_sup' TRm (Finset.mem_univ mi)) (le_max_right _ _)) ht
        exact hTRm mi t hTRm_lt (hRm mi t (y t) (hy_root t htT₀) hnum0)
      have hsign : ∀ m ≤ r + 1,
          (∀ t > Tstar, 0 < iteratedDeriv m y t) ∨ (∀ t > Tstar, iteratedDeriv m y t < 0) := by
        intro m hm
        apply const_sign_on_Ioi
        · intro t ht
          exact (hy_iter m t (lt_of_le_of_lt hTstar_ge ht)).2.differentiableAt.continuousAt.continuousWithinAt
        · exact hiter_ne m hm
      have hmono : ∀ k, 1 ≤ k → k ≤ r →
          MonotoneOn (fun t => |iteratedDeriv k y t|) (Set.Ioi Tstar) ∨
          AntitoneOn (fun t => |iteratedDeriv k y t|) (Set.Ioi Tstar) := by
        intro k _ hkr
        apply abs_mono_or_anti_of_const_sign
        · intro t ht; exact (hy_iter k t (lt_of_le_of_lt hTstar_ge ht)).2.differentiableAt
        · exact hsign k (by omega)
        · have heq : deriv (iteratedDeriv k y) = iteratedDeriv (k + 1) y := by
            ext t; rw [iteratedDeriv_succ]
          rw [heq]
          exact hsign (k + 1) (by omega)
      have hbd_y : ∀ t > Tstar, |y t| ≤ C * t ^ (K : ℤ) := by
        intro t ht
        rw [zpow_natCast]
        exact hbd_gt t (lt_of_le_of_lt hTstar_ge ht) (y t) (hy_root t (lt_of_le_of_lt hTstar_ge ht))
      obtain ⟨T₂, C_r, hT₂ge, hCrpos, hdecay_zpow⟩ :=
        iterated_mvt_decay (by linarith : 0 < Tstar) hCpos r (K : ℤ)
          (fun k _ t ht => (hy_iter k t (lt_of_le_of_lt hTstar_ge ht)).2.differentiableAt)
          hbd_y hmono
      have hT₂1 : 1 ≤ T₂ := le_trans hTstar1 hT₂ge
      have hdecay : ∀ t > T₂, |iteratedDeriv r y t| ≤ C_r / t := by
        intro t ht
        have h1 := hdecay_zpow t ht
        have hexp : (K : ℤ) - (r : ℤ) = -1 := by dsimp [r]; omega
        rw [hexp, zpow_neg_one, ← div_eq_mul_inv] at h1
        exact h1
      exact branch_caseB hT₂1 hCrpos
        (fun k _ t ht => (hy_iter k t (lt_of_le_of_lt (le_trans hTstar_ge hT₂ge) ht)).2.differentiableAt)
        (fun t ht => hiter_ne r (by omega) t (lt_of_le_of_lt hT₂ge ht))
        hdecay
  -- Combine all s branches: B = s * r
  refine ⟨s * r, fun L => ?_⟩
  choose Xj hXj using fun j : Fin s => hbranch_bound j L
  let X₀ : ℕ := max (Nat.ceil T₀ + 1) (Finset.univ.sup Xj)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_gt_T₀ : ∀ t ∈ Finset.Ico X (X + L), T₀ < (t : ℝ) := by
    intro t ht
    have htX : X ≤ t := (Finset.mem_Ico.mp ht).1
    have h1 : (Nat.ceil T₀ + 1 : ℝ) ≤ (X : ℝ) := by
      have : Nat.ceil T₀ + 1 ≤ X := le_trans (le_max_left _ _) hX
      exact_mod_cast this
    have h2 : (X : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr htX
    have h3 : T₀ ≤ (Nat.ceil T₀ : ℝ) := Nat.le_ceil T₀
    linarith
  have hsub : (Finset.Ico X (X + L)).filter
        (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) q = 0) ⊆
      Finset.univ.biUnion (fun j : Fin s =>
        (Finset.Ico X (X + L)).filter (fun t : ℕ => ∃ z : ℤ, rootBranch q j.1 (t : ℝ) = (z : ℝ))) := by
    intro t ht
    obtain ⟨htIco, z, hz⟩ := Finset.mem_filter.mp ht
    have htT₀ : T₀ < (t : ℝ) := hX_gt_T₀ t htIco
    have hz_mem : (z : ℝ) ∈ rootFinset q (t : ℝ) :=
      (mem_rootFinset_iff (evalY_ne_zero_of_leadingCoeff (hlc_gt (t : ℝ) htT₀))).mpr hz
    have hz_list : (z : ℝ) ∈ rootList q (t : ℝ) := (Finset.mem_sort (· ≤ ·)).mpr hz_mem
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hz_list
    have hlen : (rootList q (t : ℝ)).length = s := by
      rw [rootList, Finset.length_sort, hcard_const (t : ℝ) htT₀]
    rw [Finset.mem_biUnion]
    refine ⟨⟨idx, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨htIco, z, ?_⟩⟩
    dsimp [rootBranch]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    exact hget
  calc ((Finset.Ico X (X + L)).filter
          (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) q = 0)).card
      ≤ (Finset.univ.biUnion (fun j : Fin s =>
          (Finset.Ico X (X + L)).filter
            (fun t : ℕ => ∃ z : ℤ, rootBranch q j.1 (t : ℝ) = (z : ℝ)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin s, ((Finset.Ico X (X + L)).filter
          (fun t : ℕ => ∃ z : ℤ, rootBranch q j.1 (t : ℝ) = (z : ℝ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin s, r := Finset.sum_le_sum fun j _ =>
        hXj j X (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) hX)
    _ = s * r := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · rcases hu with ⟨u, hu⟩
    exact ⟨⟨e.symm u, e.symm u.inv, by rw [← map_mul, u.val_inv, map_one],
      by rw [← map_mul, u.inv_val, map_one]⟩, by simp [hu]⟩
  · have hxy : x = e.symm a * e.symm b := by
      have := congrArg e.symm hab
      simpa using this
    rcases hx.isUnit_or_isUnit hxy with h1 | h2
    · left
      rcases h1 with ⟨u, hu⟩
      have hau : a = e u := by rw [← e.apply_symm_apply a, ← hu]
      exact ⟨⟨e u, e u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩, hau.symm⟩
    · right
      rcases h2 with ⟨u, hu⟩
      have hbu : b = e u := by rw [← e.apply_symm_apply b, ← hu]
      exact ⟨⟨e u, e u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩, hbu.symm⟩

end MO504430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504430.main) := by
  open MO504430 in
  rintro ⟨P, hP⟩
  let f : P2 := toPoly2 P
  have hf_ne0 : f ≠ 0 := by
    intro hf0
    have h0 : ((MvPolynomial.eval ![(0 : ℤ), (0 : ℤ)] P : ℤ) : ℝ) = 0 := by
      rw [← eval2R_toPoly2 P 0 0]; simp [f, hf0]
    have h0z : MvPolynomial.eval ![(0 : ℤ), (0 : ℤ)] P = 0 := by exact_mod_cast h0
    exact (hP 0).2 ⟨0, h0z⟩ rfl
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf_ne0
  have hu_ne0 : ∀ t y : ℝ, eval2R t y (u : P2) ≠ 0 := by
    intro t y
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨g, hgu, hCg⟩
    rcases Polynomial.isUnit_iff.mp hgu with ⟨c, hcu, hCc⟩
    rw [← hCg, ← hCc, eval2R_C, evalX_eq_eval_map, Polynomial.map_C, Polynomial.eval_C]
    exact Rat.cast_ne_zero.mpr hcu.ne_zero
  let F_set : Finset P2 := (UniqueFactorizationMonoid.factors f).toFinset
  have hF_irr : ∀ q ∈ F_set, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
  have hF_dvd : ∀ q ∈ F_set, q ∣ f := fun q hq => by
    have hd1 : q ∣ (UniqueFactorizationMonoid.factors f).prod :=
      Multiset.dvd_prod (Multiset.mem_toFinset.mp hq)
    rw [← hu]
    exact dvd_mul_of_dvd_left hd1 _
  have hF_ne0 : ∀ q ∈ F_set, ∀ z : ℤ, eval2R 0 (z : ℝ) q ≠ 0 := by
    intro q hq z hqz
    rcases hF_dvd q hq with ⟨w, hw⟩
    have hf0 : eval2R 0 (z : ℝ) f = 0 := by rw [hw, map_mul, hqz, zero_mul]
    have hP0 : ((MvPolynomial.eval ![(0 : ℤ), z] P : ℤ) : ℝ) = 0 := by
      rw [← eval2R_toPoly2 P 0 z]; simpa [f] using hf0
    have hP0z : MvPolynomial.eval ![(0 : ℤ), z] P = 0 := by exact_mod_cast hP0
    exact (hP 0).2 ⟨z, hP0z⟩ rfl
  have hex_factor_zero : ∀ m z : ℤ, MvPolynomial.eval ![m, z] P = 0 →
      ∃ q ∈ F_set, eval2R (m : ℝ) (z : ℝ) q = 0 := by
    intro m z hmz
    have hf0 : eval2R (m : ℝ) (z : ℝ) f = 0 := by
      rw [show f = toPoly2 P from rfl, eval2R_toPoly2, hmz, Int.cast_zero]
    rw [← hu, map_mul] at hf0
    have hprod0 : eval2R (m : ℝ) (z : ℝ) (UniqueFactorizationMonoid.factors f).prod = 0 :=
      (mul_eq_zero.mp hf0).resolve_right (hu_ne0 m z)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨q, hqmem, hqz⟩ := Multiset.mem_map.mp hprod0
    exact ⟨q, Multiset.mem_toFinset.mpr hqmem, hqz⟩
  classical
  let F0 : Finset P2 := F_set.filter fun q => q.natDegree = 0
  let F1p : Finset P2 := F_set.filter fun q => q.natDegree = 1 ∧ 1 ≤ (q.coeff 1).natDegree
  let F1z : Finset P2 := F_set.filter fun q => q.natDegree = 1 ∧ (q.coeff 1).natDegree = 0
  let Fhi : Finset P2 := F_set.filter fun q => 2 ≤ q.natDegree
  choose T0 hT0 using fun (q : {q // q ∈ F0}) =>
    elim_deg0 (hF_irr q.1 (Finset.mem_filter.mp q.2).1) (Finset.mem_filter.mp q.2).2
  choose T1 hT1 using fun (q : {q // q ∈ F1p}) =>
    elim_deg1_pos (hF_irr q.1 (Finset.mem_filter.mp q.2).1)
      (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2
  choose c hc_ne hc_dvd using fun (q : {q // q ∈ F1z}) =>
    elim_deg1_zero (hF_irr q.1 (Finset.mem_filter.mp q.2).1)
      (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2
      (hF_ne0 q.1 (Finset.mem_filter.mp q.2).1)
  let M_nat : ℕ := ∏ q ∈ F1z.attach, (c q).natAbs
  have hM_pos : 0 < M_nat := Finset.prod_pos fun q _ => Int.natAbs_pos.mpr (hc_ne q)
  let M : ℤ := (M_nat : ℤ)
  have hM_ge1 : 1 ≤ M := by omega
  have hM_ne0 : M ≠ 0 := by omega
  have hMQ_ne0 : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne0
  have hc_dvd_M : ∀ q : {q // q ∈ F1z}, c q ∣ M := by
    intro q
    have h1 : c q ∣ ((c q).natAbs : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
    have h2 : (c q).natAbs ∣ M_nat := Finset.dvd_prod_of_mem _ (Finset.mem_attach F1z q)
    exact dvd_trans h1 (Int.ofNat_dvd.mpr h2)
  let T_nat : ℕ := max 1 (max (F0.attach.sup fun q => (T0 q).toNat)
    (F1p.attach.sup fun q => (T1 q).toNat))
  have hcover_hi : ∀ t : ℕ, T_nat ≤ t →
      ∃ q ∈ Fhi, ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) (scaleY (M : ℚ) hMQ_ne0 q) = 0 := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have hMt_ne0 : M * (t : ℤ) ≠ 0 := mul_ne_zero hM_ne0 (by omega)
    obtain ⟨z, hz⟩ := (hP (M * (t : ℤ))).1 hMt_ne0
    obtain ⟨q, hqF, hqz⟩ := hex_factor_zero (M * (t : ℤ)) z hz
    have hMt_ge_t : (t : ℤ) ≤ M * (t : ℤ) := by nlinarith
    have hnot0 : q ∉ F0 := by
      intro hq0
      have hTle : T0 ⟨q, hq0⟩ ≤ M * (t : ℤ) := by
        have h1 : (T0 ⟨q, hq0⟩).toNat ≤ T_nat :=
          le_trans (Finset.le_sup (f := fun x : {x // x ∈ F0} => (T0 x).toNat)
            (Finset.mem_attach F0 ⟨q, hq0⟩))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have h2 : T0 ⟨q, hq0⟩ ≤ ((T0 ⟨q, hq0⟩).toNat : ℤ) := Int.self_le_toNat _
        omega
      exact hT0 ⟨q, hq0⟩ (M * (t : ℤ)) hTle z hqz
    have hnot1p : q ∉ F1p := by
      intro hq1p
      have hTle : T1 ⟨q, hq1p⟩ ≤ M * (t : ℤ) := by
        have h1 : (T1 ⟨q, hq1p⟩).toNat ≤ T_nat :=
          le_trans (Finset.le_sup (f := fun x : {x // x ∈ F1p} => (T1 x).toNat)
            (Finset.mem_attach F1p ⟨q, hq1p⟩))
            (le_trans (le_max_right _ _) (le_max_right _ _))
        have h2 : T1 ⟨q, hq1p⟩ ≤ ((T1 ⟨q, hq1p⟩).toNat : ℤ) := Int.self_le_toNat _
        omega
      exact hT1 ⟨q, hq1p⟩ (M * (t : ℤ)) hTle z hqz
    have hnot1z : q ∉ F1z := by
      intro hq1z
      exact hc_dvd ⟨q, hq1z⟩ (M * (t : ℤ)) (dvd_mul_of_dvd_left (hc_dvd_M ⟨q, hq1z⟩) _) z hqz
    have hqhi : q ∈ Fhi := by
      rw [Finset.mem_filter]
      refine ⟨hqF, ?_⟩
      by_contra hlt
      push Not at hlt
      have h01 : q.natDegree = 0 ∨ q.natDegree = 1 := by omega
      rcases h01 with h0 | h1
      · exact hnot0 (Finset.mem_filter.mpr ⟨hqF, h0⟩)
      · by_cases ha : (q.coeff 1).natDegree = 0
        · exact hnot1z (Finset.mem_filter.mpr ⟨hqF, h1, ha⟩)
        · exact hnot1p (Finset.mem_filter.mpr ⟨hqF, h1, Nat.pos_of_ne_zero ha⟩)
    refine ⟨q, hqhi, z, ?_⟩
    rw [eval2R_scaleY]
    simpa [Int.cast_mul, Rat.cast_intCast] using hqz
  have hhi_bound : ∀ q : {q // q ∈ Fhi},
      ∃ B : ℕ, ∀ L : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
        ((Finset.Ico X (X + L)).filter
          (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) (scaleY (M : ℚ) hMQ_ne0 q.1) = 0)).card ≤ B := by
    intro q
    have hq_irr : Irreducible (scaleY (M : ℚ) hMQ_ne0 q.1) :=
      irreducible_of_ringEquiv (scaleY (M : ℚ) hMQ_ne0) (hF_irr q.1 (Finset.mem_filter.mp q.2).1)
    have hq_deg : 2 ≤ (scaleY (M : ℚ) hMQ_ne0 q.1).natDegree := by
      have hdeg_eq : (scaleY (M : ℚ) hMQ_ne0 q.1).natDegree = q.1.natDegree := by
        rw [scaleY, Polynomial.mapEquiv_apply]
        exact Polynomial.natDegree_map_eq_of_injective (scaleX (M : ℚ) hMQ_ne0).injective q.1
      rw [hdeg_eq]
      exact (Finset.mem_filter.mp q.2).2
    exact single_factor_bound hq_irr hq_deg
  choose B hB using hhi_bound
  let L : ℕ := 1 + ∑ q ∈ Fhi.attach, B q
  choose Xq hXq using fun q : {q // q ∈ Fhi} => hB q L
  let X : ℕ := max T_nat (Fhi.attach.sup Xq)
  have hsub : Finset.Ico X (X + L) ⊆
      Fhi.attach.biUnion fun q => (Finset.Ico X (X + L)).filter
        (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) (scaleY (M : ℚ) hMQ_ne0 q.1) = 0) := by
    intro t ht
    have htX : T_nat ≤ t := le_trans (le_max_left _ _) (Finset.mem_Ico.mp ht).1
    obtain ⟨q, hqhi, z, hz⟩ := hcover_hi t htX
    rw [Finset.mem_biUnion]
    exact ⟨⟨q, hqhi⟩, Finset.mem_attach Fhi ⟨q, hqhi⟩, Finset.mem_filter.mpr ⟨ht, z, hz⟩⟩
  have hcard : L ≤ ∑ q ∈ Fhi.attach, B q := by
    calc L = (Finset.Ico X (X + L)).card := by rw [Nat.card_Ico]; omega
      _ ≤ (Fhi.attach.biUnion fun q => (Finset.Ico X (X + L)).filter
            (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) (scaleY (M : ℚ) hMQ_ne0 q.1) = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Fhi.attach, ((Finset.Ico X (X + L)).filter
            (fun t : ℕ => ∃ z : ℤ, eval2R (t : ℝ) (z : ℝ) (scaleY (M : ℚ) hMQ_ne0 q.1) = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Fhi.attach, B q := Finset.sum_le_sum fun q _ =>
          hXq q X (le_trans (le_trans (Finset.le_sup (Finset.mem_attach Fhi q)) (le_max_right _ _)) (le_refl X))
  omega




