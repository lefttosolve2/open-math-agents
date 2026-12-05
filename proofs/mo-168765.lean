import OMAStatements.S_mo_168765

/-!
# Classification of antiholomorphic involutions of `ℂℙⁿ` (MO 168765)

Given `A ∈ GL_m(ℂ)` with `conj(A) * A = λ • I` (`λ ≠ 0`), we show:
1. `λ` is real and nonzero, so rescaling `A` by `|λ|^{-1/2}` reduces to `conj(B) * B = ± I`.
2. When `m = 2k + 1` is odd, taking determinants excludes `-I`, leaving only `conj(B) * B = I`.
3. If `conj(B) * B = I`, the fixed-point real subspace `V₊ = {v | conj(B v) = v}` has real
   dimension `m` and any real basis of `V₊` is a complex basis of `ℂᵐ` conjugating `B` to `I`.
4. If `conj(B) * B = -I` and `m = 2(k + 1)`, using a `T`-invariant positive-definite Hermitian
   form `H(u, v) = ⟨u, v⟩ + conj ⟨T u, T v⟩`, induction on `k` yields a complex basis of pairs
   `(vᵢ, -T vᵢ)` conjugating `B` to `stdSympMat (k + 1)`.
5. Finally, `I` and `stdSympMat (k + 1)` are never `PGL`-conjugate because `1 + |c|² > 0`.
-/

namespace OMA.P_mo_168765

open OMA.S_mo_168765

section Helpers

private lemma q11 {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma q21 {m : ℕ} :
    conjMat (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

private lemma q10 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (conjMat A) = A := by
  ext i j
  simp [conjMat]

private lemma q9 {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    conjMat (c • A) = star c • conjMat A := by
  ext i j
  simp [conjMat]

private lemma q8 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (conjMat A).det = star A.det := by
  have h : conjMat A = (starRingEnd ℂ).mapMatrix A := by
    ext i j; rfl
  rw [h, ← RingHom.map_det]
  rfl

private lemma q20 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A.det) :
    conjMat A⁻¹ = (conjMat A)⁻¹ := by
  have h1 : conjMat A⁻¹ * conjMat A = 1 := by
    rw [← q11, Matrix.nonsing_inv_mul A hA, q21]
  have hcA : IsUnit (conjMat A).det := by
    rw [q8]
    exact hA.map (starRingEnd ℂ)
  calc conjMat A⁻¹ = (conjMat A⁻¹ * conjMat A) * (conjMat A)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcA, Matrix.mul_one]
    _ = (conjMat A)⁻¹ := by rw [h1, Matrix.one_mul]

private lemma q19 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    star (A.mulVec v) = (conjMat A).mulVec (star v) := by
  funext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, conjMat, Matrix.map_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma q0 {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ)
    (hQ : Function.Injective Q.mulVecLin) : IsUnit Q.det := by
  have hsurj : Function.Surjective Q.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hQ
  let e := LinearEquiv.ofBijective Q.mulVecLin ⟨hQ, hsurj⟩
  let R : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hQR : Q * R = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 : Q.mulVec (R.mulVec v) = v := by
      have hRv : R.mulVec v = e.symm v := by
        change (Matrix.toLin' R) v = e.symm v
        simp [R]
      rw [hRv]
      exact e.apply_symm_apply v
    change (Q * R).mulVec v = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v
    rw [← Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have q42 : Q.det * R.det = 1 := by rw [← Matrix.det_mul, hQR, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one q42)

private lemma q22 {m : ℕ} :
    conjMat (stdSympMat m) = stdSympMat m := by
  ext i j
  simp only [conjMat, stdSympMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma q25 {m : ℕ} :
    stdSympMat m * stdSympMat m = -1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, stdSympMat, Matrix.of_apply]
  by_cases hi : i.val % 2 = 0
  · have hi1 : i.val + 1 < 2 * m := by omega
    let k0 : Fin (2 * m) := ⟨i.val + 1, hi1⟩
    rw [Finset.sum_eq_single k0]
    · have q28 : k0.val % 2 = 1 := by simp [k0]; omega
      have q31 : i.val % 2 = 0 ∧ k0.val = i.val + 1 := ⟨hi, rfl⟩
      rw [if_pos q31, one_mul]
      by_cases hij : i = j
      · subst hij
        have q24 : ¬ (k0.val % 2 = 0 ∧ i.val = k0.val + 1) := by omega
        have q15 : k0.val % 2 = 1 ∧ k0.val = i.val + 1 := ⟨q28, rfl⟩
        rw [if_neg q24, if_pos q15, if_pos rfl]
      · have q45 : k0.val ≠ j.val + 1 := fun h => hij (Fin.ext (by simp [k0] at h; omega))
        have q24 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by omega
        have q15 : ¬ (k0.val % 2 = 1 ∧ k0.val = j.val + 1) := fun h => q45 h.2
        rw [if_neg q24, if_neg q15, if_neg hij, neg_zero]
    · intro k _ hk
      have q45 : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      have q44 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := fun h => q45 h.2
      have q48 : ¬ (i.val % 2 = 1 ∧ i.val = k.val + 1) := by omega
      rw [if_neg q44, if_neg q48, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · have hi_odd : i.val % 2 = 1 := by omega
    have hi_pos : 0 < i.val := by omega
    let k0 : Fin (2 * m) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have q28 : k0.val % 2 = 0 := by simp [k0]; omega
      have q31 : ¬ (i.val % 2 = 0 ∧ k0.val = i.val + 1) := by omega
      have q24 : i.val % 2 = 1 ∧ i.val = k0.val + 1 := ⟨hi_odd, by simp [k0]; omega⟩
      rw [if_neg q31, if_pos q24]
      by_cases hij : i = j
      · subst hij
        have q15 : k0.val % 2 = 0 ∧ i.val = k0.val + 1 := ⟨q28, by simp [k0]; omega⟩
        rw [if_pos q15, if_pos rfl, mul_one]
      · have q45 : j.val ≠ k0.val + 1 := fun h => hij (Fin.ext (by simp [k0] at h; omega))
        have q15 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := fun h => q45 h.2
        have hcond4 : ¬ (k0.val % 2 = 1 ∧ k0.val = j.val + 1) := by omega
        rw [if_neg q15, if_neg hcond4, if_neg hij, mul_zero, neg_zero]
    · intro k _ hk
      have q45 : i.val ≠ k.val + 1 := fun h => hk (Fin.ext (by simp [k0]; omega))
      have q44 : ¬ (i.val % 2 = 0 ∧ k.val = i.val + 1) := by omega
      have q48 : ¬ (i.val % 2 = 1 ∧ i.val = k.val + 1) := fun h => q45 h.2
      rw [if_neg q44, if_neg q48, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k0) h

/-- If `conj(A) * A = lam • 1` with `A` invertible and `m > 0`, then `lam` is real. -/
private lemma q23 {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : IsUnit A.det) (lam : ℂ) (hsq : conjMat A * A = lam • 1) :
    star lam = lam := by
  have h1 : A * conjMat A = star lam • 1 := by
    have := congr_arg conjMat hsq
    rwa [q11, q10, q9, q21] at this
  have h2 : (lam - star lam) • A = 0 := by
    have hL : A * (conjMat A * A) = lam • A := by rw [hsq, Matrix.mul_smul, Matrix.mul_one]
    have hR : (A * conjMat A) * A = star lam • A := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc] at hR
    rw [sub_smul, ← hL, ← hR, sub_self]
  have h3 : (lam - star lam) • (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
    have := congr_arg (· * A⁻¹) h2
    simpa [Matrix.smul_mul, Matrix.mul_nonsing_inv A hA] using this
  have h4 := congr_fun (congr_fun h3 ⟨0, hm⟩) ⟨0, hm⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h4
  exact (sub_eq_zero.mp h4).symm

/-- Rescaling `A` by a positive real scalar preserves `ProjConjEquiv`. -/
private lemma q1 {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    {r : ℂ} (hr : r ≠ 0) (h : ProjConjEquiv (r • A) B) : ProjConjEquiv A B := by
  rcases h with ⟨P, c, hP, hc, heq⟩
  refine ⟨P, c / r, hP, div_ne_zero hc hr, ?_⟩
  rw [Matrix.mul_smul] at heq
  calc conjMat P * A = r⁻¹ • (r • (conjMat P * A)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    _ = r⁻¹ • (c • (B * P)) := by rw [heq]
    _ = (c / r) • (B * P) := by rw [smul_smul, div_eq_inv_mul]

/-- Any invertible `A` with `conj(A) * A = lam • 1` rescales to `B = r • A` with
`conj(B) * B = 1` or `conj(B) * B = -1`. -/
private lemma q3 {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A.det)
    (lam : ℂ) (hlam : lam ≠ 0) (hsq : conjMat A * A = lam • 1) :
    ∃ (r : ℂ), r ≠ 0 ∧
      (conjMat (r • A) * (r • A) = 1 ∨ conjMat (r • A) * (r • A) = -1) := by
  have hreal : star lam = lam := q23 hm A hA lam hsq
  have him : lam.im = 0 := by
    have := congr_arg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have q36 : lam = (lam.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have q46 : lam.re ≠ 0 := by
    intro h0; apply hlam; rw [q36, h0, Complex.ofReal_zero]
  let s : ℝ := (Real.sqrt |lam.re|)⁻¹
  have hs_pos : 0 < Real.sqrt |lam.re| := Real.sqrt_pos.mpr (abs_pos.mpr q46)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hs_pos))
  refine ⟨(s : ℂ), hs_ne, ?_⟩
  have hmul : conjMat ((s : ℂ) • A) * ((s : ℂ) • A) = ((s ^ 2 * lam.re : ℝ) : ℂ) • 1 := by
    rw [q9, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
    congr 1
    rw [q36]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_re]
    ring
  rw [hmul]
  have q49 : s ^ 2 = |lam.re|⁻¹ := by
    simp only [s, inv_pow, Real.sq_sqrt (abs_nonneg lam.re)]
  rcases lt_or_gt_of_ne q46 with q34 | q27
  · right
    have q52 : s ^ 2 * lam.re = -1 := by
      rw [q49, abs_of_neg q34]
      have : -lam.re ≠ 0 := by linarith
      field_simp [this]
    rw [q52, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · left
    have q52 : s ^ 2 * lam.re = 1 := by
      rw [q49, abs_of_pos q27, inv_mul_cancel₀ (ne_of_gt q27)]
    rw [q52, Complex.ofReal_one, one_smul]

private lemma q4 (c : ℂ) : (star c * c).re = c.re ^ 2 + c.im ^ 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- For odd dimension `2k + 1`, `conj(B) * B = -1` is impossible. -/
private lemma q16 (k : ℕ) (B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ) :
    conjMat B * B ≠ -1 := by
  intro h
  have q42 := congr_arg Matrix.det h
  rw [Matrix.det_mul, q8, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at q42
  have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by simp [pow_succ]
  rw [hpow, mul_one] at q42
  have q54 := congr_arg Complex.re q42
  rw [q4] at q54
  simp only [Complex.neg_re, Complex.one_re] at q54
  nlinarith [sq_nonneg B.det.re, sq_nonneg B.det.im]

end Helpers

section RealStructure

/-- If `conj(B) * B = 1`, then `B` is `PGL`-conjugate to `1`. -/
private lemma q2 {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (hsq : conjMat B * B = 1) : ProjConjEquiv B 1 := by
  let T : (Fin m → ℂ) → (Fin m → ℂ) := fun v => star (B.mulVec v)
  have q13 : ∀ u v, T (u + v) = T u + T v := fun u v => by
    simp only [T, Matrix.mulVec_add, star_add]
  have q6 : ∀ (c : ℂ) v, T (c • v) = star c • T v := fun c v => by
    simp only [T, Matrix.mulVec_smul, star_smul]
  have q26 : ∀ v, T (T v) = v := fun v => by
    dsimp only [T]
    rw [q19, star_star, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
  -- Real subspace of T-fixed vectors
  let Vp : Submodule ℝ (Fin m → ℂ) :=
    { carrier := { v | T v = v }
      add_mem' := fun {u v} hu hv => by rw [Set.mem_setOf_eq, q13, hu, hv]
      zero_mem' := by simp [T]
      smul_mem' := fun r {v} hv => by
        change T ((r : ℂ) • v) = (r : ℂ) • v
        rw [q6, Complex.star_def, Complex.conj_ofReal, hv] }
  -- Equivalence Vp × Vp ≃ₗ[ℝ] (Fin m → ℂ) via (u, w) ↦ u + I • w
  let toFun : (Vp × Vp) → (Fin m → ℂ) := fun p => p.1.1 + Complex.I • p.2.1
  let invFun : (Fin m → ℂ) → (Vp × Vp) := fun v =>
    (⟨((1 / 2 : ℂ) • (v + T v)), by
        change T ((1 / 2 : ℂ) • (v + T v)) = (1 / 2 : ℂ) • (v + T v)
        rw [q6, q13, q26, add_comm]
        congr 1; simp⟩,
     ⟨((-Complex.I / 2 : ℂ) • (v - T v)), by
        change T ((-Complex.I / 2 : ℂ) • (v - T v)) = (-Complex.I / 2 : ℂ) • (v - T v)
        have hsub : v - T v = v + (-1 : ℂ) • T v := by simp [sub_eq_add_neg]
        rw [q6, hsub, q13, q6, q26]
        funext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        have q53 : star (-Complex.I / 2) = Complex.I / 2 := by
          simp [Complex.star_def]
        have hst1 : star (-1 : ℂ) = -1 := by simp
        rw [q53, hst1]
        ring⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    have hTu : T u = u := hu
    have q63 : T w = w := hw
    have q50 : T (u + Complex.I • w) = u - Complex.I • w := by
      rw [q13, q6, hTu, q63]
      funext i; simp [Complex.star_def, sub_eq_add_neg]
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · simp only [invFun, toFun, q50, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp only [invFun, toFun, q50, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      have q65 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-w i) * q65
  have hright : Function.RightInverse invFun toFun := by
    intro v
    funext i
    simp only [invFun, toFun, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have q65 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(v i - T v i) / 2) * q65
  let eR : (Vp × Vp) ≃ₗ[ℝ] (Fin m → ℂ) :=
    { toFun := toFun
      map_add' := fun p q => by
        funext i; simp only [toFun, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r p => by
        funext i; simp only [toFun, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
          Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]; ring
      invFun := invFun
      left_inv := hleft
      right_inv := hright }
  have hfinVp : Module.finrank ℝ Vp = m := by
    have h1 := eR.finrank_eq
    rw [Module.finrank_prod, Module.finrank_pi_fintype] at h1
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    omega
  -- Choose an ℝ-basis of Vp and assemble its columns into Q
  let bVp : Module.Basis (Fin m) ℝ Vp := (Module.finBasis ℝ Vp).reindex (finCongr hfinVp)
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => (bVp j : Fin m → ℂ) i
  -- Show Q is invertible
  have q33 : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let a : Fin m → ℝ := fun j => (c j).re
    let b : Fin m → ℝ := fun j => (c j).im
    let u : Vp := ∑ j : Fin m, a j • bVp j
    let w : Vp := ∑ j : Fin m, b j • bVp j
    have hto : toFun (u, w) = 0 := by
      funext i
      have q62 := congr_fun hc i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
        Pi.zero_apply] at q62
      simp only [toFun, u, w, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, Complex.real_smul, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Pi.zero_apply, ← q62]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcj : c j = (a j : ℂ) + (b j : ℂ) * Complex.I := (Complex.re_add_im (c j)).symm
      rw [hcj]; ring
    have q68 : (u, w) = 0 := eR.injective (by
      change toFun (u, w) = toFun 0
      rw [hto]; simp [toFun])
    have hu0 : u = 0 := congr_arg Prod.fst q68
    have hw0 : w = 0 := congr_arg Prod.snd q68
    have ha0 : ∀ j, a j = 0 := fun j => Fintype.linearIndependent_iff.mp bVp.linearIndependent a hu0 j
    have hb0 : ∀ j, b j = 0 := fun j => Fintype.linearIndependent_iff.mp bVp.linearIndependent b hw0 j
    funext j
    exact Complex.ext (ha0 j) (hb0 j)
  have hQ_det : IsUnit Q.det := q0 Q q33
  -- Check B * Q = conjMat Q
  have q66 : B * Q = conjMat Q := by
    ext i j
    have hTbj : T (bVp j : Fin m → ℂ) = (bVp j : Fin m → ℂ) := (bVp j).2
    have hBj : B.mulVec (bVp j : Fin m → ℂ) = star (bVp j : Fin m → ℂ) := by
      have := congr_arg star hTbj
      simpa [T] using this
    have hBji := congr_fun hBj i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, conjMat] using hBji
  -- Take P = Q⁻¹ and c = 1
  let P : Matrix (Fin m) (Fin m) ℂ := Q⁻¹
  have q32 : IsUnit P.det := by
    have : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Q hQ_det, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  refine ⟨P, 1, q32, one_ne_zero, ?_⟩
  rw [one_smul, Matrix.one_mul]
  have q35 : conjMat P = (conjMat Q)⁻¹ := q20 Q hQ_det
  have q14 : IsUnit (conjMat Q).det := by
    rw [q8]; exact hQ_det.map (starRingEnd ℂ)
  calc conjMat P * B = (conjMat Q)⁻¹ * B := by rw [q35]
    _ = ((conjMat Q)⁻¹ * B) * (Q * P) := by
        rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = ((conjMat Q)⁻¹ * (B * Q)) * P := by simp only [Matrix.mul_assoc]
    _ = ((conjMat Q)⁻¹ * conjMat Q) * P := by rw [q66]
    _ = P := by rw [Matrix.nonsing_inv_mul _ q14, Matrix.one_mul]

end RealStructure

section QuaternionicStructure

/-- Existence of a symplectic `T`-adapted basis on any `2m`-dimensional `T`-invariant subspace `W`
when `T(v) = star (B * v)` satisfies `T² = -id`. -/
private lemma q18 {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hsq : conjMat B * B = -1) :
    ∀ (m : ℕ) (W : Submodule ℂ (Fin N → ℂ)),
      (∀ w ∈ W, star (B.mulVec w) ∈ W) →
      Module.finrank ℂ W = 2 * m →
      ∃ e : Fin (2 * m) → (Fin N → ℂ),
        (∀ i, e i ∈ W) ∧
        LinearIndependent ℂ e ∧
        (∀ i : Fin m, star (B.mulVec (e ⟨2 * i.val, by omega⟩)) = -e ⟨2 * i.val + 1, by omega⟩) ∧
        (∀ i : Fin m, star (B.mulVec (e ⟨2 * i.val + 1, by omega⟩)) = e ⟨2 * i.val, by omega⟩) := by
  let T : (Fin N → ℂ) → (Fin N → ℂ) := fun v => star (B.mulVec v)
  have q13 : ∀ u v, T (u + v) = T u + T v := fun u v => by
    simp only [T, Matrix.mulVec_add, star_add]
  have q6 : ∀ (c : ℂ) v, T (c • v) = star c • T v := fun c v => by
    simp only [T, Matrix.mulVec_smul, star_smul]
  have q47 : ∀ v, T (-v) = -T v := fun v => by
    have := q6 (-1) v; simpa using this
  have q26 : ∀ v, T (T v) = -v := fun v => by
    dsimp only [T]
    rw [q19, star_star, Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec]
  -- T-invariant positive-definite Hermitian form H(u, v) = ⟨u, v⟩ + conj ⟨T u, T v⟩
  let H : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun u v =>
    (∑ a : Fin N, star (u a) * v a) + star (∑ a : Fin N, star (T u a) * T v a)
  have q17 : ∀ u v₁ v₂, H u (v₁ + v₂) = H u v₁ + H u v₂ := fun u v₁ v₂ => by
    simp only [H, q13, Pi.add_apply, mul_add, Finset.sum_add_distrib, star_add]; ring
  have q12 : ∀ u (c : ℂ) v, H u (c • v) = c * H u v := fun u c v => by
    simp only [H, q6, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, star_star]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
  have hH_neg_left : ∀ u v, H (-u) v = -H u v := fun u v => by
    simp only [H, q47, Pi.neg_apply, star_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have q58 : ∀ u v, H (T u) (T v) = star (H u v) := fun u v => by
    simp only [H, q26, Pi.neg_apply, star_neg, neg_mul, mul_neg, neg_neg, star_add, star_star]
    ring
  have hH_self_pos : ∀ u : Fin N → ℂ, u ≠ 0 → 0 < (H u u).re := by
    intro u hu
    have h1 : (H u u).re = (∑ a : Fin N, ((u a).re ^ 2 + (u a).im ^ 2)) +
        ∑ a : Fin N, ((T u a).re ^ 2 + (T u a).im ^ 2) := by
      simp only [H, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;>
        exact q4 _
    rw [h1]
    have hex : ∃ a : Fin N, u a ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have ha₀_pos : 0 < (u a₀).re ^ 2 + (u a₀).im ^ 2 := by
      by_contra hle
      have hre0 : (u a₀).re = 0 := by nlinarith [sq_nonneg (u a₀).re, sq_nonneg (u a₀).im]
      have him0 : (u a₀).im = 0 := by nlinarith [sq_nonneg (u a₀).re, sq_nonneg (u a₀).im]
      exact ha₀ (Complex.ext hre0 him0)
    have hpos1 : 0 < ∑ a : Fin N, ((u a).re ^ 2 + (u a).im ^ 2) :=
      Finset.sum_pos' (fun a _ => by positivity) ⟨a₀, Finset.mem_univ a₀, ha₀_pos⟩
    have hnn2 : 0 ≤ ∑ a : Fin N, ((T u a).re ^ 2 + (T u a).im ^ 2) :=
      Finset.sum_nonneg fun a _ => by positivity
    linarith
  intro m
  induction m with
  | zero =>
    intro W _ _
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i => by have := i.isLt; omega⟩
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, linearIndependent_empty_type,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro W hW_inv hW_dim
    have hW_pos : 0 < Module.finrank ℂ W := by omega
    have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) hW_pos
    obtain ⟨⟨v₀, hv₀W⟩, hv₀_ne⟩ := exists_ne (0 : W)
    have q59 : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
    let w₀ : Fin N → ℂ := -T v₀
    have hw₀W : w₀ ∈ W := W.neg_mem (hW_inv v₀ hv₀W)
    have q55₀ : T v₀ = -w₀ := by simp [w₀]
    have q60 : T w₀ = v₀ := by simp [w₀, q47, q26]
    -- v₀ and w₀ are ℂ-linearly independent
    have q38 : LinearIndependent ℂ ![v₀, w₀] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have q64 : g 0 • v₀ + g 1 • w₀ = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra hc
        have hw_eq : w₀ = (-(g 1)⁻¹ * g 0) • v₀ := by
          have h1 := congr_arg ((g 1)⁻¹ • ·) q64
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
          have h2 : w₀ = -(((g 1)⁻¹ * g 0) • v₀) := eq_neg_of_add_eq_zero_right h1
          simpa [← neg_smul] using h2
        set d : ℂ := -(g 1)⁻¹ * g 0
        have q55 : T v₀ = (-d) • v₀ := by rw [q55₀, hw_eq, neg_smul]
        have q70 : T (T v₀) = (star (-d) * (-d)) • v₀ := by
          rw [q55, q6, q55, smul_smul]
        rw [q26] at q70
        have hsum0 : (1 + star d * d) • v₀ = 0 := by
          have : (star (-d) * (-d)) • v₀ + v₀ = 0 := by rw [← q70]; simp
          simpa [add_smul, add_comm] using this
        have hcoeff_ne : (1 : ℂ) + star d * d ≠ 0 := by
          intro h0
          have q54 := congr_arg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, q4, Complex.zero_re] at q54
          nlinarith [sq_nonneg d.re, sq_nonneg d.im]
        exact q59 ((smul_eq_zero.mp hsum0).resolve_left hcoeff_ne)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at q64
        exact (smul_eq_zero.mp q64).resolve_right q59
      intro i; fin_cases i <;> assumption
    -- H-orthogonal complement W' = { x ∈ W | H v₀ x = 0 ∧ H w₀ x = 0 }
    let φ : W →ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun x => (H v₀ x.1, H w₀ x.1)
        map_add' := fun x y => Prod.ext (q17 v₀ x.1 y.1) (q17 w₀ x.1 y.1)
        map_smul' := fun c x => Prod.ext (by simpa using q12 v₀ c x.1)
          (by simpa using q12 w₀ c x.1) }
    let W' : Submodule ℂ (Fin N → ℂ) := (LinearMap.ker φ).map W.subtype
    have q41 : W' ≤ W := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have q37 : ∀ x, x ∈ W' ↔ x ∈ W ∧ H v₀ x = 0 ∧ H w₀ x = 0 := by
      intro x
      constructor
      · rintro ⟨⟨y, hyW⟩, hyk, rfl⟩
        exact ⟨hyW, congr_arg Prod.fst hyk, congr_arg Prod.snd hyk⟩
      · rintro ⟨hxW, h1, h2⟩
        exact ⟨⟨x, hxW⟩, Prod.ext h1 h2, rfl⟩
    have hW'_inv : ∀ x ∈ W', T x ∈ W' := by
      intro x hx
      rw [q37] at hx ⊢
      refine ⟨hW_inv x hx.1, ?_, ?_⟩
      · calc H v₀ (T x) = H (T w₀) (T x) := by rw [q60]
          _ = star (H w₀ x) := q58 w₀ x
          _ = 0 := by rw [hx.2.2, star_zero]
      · calc H w₀ (T x) = H (-T v₀) (T x) := rfl
          _ = -H (T v₀) (T x) := hH_neg_left _ _
          _ = -star (H v₀ x) := by rw [q58]
          _ = 0 := by rw [hx.2.1, star_zero, neg_zero]
    let P2 : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range ![v₀, w₀])
    have hP2_le : P2 ≤ W := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro i; fin_cases i <;> assumption
    have hP2_dim : Module.finrank ℂ P2 = 2 := by
      rw [finrank_span_eq_card q38, Fintype.card_fin]
    have hdisj : Disjoint P2 W' := by
      rw [Submodule.disjoint_def]
      intro x hxP hxW'
      rw [Submodule.mem_span_range_iff_exists_fun] at hxP
      rcases hxP with ⟨c, rfl⟩
      have hx_eq : ∑ i, c i • ![v₀, w₀] i = c 0 • v₀ + c 1 • w₀ := by
        simp [Fin.sum_univ_two]
      rw [hx_eq] at hxW' ⊢
      have h1 := (q37 _).mp hxW'
      have hH_self : H (c 0 • v₀ + c 1 • w₀) (c 0 • v₀ + c 1 • w₀) = 0 := by
        have hlin_left : ∀ (a b : ℂ) (y : Fin N → ℂ),
            H (a • v₀ + b • w₀) y = star a * H v₀ y + star b * H w₀ y := by
          intro a b y
          simp only [H, q13, q6, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            star_sum, star_add, star_mul, star_star]
          have hA : (∑ k : Fin N, (star (v₀ k) * star a + star (w₀ k) * star b) * y k) =
              star a * (∑ k : Fin N, star (v₀ k) * y k) +
              star b * (∑ k : Fin N, star (w₀ k) * y k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hB : (∑ k : Fin N, star (T y k) * (star a * T v₀ k + star b * T w₀ k)) =
              star a * (∑ k : Fin N, star (T y k) * T v₀ k) +
              star b * (∑ k : Fin N, star (T y k) * T w₀ k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hA, hB]
          ring
        rw [hlin_left, h1.2.1, h1.2.2, mul_zero, mul_zero, add_zero]
      by_contra hx0
      have q27 := hH_self_pos _ hx0
      rw [hH_self, Complex.zero_re] at q27
      exact lt_irrefl 0 q27
    have hW'_dim : Module.finrank ℂ W' = 2 * m := by
      have hker_eq : Module.finrank ℂ W' = Module.finrank ℂ (LinearMap.ker φ) :=
        Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_le : Module.finrank ℂ (LinearMap.range φ) ≤ 2 := by
        have h := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_prod, Module.finrank_self] using h
      have hge : 2 * m ≤ Module.finrank ℂ W' := by omega
      have hsup_le : Module.finrank ℂ ↥(P2 ⊔ W') ≤ 2 * (m + 1) := by
        have h := Submodule.finrank_mono (sup_le hP2_le q41)
        omega
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P2 W'
      rw [hdisj.eq_bot, finrank_bot, add_zero, hP2_dim] at hadd
      omega
    obtain ⟨e', he'W', he'_lin, he'_even, he'_odd⟩ := ih W' hW'_inv hW'_dim
    let e : Fin (2 * (m + 1)) → (Fin N → ℂ) := fun k =>
      if h0 : k.val = 0 then v₀
      else if h1 : k.val = 1 then w₀
      else e' ⟨k.val - 2, by omega⟩
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [e]
      split_ifs
      · exact hv₀W
      · exact hw₀W
      · exact q41 (he'W' _)
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : (∑ k : Fin (2 * (m + 1)), g k • e k) =
          (g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) +
          ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j := by
        let q29 : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by ring)
        rw [← Equiv.sum_comp q29, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : q29 0 = ⟨0, by omega⟩ := rfl
        have h1 : q29 (Fin.succ 0) = ⟨1, by omega⟩ := rfl
        have h2 : ∀ j : Fin (2 * m), q29 (Fin.succ (Fin.succ j)) = ⟨j.val + 2, by omega⟩ :=
          fun j => Fin.ext (by simp [q29])
        simp only [h0, h1, h2]
        have q57 : e ⟨0, by omega⟩ = v₀ := by dsimp only [e]; rw [dif_pos rfl]
        have q56 : e ⟨1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos rfl]
        have he2 : ∀ j : Fin (2 * m), e ⟨j.val + 2, by omega⟩ = e' j := by
          intro j
          have ha : j.val + 2 ≠ 0 := by omega
          have hb : j.val + 2 ≠ 1 := by omega
          simp only [e, ha, hb, ↓reduceDIte]
          congr 1
        simp only [q57, q56, he2]
        abel
      rw [hsplit] at hg
      have hp_mem : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ ∈ P2 :=
        P2.add_mem (P2.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (P2.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      have hw'_mem : ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j ∈ W' :=
        W'.sum_mem fun j _ => W'.smul_mem _ (he'W' j)
      have q69 : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ = 0 := by
        have q34 : -(g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) ∈ W' := by
          have : -(g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀) =
              ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j :=
            (eq_neg_of_add_eq_zero_right hg).symm
          rw [this]; exact hw'_mem
        have hmemW' : g ⟨0, by omega⟩ • v₀ + g ⟨1, by omega⟩ • w₀ ∈ W' := by
          simpa using W'.neg_mem q34
        exact Submodule.disjoint_def.mp hdisj _ hp_mem hmemW'
      have hw'0 : ∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ • e' j = 0 := by
        rwa [q69, zero_add] at hg
      have hg01 : g ⟨0, by omega⟩ = 0 ∧ g ⟨1, by omega⟩ = 0 := by
        have q67 := Fintype.linearIndependent_iff.mp q38
          ![g ⟨0, by omega⟩, g ⟨1, by omega⟩] (by simpa [Fin.sum_univ_two] using q69)
        exact ⟨q67 0, q67 1⟩
      have hge' : ∀ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩ = 0 :=
        Fintype.linearIndependent_iff.mp he'_lin (fun j => g ⟨j.val + 2, by omega⟩) hw'0
      intro k
      have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact hg01.1
      · by_cases hk1 : k.val = 1
        · have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this]; exact hg01.2
        · have : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hge' ⟨k.val - 2, by omega⟩
    · intro i
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have q57 : e ⟨2 * i.val, by omega⟩ = v₀ := by
          dsimp only [e]; rw [dif_pos (by omega)]
        have q56 : e ⟨2 * i.val + 1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos (by omega)]
        rw [q57, q56]; exact q55₀
      · have h1 : 2 * i.val ≠ 0 := by omega
        have h2 : 2 * i.val ≠ 1 := by omega
        have h3 : 2 * i.val + 1 ≠ 0 := by omega
        have h4 : 2 * i.val + 1 ≠ 1 := by omega
        simp only [e, h1, h2, h3, h4, ↓reduceDIte]
        have q43 : (⟨2 * i.val - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have q39 : (⟨2 * i.val + 1 - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [q43, q39]
        exact he'_even ⟨i.val - 1, by omega⟩
    · intro i
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have q57 : e ⟨2 * i.val, by omega⟩ = v₀ := by
          dsimp only [e]; rw [dif_pos (by omega)]
        have q56 : e ⟨2 * i.val + 1, by omega⟩ = w₀ := by
          dsimp only [e]; rw [dif_neg (by omega), dif_pos (by omega)]
        rw [q57, q56]; exact q60
      · have h1 : 2 * i.val ≠ 0 := by omega
        have h2 : 2 * i.val ≠ 1 := by omega
        have h3 : 2 * i.val + 1 ≠ 0 := by omega
        have h4 : 2 * i.val + 1 ≠ 1 := by omega
        simp only [e, h1, h2, h3, h4, ↓reduceDIte]
        have q43 : (⟨2 * i.val - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have q39 : (⟨2 * i.val + 1 - 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [q43, q39]
        exact he'_odd ⟨i.val - 1, by omega⟩

/-- If `conj(B) * B = -1` in dimension `2m`, then `B` is `PGL`-conjugate to `stdSympMat m`. -/
private lemma q5 (m : ℕ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hsq : conjMat B * B = -1) :
    ProjConjEquiv B (stdSympMat m) := by
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin (2 * m) → ℂ)) = 2 * m := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨e, _, he_lin, he_even, he_odd⟩ :=
    q18 B hsq m ⊤ (fun _ _ => trivial) htop_dim
  let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i j => e j i
  have q33 : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin (2 * m), c j • e j = 0 := by
      funext i
      have q62 := congr_fun hc i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using q62
    funext j
    exact Fintype.linearIndependent_iff.mp he_lin c hsum j
  have hQ_det : IsUnit Q.det := q0 Q q33
  -- Check B * Q = conjMat Q * stdSympMat m
  have q66 : B * Q = conjMat Q * stdSympMat m := by
    ext i j
    simp only [Matrix.mul_apply, Q, conjMat, stdSympMat, Matrix.map_apply, Matrix.of_apply]
    by_cases hj : j.val % 2 = 0
    · let t : Fin m := ⟨j.val / 2, by omega⟩
      have q40 : j = ⟨2 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
      have hnext_lt : j.val + 1 < 2 * m := by omega
      let k0 : Fin (2 * m) := ⟨j.val + 1, hnext_lt⟩
      have q30 : k0 = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by simp [k0, t]; omega)
      have hR : ∑ k : Fin (2 * m), star (e k i) *
          (if k.val % 2 = 0 ∧ j.val = k.val + 1 then (1 : ℂ)
           else if k.val % 2 = 1 ∧ k.val = j.val + 1 then -1 else 0) = -star (e k0 i) := by
        rw [Finset.sum_eq_single k0]
        · have q44 : ¬ (k0.val % 2 = 0 ∧ j.val = k0.val + 1) := by simp [k0]; omega
          have q48 : k0.val % 2 = 1 ∧ k0.val = j.val + 1 := ⟨by simp [k0]; omega, rfl⟩
          rw [if_neg q44, if_pos q48, mul_neg_one]
        · intro k _ hk
          have q45 : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          have q44 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1) := by omega
          have q48 : ¬ (k.val % 2 = 1 ∧ k.val = j.val + 1) := fun h => q45 h.2
          rw [if_neg q44, if_neg q48, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [hR]
      have q53 := congr_arg star (congr_fun (he_even t) i)
      simp only [Pi.star_apply, Pi.neg_apply, star_star, star_neg] at q53
      rw [q40, q30]
      simpa [Matrix.mulVec, dotProduct] using q53
    · let t : Fin m := ⟨j.val / 2, by omega⟩
      have q40 : j = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by simp [t]; omega)
      let k0 : Fin (2 * m) := ⟨j.val - 1, by omega⟩
      have q30 : k0 = ⟨2 * t.val, by omega⟩ := Fin.ext (by simp [k0, t]; omega)
      have hR : ∑ k : Fin (2 * m), star (e k i) *
          (if k.val % 2 = 0 ∧ j.val = k.val + 1 then (1 : ℂ)
           else if k.val % 2 = 1 ∧ k.val = j.val + 1 then -1 else 0) = star (e k0 i) := by
        rw [Finset.sum_eq_single k0]
        · have q44 : k0.val % 2 = 0 ∧ j.val = k0.val + 1 :=
            ⟨by simp [k0]; omega, by simp [k0]; omega⟩
          rw [if_pos q44, mul_one]
        · intro k _ hk
          have q45 : j.val ≠ k.val + 1 := fun h => hk (Fin.ext (by simp [k0]; omega))
          have q44 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1) := fun h => q45 h.2
          have q48 : ¬ (k.val % 2 = 1 ∧ k.val = j.val + 1) := by omega
          rw [if_neg q44, if_neg q48, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [hR]
      have q53 := congr_arg star (congr_fun (he_odd t) i)
      simp only [Pi.star_apply, star_star] at q53
      rw [q40, q30]
      simpa [Matrix.mulVec, dotProduct] using q53
  -- Take P = Q⁻¹ and c = 1
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Q⁻¹
  have q32 : IsUnit P.det := by
    have : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Q hQ_det, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  refine ⟨P, 1, q32, one_ne_zero, ?_⟩
  rw [one_smul]
  have q35 : conjMat P = (conjMat Q)⁻¹ := q20 Q hQ_det
  have q14 : IsUnit (conjMat Q).det := by
    rw [q8]; exact hQ_det.map (starRingEnd ℂ)
  calc conjMat P * B = (conjMat Q)⁻¹ * B := by rw [q35]
    _ = ((conjMat Q)⁻¹ * B) * (Q * P) := by
        rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = ((conjMat Q)⁻¹ * (B * Q)) * P := by simp only [Matrix.mul_assoc]
    _ = ((conjMat Q)⁻¹ * (conjMat Q * stdSympMat m)) * P := by rw [q66]
    _ = ((conjMat Q)⁻¹ * conjMat Q) * (stdSympMat m * P) := by simp only [Matrix.mul_assoc]
    _ = stdSympMat m * P := by rw [Matrix.nonsing_inv_mul _ q14, Matrix.one_mul]

/-- The identity involution `I` and the symplectic involution `stdSympMat (k + 1)` are not
`PGL`-conjugate. -/
private lemma q7 (k : ℕ) :
    ¬ ProjConjEquiv (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ)
        (stdSympMat (k + 1)) := by
  rintro ⟨P, c, hP, _, heq⟩
  rw [Matrix.mul_one] at heq
  have h1 : P = -(star c * c) • P := by
    have q51 := congr_arg conjMat heq
    rw [q10, q9, q11, q22, heq, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, q25, Matrix.neg_mul, Matrix.one_mul,
      smul_neg, ← neg_smul] at q51
    exact q51
  have h2 : (1 + star c * c) • P = 0 := by
    rw [add_smul, one_smul]
    nth_rw 1 [h1]
    rw [neg_smul, neg_add_cancel]
  have h3 : (1 + star c * c) • (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ) = 0 := by
    have := congr_arg (· * P⁻¹) h2
    simpa [Matrix.smul_mul, Matrix.mul_nonsing_inv P hP] using this
  have h4 := congr_fun (congr_fun h3 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h4
  have q54 := congr_arg Complex.re h4
  simp only [Complex.add_re, Complex.one_re, q4, Complex.zero_re] at q54
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

end QuaternionicStructure

theorem proof_main :
    (∀ (k : ℕ) (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ),
      IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
      ProjConjEquiv A 1) ∧
    (∀ (k : ℕ),
      (∀ (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ),
        IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
        ProjConjEquiv A 1 ∨ ProjConjEquiv A (stdSympMat (k + 1))) ∧
      ¬ ProjConjEquiv (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ)
        (stdSympMat (k + 1))) := by
  refine ⟨?_, fun k => ⟨?_, q7 k⟩⟩
  · intro k A hA ⟨lam, hlam, hsq⟩
    obtain ⟨r, hr, q27 | q34⟩ := q3 (by omega) A hA lam hlam hsq
    · exact q1 hr (q2 (r • A) q27)
    · exact absurd q34 (q16 k (r • A))
  · intro A hA ⟨lam, hlam, hsq⟩
    obtain ⟨r, hr, q27 | q34⟩ := q3 (by omega) A hA lam hlam hsq
    · exact Or.inl (q1 hr (q2 (r • A) q27))
    · exact Or.inr (q1 hr (q5 (k + 1) (r • A) q34))

end OMA.P_mo_168765

theorem OMA.solution : type_of% @OMA.S_mo_168765.main := OMA.P_mo_168765.proof_main
