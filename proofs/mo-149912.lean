import OMAStatements.S_mo_149912

/-!
# Disproof of MO 149912: Monodromy along strata of a pushforward

We construct a smooth irreducible affine 5-fold `X0 ⊆ ℂ^6` (identifying `ℂ^2 × {Q ∈ Sym^2(ℂ^2) |
det Q ≠ 0}`) acted on algebraically by the connected reductive linear algebraic group
`G0 = GL_2(ℂ) × ℂˣ ≤ GL_3(ℂ)` with exactly three affine orbits `O_0`, `O_1`, `O_2`:
- `O_0 = {x = 0, y = 0}` (closed),
- `O_1 = {(x, y) ≠ 0, Q(x, y) = 0}` (deleted isotropic cone, affine via unique dual isotropic
  vector `(r, s)` in `ℂ^8`),
- `O_2 = {Q(x, y) ≠ 0}` (principal affine open).

Along the connected double cover `hCover : ℂˣ → O_0`, `μ ↦ (-μ⁻², 0, 0, -μ², 0, 1)`, the two
sheets `y = ±μ x` of `O_1` are interchanged as `μ` goes from `1` to `-1`. Using the
pullback-pushforward and constant-sheaf adjunctions plus a glued sheet-indicator section of
`f_{1*} ℂ` on a small neighborhood `U0` of `rep0 0`, we prove that `f_0^* (f_{1*} ℂ)` is not
isomorphic to `constComplexSheaf O_0 V` for any `V : ModuleCat.{0} ℂ`.
-/

namespace MO149912Proof

open CategoryTheory TopologicalSpace OMA.S_mo_149912

/-! ### Section 1: The smooth irreducible affine 5-fold `X0 ⊆ ℂ^6` -/

noncomputable def qDet5 : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 3 ^ 2

noncomputable def p0 : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 * (MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2) - 1

noncomputable def I0 : Ideal (MvPolynomial (Fin 6) ℂ) :=
  Ideal.span {p0}

lemma mem_affineLocus_I0 {z : Fin 6 → ℂ} :
    z ∈ affineLocus I0 ↔ z 0 * (z 3 * z 5 - z 4 ^ 2) = 1 := by
  constructor
  · intro hz
    have h := hz p0 (Ideal.subset_span (Set.mem_singleton p0))
    simp [p0] at h
    exact sub_eq_zero.mp h
  · intro h p hp
    rw [I0, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨r, rfl⟩
    simp [p0, h]

lemma qDet5_ne_zero : qDet5 ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval (![0, 0, 1, 0, 1] : Fin 5 → ℂ)) h
  simp [qDet5] at h1

private lemma poly_mul_pow_mod (q : MvPolynomial (Fin 5) ℂ)
    (g : Polynomial (MvPolynomial (Fin 5) ℂ)) :
    ∃ (N : ℕ) (h : Polynomial (MvPolynomial (Fin 5) ℂ)) (r : MvPolynomial (Fin 5) ℂ),
      Polynomial.C (q ^ N) * g = (Polynomial.X * Polynomial.C q - 1) * h + Polynomial.C r := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, h₁, r₁, e₁⟩
    rcases ih₂ with ⟨N₂, h₂, r₂, e₂⟩
    refine ⟨N₁ + N₂, Polynomial.C (q ^ N₂) * h₁ + Polynomial.C (q ^ N₁) * h₂,
      q ^ N₂ * r₁ + q ^ N₁ * r₂, ?_⟩
    calc Polynomial.C (q ^ (N₁ + N₂)) * (f₁ + f₂)
        = Polynomial.C (q ^ N₂) * (Polynomial.C (q ^ N₁) * f₁) +
            Polynomial.C (q ^ N₁) * (Polynomial.C (q ^ N₂) * f₂) := by
          rw [pow_add, map_mul]; ring
      _ = Polynomial.C (q ^ N₂) * ((Polynomial.X * Polynomial.C q - 1) * h₁ + Polynomial.C r₁) +
            Polynomial.C (q ^ N₁) *
              ((Polynomial.X * Polynomial.C q - 1) * h₂ + Polynomial.C r₂) := by
          rw [e₁, e₂]
      _ = (Polynomial.X * Polynomial.C q - 1) *
            (Polynomial.C (q ^ N₂) * h₁ + Polynomial.C (q ^ N₁) * h₂) +
            Polynomial.C (q ^ N₂ * r₁ + q ^ N₁ * r₂) := by
          rw [map_add, map_mul, map_mul]; ring
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, 0, a, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨N, h, r, hEq⟩
      refine ⟨N + 1, Polynomial.C (q ^ N) * (Polynomial.C a * Polynomial.X ^ k) + h, r, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial] at hEq ⊢
      have hstep : Polynomial.C (q ^ (N + 1)) * (Polynomial.C a * Polynomial.X ^ (k + 1)) =
          (Polynomial.X * Polynomial.C q - 1) *
            (Polynomial.C (q ^ N) * (Polynomial.C a * Polynomial.X ^ k)) +
            Polynomial.C (q ^ N) * (Polynomial.C a * Polynomial.X ^ k) := by
        rw [pow_succ, pow_succ, map_mul]
        ring
      rw [hstep, hEq]
      ring

private lemma finSuccEquiv_qDet5 :
    (MvPolynomial.finSuccEquiv ℂ 5) (MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2) =
      Polynomial.C qDet5 := by
  have h3 : (MvPolynomial.X (3 : Fin 6) : MvPolynomial (Fin 6) ℂ) =
      MvPolynomial.X (Fin.succ (2 : Fin 5)) := rfl
  have h4 : (MvPolynomial.X (4 : Fin 6) : MvPolynomial (Fin 6) ℂ) =
      MvPolynomial.X (Fin.succ (3 : Fin 5)) := rfl
  have h5 : (MvPolynomial.X (5 : Fin 6) : MvPolynomial (Fin 6) ℂ) =
      MvPolynomial.X (Fin.succ (4 : Fin 5)) := rfl
  rw [h3, h4, h5, map_sub, map_mul, map_pow,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ,
    MvPolynomial.finSuccEquiv_X_succ, ← map_pow, ← map_mul, ← map_sub]
  rfl

lemma isPrime_I0 : I0.IsPrime := by
  let R := MvPolynomial (Fin 5) ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let qK : K := ι qDet5
  have hqK : qK ≠ 0 := by
    intro h
    exact qDet5_ne_zero (IsFractionRing.injective R K (by simpa [qK, ι] using h))
  let φ : MvPolynomial (Fin 6) ℂ →+* K :=
    (MvPolynomial.aeval (Fin.cons qK⁻¹ (fun i : Fin 5 => ι (MvPolynomial.X i)))).toRingHom
  have hφ_comp : ∀ r : R, φ ((MvPolynomial.finSuccEquiv ℂ 5).symm (Polynomial.C r)) = ι r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hC : (MvPolynomial.finSuccEquiv ℂ 5).symm (Polynomial.C (MvPolynomial.C c)) =
          MvPolynomial.C c := by
        have h1 : (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin 5) ℂ)) =
            algebraMap ℂ (Polynomial (MvPolynomial (Fin 5) ℂ)) c := by
          rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 5) ℂ),
            ← MvPolynomial.C_eq_algebraMap]
          rfl
        rw [h1, AlgEquiv.commutes, ← MvPolynomial.C_eq_algebraMap]
      rw [hC]
      change (MvPolynomial.aeval _) (MvPolynomial.C c) = (algebraMap R K) (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C, MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add f g ihf ihg =>
      rw [map_add, map_add, map_add, map_add, ihf, ihg]
    | mul_X f i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih]
      congr 1
      have hX : (MvPolynomial.finSuccEquiv ℂ 5).symm (Polynomial.C (MvPolynomial.X i)) =
          MvPolynomial.X (Fin.succ i) := by
        apply (MvPolynomial.finSuccEquiv ℂ 5).injective
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
      rw [hX]
      simp [φ]
  have hφ_X0 : φ (MvPolynomial.X 0) = qK⁻¹ := by
    simp [φ]
  let e := MvPolynomial.finSuccEquiv ℂ 5
  let q6 : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2
  have hq6 : e.symm (Polynomial.C qDet5) = q6 := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact finSuccEquiv_qDet5.symm
  have hφp0 : φ p0 = 0 := by
    change φ (MvPolynomial.X 0 * q6 - 1) = 0
    rw [← hq6, map_sub, map_mul, map_one, hφ_X0, hφ_comp]
    change qK⁻¹ * qK - 1 = 0
    rw [inv_mul_cancel₀ hqK, sub_self]
  have hker : I0 = RingHom.ker φ := by
    apply le_antisymm
    · rw [I0, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hφp0
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rcases poly_mul_pow_mod qDet5 (e f) with ⟨N, h, r, hEq⟩
      have hp0_eq : e p0 = Polynomial.X * Polynomial.C qDet5 - 1 := by
        change e (MvPolynomial.X 0 * q6 - 1) = _
        rw [map_sub, map_mul, map_one, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_qDet5]
      have hEq' : e.symm (Polynomial.C (qDet5 ^ N)) * f =
          p0 * e.symm h + e.symm (Polynomial.C r) := by
        have := congr_arg e.symm hEq
        simp only [map_mul, map_add, AlgEquiv.symm_apply_apply] at this
        rw [← hp0_eq, AlgEquiv.symm_apply_apply] at this
        exact this
      have hr0 : r = 0 := by
        have h2 := congr_arg φ hEq'
        rw [map_mul, map_add, map_mul, hf, mul_zero, hφp0, zero_mul, zero_add, hφ_comp] at h2
        exact IsFractionRing.injective R K (by simpa [ι] using h2.symm)
      rw [hr0, map_zero, map_zero, add_zero] at hEq'
      have hqN : e.symm (Polynomial.C (qDet5 ^ N)) = q6 ^ N := by
        rw [map_pow, map_pow, hq6]
      rw [hqN] at hEq'
      have hmem1 : q6 ^ N * f ∈ I0 := by
        rw [hEq', I0, Ideal.mem_span_singleton]
        exact ⟨e.symm h, rfl⟩
      have hmem2 : (MvPolynomial.X 0 * q6) ^ N * f ∈ I0 := by
        have : (MvPolynomial.X 0 * q6) ^ N * f = MvPolynomial.X 0 ^ N * (q6 ^ N * f) := by ring
        rw [this]
        exact I0.mul_mem_left _ hmem1
      have hmem3 : ((MvPolynomial.X 0 * q6) ^ N - 1) ∈ I0 := by
        rw [I0, Ideal.mem_span_singleton]
        have hdvd : (MvPolynomial.X 0 * q6 - 1) ∣ ((MvPolynomial.X 0 * q6) ^ N - 1 ^ N) :=
          sub_dvd_pow_sub_pow (MvPolynomial.X 0 * q6) 1 N
        simpa [p0, q6] using hdvd
      have hmem4 : ((MvPolynomial.X 0 * q6) ^ N - 1) * f ∈ I0 := I0.mul_mem_right f hmem3
      have hsub := I0.sub_mem hmem2 hmem4
      have : (MvPolynomial.X 0 * q6) ^ N * f - ((MvPolynomial.X 0 * q6) ^ N - 1) * f = f := by
        ring
      rwa [this] at hsub
  rw [hker]
  exact RingHom.ker_isPrime φ

lemma isSmooth_I0 : IsSmoothIrreducibleAffine I0 1 := by
  refine ⟨isPrime_I0, fun _ => p0, ?_, ?_⟩
  · simp [I0, Set.range_const]
  · intro x hx
    rw [mem_affineLocus_I0] at hx
    rw [linearIndependent_unique_iff]
    intro hzero
    have h0 := congr_fun hzero 0
    have hpd : MvPolynomial.pderiv (0 : Fin 6) p0 =
        MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2 := by
      simp [p0, map_sub, MvPolynomial.pderiv_X]
    rw [hpd] at h0
    simp at h0
    rw [h0, mul_zero] at hx
    exact zero_ne_one hx

/-! ### Section 2: The connected linear algebraic group `G0 ≤ GL_3(ℂ)` -/

def isBlockDiag3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0

lemma det_blockDiag3 {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : isBlockDiag3 M) :
    M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2 := by
  rcases hM with ⟨h02, h12, h20, h21⟩
  rw [Matrix.det_fin_three, h02, h12, h20, h21]
  ring

def mkMat3 (m00 m01 m10 m11 lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    match i, j with
    | 0, 0 => m00
    | 0, 1 => m01
    | 1, 0 => m10
    | 1, 1 => m11
    | 2, 2 => lam
    | _, _ => 0

lemma isBlockDiag3_mkMat3 (m00 m01 m10 m11 lam : ℂ) :
    isBlockDiag3 (mkMat3 m00 m01 m10 m11 lam) := ⟨rfl, rfl, rfl, rfl⟩

lemma mkMat3_00 (a b c d l : ℂ) : mkMat3 a b c d l 0 0 = a := rfl
lemma mkMat3_01 (a b c d l : ℂ) : mkMat3 a b c d l 0 1 = b := rfl
lemma mkMat3_10 (a b c d l : ℂ) : mkMat3 a b c d l 1 0 = c := rfl
lemma mkMat3_11 (a b c d l : ℂ) : mkMat3 a b c d l 1 1 = d := rfl
lemma mkMat3_22 (a b c d l : ℂ) : mkMat3 a b c d l 2 2 = l := rfl

def G0 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℂ) where
  carrier := {g | isBlockDiag3 g.1}
  one_mem' := by simp [isBlockDiag3]
  mul_mem' := by
    intro a b ha hb
    rcases ha with ⟨a02, a12, a20, a21⟩
    rcases hb with ⟨b02, b12, b20, b21⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a02, a12, a20, a21, b02, b12, b20, b21]
  inv_mem' := by
    intro a ha
    have hdet : a.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit).ne_zero
    rw [det_blockDiag3 ha] at hdet
    have hdet2 : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 ≠ 0 := left_ne_zero_of_mul hdet
    have hlam : a.1 2 2 ≠ 0 := right_ne_zero_of_mul hdet
    let d := (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0)⁻¹
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      mkMat3 (d * a.1 1 1) (-d * a.1 0 1) (-d * a.1 1 0) (d * a.1 0 0) (a.1 2 2)⁻¹
    have hmul : a.1 * B = 1 := by
      rcases ha with ⟨a02, a12, a20, a21⟩
      have h00 : a.1 0 0 * (d * a.1 1 1) + a.1 0 1 * (-d * a.1 1 0) = 1 := by
        calc a.1 0 0 * (d * a.1 1 1) + a.1 0 1 * (-d * a.1 1 0)
            = (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * d := by ring
          _ = 1 := mul_inv_cancel₀ hdet2
      have h11 : a.1 1 0 * (-d * a.1 0 1) + a.1 1 1 * (d * a.1 0 0) = 1 := by
        calc a.1 1 0 * (-d * a.1 0 1) + a.1 1 1 * (d * a.1 0 0)
            = (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * d := by ring
          _ = 1 := mul_inv_cancel₀ hdet2
      have h22 : a.1 2 2 * (a.1 2 2)⁻¹ = 1 := mul_inv_cancel₀ hlam
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, mkMat3, Matrix.mul_apply, Fin.sum_univ_three, a02, a12, a20, a21]
      · linear_combination h00
      · ring
      · ring
      · linear_combination h11
      · exact h22
    have hinv : (a⁻¹).1 = B := by
      have h1 : (a⁻¹).1 = (a⁻¹).1 * (a.1 * B) := by rw [hmul, mul_one]
      have h2 : (a⁻¹).1 * a.1 = 1 := a.inv_mul
      rw [← Matrix.mul_assoc, h2, one_mul] at h1
      exact h1
    change isBlockDiag3 (a⁻¹).1
    rw [hinv]
    exact isBlockDiag3_mkMat3 _ _ _ _ _

noncomputable def mkG0 (g00 g01 g10 g11 lam : ℂ)
    (hdet : g00 * g11 - g01 * g10 ≠ 0) (hlam : lam ≠ 0) : G0 := by
  let M := mkMat3 g00 g01 g10 g11 lam
  have hMdet : IsUnit M.det := by
    rw [det_blockDiag3 (isBlockDiag3_mkMat3 g00 g01 g10 g11 lam)]
    exact IsUnit.mk0 _ (mul_ne_zero hdet hlam)
  let u : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
    ((Matrix.isUnit_iff_isUnit_det M).mpr hMdet).unit
  exact ⟨u, isBlockDiag3_mkMat3 g00 g01 g10 g11 lam⟩

lemma mkG0_val (g00 g01 g10 g11 lam : ℂ)
    (hdet : g00 * g11 - g01 * g10 ≠ 0) (hlam : lam ≠ 0) :
    (mkG0 g00 g01 g10 g11 lam hdet hlam).1.1 = mkMat3 g00 g01 g10 g11 lam := rfl

lemma joinedIn_complex_ne_zero (z : ℂ) (hz : z ≠ 0) :
    JoinedIn {w : ℂ | w ≠ 0} 1 z := by
  by_cases hpos : 0 < z.re ∨ z.im ≠ 0
  · refine ⟨{ toFun := fun t => (1 - (t : ℂ)) * 1 + (t : ℂ) * z
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, ?_⟩
    intro t h0
    have hre : (1 - (t : ℝ)) + (t : ℝ) * z.re = 0 := by
      simpa using congr_arg Complex.re h0
    have him : (t : ℝ) * z.im = 0 := by
      simpa using congr_arg Complex.im h0
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases hpos with hre_pos | him_ne
    · by_cases ht_eq : (t : ℝ) = 0
      · rw [ht_eq] at hre; norm_num at hre
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        nlinarith
    · have ht_eq : (t : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right him_ne
      rw [ht_eq] at hre; norm_num at hre
  · push Not at hpos
    have hj1 : JoinedIn {w : ℂ | w ≠ 0} 1 Complex.I := by
      refine ⟨{ toFun := fun t => (1 - (t : ℂ)) + (t : ℂ) * Complex.I
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, ?_⟩
      intro t h0
      have hre : 1 - (t : ℝ) = 0 := by simpa using congr_arg Complex.re h0
      have him : (t : ℝ) = 0 := by simpa using congr_arg Complex.im h0
      linarith
    have hj2 : JoinedIn {w : ℂ | w ≠ 0} Complex.I z := by
      refine ⟨{ toFun := fun t => (1 - (t : ℂ)) * Complex.I + (t : ℂ) * z
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, ?_⟩
      intro t h0
      have him : 1 - (t : ℝ) + (t : ℝ) * z.im = 0 := by simpa using congr_arg Complex.im h0
      rw [hpos.2, mul_zero, add_zero] at him
      have ht1 : (t : ℝ) = 1 := by linarith
      have hre : (t : ℝ) * z.re = 0 := by simpa using congr_arg Complex.re h0
      rw [ht1, one_mul] at hre
      exact hz (Complex.ext hre hpos.2)
    exact hj1.trans hj2

private def G0MatSet : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  (fun g : Matrix.GeneralLinearGroup (Fin 3) ℂ => (g : Matrix (Fin 3) (Fin 3) ℂ)) ''
    (G0 : Set (Matrix.GeneralLinearGroup (Fin 3) ℂ))

lemma mem_G0MatSet_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M ∈ G0MatSet ↔
      isBlockDiag3 M ∧ (M 0 0 * M 1 1 - M 0 1 * M 1 0) ≠ 0 ∧ M 2 2 ≠ 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hdet : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
    rw [det_blockDiag3 hg] at hdet
    exact ⟨hg, left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet⟩
  · rintro ⟨hbd, hdet2, hlam⟩
    refine ⟨(mkG0 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 2) hdet2 hlam).1,
      (mkG0 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 2) hdet2 hlam).2, ?_⟩
    rcases hbd with ⟨h02, h12, h20, h21⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkG0_val, mkMat3, h02, h12, h20, h21]

lemma continuous_mkMat3 {α : Type} [TopologicalSpace α]
    {f00 f01 f10 f11 flam : α → ℂ}
    (h00 : Continuous f00) (h01 : Continuous f01) (h10 : Continuous f10)
    (h11 : Continuous f11) (hlam : Continuous flam) :
    Continuous (fun x => mkMat3 (f00 x) (f01 x) (f10 x) (f11 x) (flam x)) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact continuous_const
  · exact h10
  · exact h11
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact hlam

lemma isConnected_G0 : IsConnectedLinearAlgGroup G0 := by
  constructor
  · refine ⟨{MvPolynomial.X (Sum.inl (0, 2)), MvPolynomial.X (Sum.inl (1, 2)),
      MvPolynomial.X (Sum.inl (2, 0)), MvPolynomial.X (Sum.inl (2, 1))}, ?_⟩
    intro g
    change isBlockDiag3 g.1 ↔ _
    simp [isBlockDiag3, glCoords]
  · apply IsPathConnected.isConnected
    refine ⟨1, (mem_G0MatSet_iff 1).mpr (by simp [isBlockDiag3]), ?_⟩
    intro M hM
    rcases (mem_G0MatSet_iff M).mp hM with ⟨hbd, hdet2, hlam⟩
    have hM_eq : M = mkMat3 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 2) := by
      rcases hbd with ⟨h02, h12, h20, h21⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkMat3, h02, h12, h20, h21]
    have h1_eq : (1 : Matrix (Fin 3) (Fin 3) ℂ) = mkMat3 1 0 0 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkMat3]
    have join_diag : ∀ (d1 d2 lam : ℂ), d1 ≠ 0 → d2 ≠ 0 → lam ≠ 0 →
        JoinedIn G0MatSet 1 (mkMat3 d1 0 0 d2 lam) := by
      intro d1 d2 lam hd1 hd2 hlam'
      rcases joinedIn_complex_ne_zero d1 hd1 with ⟨γ1, hγ1⟩
      rcases joinedIn_complex_ne_zero d2 hd2 with ⟨γ2, hγ2⟩
      rcases joinedIn_complex_ne_zero lam hlam' with ⟨γ3, hγ3⟩
      refine ⟨{ toFun := fun t => mkMat3 (γ1 t) 0 0 (γ2 t) (γ3 t)
                continuous_toFun := continuous_mkMat3 γ1.continuous continuous_const
                  continuous_const γ2.continuous γ3.continuous
                source' := by rw [h1_eq]; simp
                target' := by simp }, ?_⟩
      intro t
      rw [mem_G0MatSet_iff]
      refine ⟨isBlockDiag3_mkMat3 _ _ _ _ _, ?_, hγ3 t⟩
      change γ1 t * γ2 t - 0 * 0 ≠ 0
      simpa using mul_ne_zero (hγ1 t) (hγ2 t)
    have join_upper : ∀ (b00 b01 b11 lam : ℂ), b00 ≠ 0 → b11 ≠ 0 → lam ≠ 0 →
        JoinedIn G0MatSet (mkMat3 b00 0 0 b11 lam) (mkMat3 b00 b01 0 b11 lam) := by
      intro b00 b01 b11 lam hb00 hb11 hlam'
      refine ⟨{ toFun := fun t => mkMat3 b00 ((t : ℂ) * b01) 0 b11 lam
                continuous_toFun := continuous_mkMat3 continuous_const (by fun_prop)
                  continuous_const continuous_const continuous_const
                source' := by simp
                target' := by simp }, ?_⟩
      intro t
      rw [mem_G0MatSet_iff]
      refine ⟨isBlockDiag3_mkMat3 _ _ _ _ _, ?_, hlam'⟩
      change b00 * b11 - ((t : ℂ) * b01) * 0 ≠ 0
      simpa using mul_ne_zero hb00 hb11
    have join_from_nonzero_00 : ∀ (a00 a01 a10 a11 lam : ℂ),
        a00 ≠ 0 → a00 * a11 - a01 * a10 ≠ 0 → lam ≠ 0 →
        JoinedIn G0MatSet 1 (mkMat3 a00 a01 a10 a11 lam) := by
      intro a00 a01 a10 a11 lam ha00 hdet' hlam'
      let u11 := a11 - (a10 / a00) * a01
      have hu11 : u11 ≠ 0 := by
        intro h
        apply hdet'
        have : a00 * u11 = a00 * a11 - a01 * a10 := by
          dsimp [u11]; field_simp [ha00]
        rw [← this, h, mul_zero]
      have h1 := join_diag a00 u11 lam ha00 hu11 hlam'
      have h2 := join_upper a00 a01 u11 lam ha00 hu11 hlam'
      have h3 : JoinedIn G0MatSet (mkMat3 a00 a01 0 u11 lam)
          (mkMat3 a00 a01 a10 a11 lam) := by
        refine ⟨{ toFun := fun t =>
                    mkMat3 a00 a01 ((t : ℂ) * a10) (u11 + (t : ℂ) * ((a10 / a00) * a01)) lam
                  continuous_toFun := continuous_mkMat3 continuous_const continuous_const
                    (by fun_prop) (by fun_prop) continuous_const
                  source' := by simp
                  target' := by simp [u11] }, ?_⟩
        intro t
        rw [mem_G0MatSet_iff]
        refine ⟨isBlockDiag3_mkMat3 _ _ _ _ _, ?_, hlam'⟩
        change a00 * (u11 + (t : ℂ) * ((a10 / a00) * a01)) - a01 * ((t : ℂ) * a10) ≠ 0
        have hcalc : a00 * (u11 + (t : ℂ) * (a10 / a00 * a01)) - a01 * ((t : ℂ) * a10) =
            a00 * a11 - a01 * a10 := by
          dsimp [u11]; field_simp [ha00]; ring
        rw [hcalc]
        exact hdet'
      exact (h1.trans h2).trans h3
    rw [hM_eq]
    by_cases h00 : M 0 0 ≠ 0
    · exact join_from_nonzero_00 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 2) h00 hdet2 hlam
    · push Not at h00
      have h10 : M 1 0 ≠ 0 := by
        intro h10
        apply hdet2
        rw [h00, h10]; ring
      have hdet_sh : M 1 0 * M 1 1 - (M 0 1 + M 1 1) * M 1 0 ≠ 0 := by
        have : M 1 0 * M 1 1 - (M 0 1 + M 1 1) * M 1 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
          rw [h00]; ring
        rwa [this]
      have h1 := join_from_nonzero_00 (M 1 0) (M 0 1 + M 1 1) (M 1 0) (M 1 1) (M 2 2)
        h10 hdet_sh hlam
      have h2 : JoinedIn G0MatSet
          (mkMat3 (M 1 0) (M 0 1 + M 1 1) (M 1 0) (M 1 1) (M 2 2))
          (mkMat3 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 2)) := by
        refine ⟨{ toFun := fun t =>
                    mkMat3 ((1 - (t : ℂ)) * M 1 0) (M 0 1 + (1 - (t : ℂ)) * M 1 1)
                      (M 1 0) (M 1 1) (M 2 2)
                  continuous_toFun := continuous_mkMat3 (by fun_prop) (by fun_prop)
                    continuous_const continuous_const continuous_const
                  source' := by simp
                  target' := by simp [h00] }, ?_⟩
        intro t
        rw [mem_G0MatSet_iff]
        refine ⟨isBlockDiag3_mkMat3 _ _ _ _ _, ?_, hlam⟩
        change (1 - (t : ℂ)) * M 1 0 * M 1 1 -
          (M 0 1 + (1 - (t : ℂ)) * M 1 1) * M 1 0 ≠ 0
        have hcalc : (1 - (t : ℂ)) * M 1 0 * M 1 1 -
            (M 0 1 + (1 - (t : ℂ)) * M 1 1) * M 1 0 =
            M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
          rw [h00]; ring
        rw [hcalc]
        exact hdet2
      exact h1.trans h2

/-! ### Section 3: The algebraic action `act0 : G0 → affineLocus I0 → affineLocus I0` -/

lemma g0_det2_ne_zero (g : G0) :
    g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 ≠ 0 := by
  have hdet : g.1.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.1.1).mp g.1.isUnit).ne_zero
  rw [det_blockDiag3 g.2] at hdet
  exact left_ne_zero_of_mul hdet

lemma g0_lam_ne_zero (g : G0) : g.1.1 2 2 ≠ 0 := by
  have hdet : g.1.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.1.1).mp g.1.isUnit).ne_zero
  rw [det_blockDiag3 g.2] at hdet
  exact right_ne_zero_of_mul hdet

lemma g0_invDet2 (g : G0) :
    g.1.1 2 2 * g.1.1.det⁻¹ = (g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0)⁻¹ := by
  rw [det_blockDiag3 g.2]
  have h1 := g0_det2_ne_zero g
  have h2 := g0_lam_ne_zero g
  field_simp [h1, h2]

def mkVec6 (z0 z1 z2 z3 z4 z5 : ℂ) : Fin 6 → ℂ :=
  fun k =>
    match k with
    | 0 => z0
    | 1 => z1
    | 2 => z2
    | 3 => z3
    | 4 => z4
    | 5 => z5

lemma ext_fin6 {u v : Fin 6 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v := by
  ext k; fin_cases k <;> assumption

noncomputable def act0Fun (g : G0) (z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let g00 := g.1.1 0 0
  let g01 := g.1.1 0 1
  let g10 := g.1.1 1 0
  let g11 := g.1.1 1 1
  let lam := g.1.1 2 2
  let det2 := g00 * g11 - g01 * g10
  let invD := lam * g.1.1.det⁻¹
  let d := z 0; let x := z 1; let y := z 2; let a := z 3; let b := z 4; let c := z 5
  mkVec6
    (det2 ^ 2 * d)
    (lam * (g00 * x + g01 * y))
    (lam * (g10 * x + g11 * y))
    (invD ^ 2 * (g11 ^ 2 * a - 2 * g11 * g10 * b + g10 ^ 2 * c))
    (invD ^ 2 * (-g11 * g01 * a + (g00 * g11 + g01 * g10) * b - g00 * g10 * c))
    (invD ^ 2 * (g01 ^ 2 * a - 2 * g01 * g00 * b + g00 ^ 2 * c))

lemma act0Fun_mem (g : G0) (z : affineLocus I0) : act0Fun g z.1 ∈ affineLocus I0 := by
  rw [mem_affineLocus_I0]
  have hz := mem_affineLocus_I0.mp z.2
  have hinv := g0_invDet2 g
  have hd2 := g0_det2_ne_zero g
  dsimp only [act0Fun, mkVec6]
  rw [hinv]
  have hkey : ((g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0) ^ 2 * z.1 0) *
      (((g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0)⁻¹ ^ 2 *
          (g.1.1 1 1 ^ 2 * z.1 3 - 2 * g.1.1 1 1 * g.1.1 1 0 * z.1 4 + g.1.1 1 0 ^ 2 * z.1 5)) *
        ((g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0)⁻¹ ^ 2 *
          (g.1.1 0 1 ^ 2 * z.1 3 - 2 * g.1.1 0 1 * g.1.1 0 0 * z.1 4 + g.1.1 0 0 ^ 2 * z.1 5)) -
        ((g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0)⁻¹ ^ 2 *
          (-g.1.1 1 1 * g.1.1 0 1 * z.1 3 +
            (g.1.1 0 0 * g.1.1 1 1 + g.1.1 0 1 * g.1.1 1 0) * z.1 4 -
            g.1.1 0 0 * g.1.1 1 0 * z.1 5)) ^ 2) =
      z.1 0 * (z.1 3 * z.1 5 - z.1 4 ^ 2) := by
    field_simp [hd2]
    ring
  rw [hkey, hz]

noncomputable def act0 (g : G0) (z : affineLocus I0) : affineLocus I0 :=
  ⟨act0Fun g z.1, act0Fun_mem g z⟩

lemma qForm_act0 (g : G0) (z : Fin 6 → ℂ) :
    let w := act0Fun g z
    w 3 * w 1 ^ 2 + 2 * w 4 * w 1 * w 2 + w 5 * w 2 ^ 2 =
      g.1.1 2 2 ^ 2 * (z 3 * z 1 ^ 2 + 2 * z 4 * z 1 * z 2 + z 5 * z 2 ^ 2) := by
  have hinv := g0_invDet2 g
  have hd2 := g0_det2_ne_zero g
  dsimp only [act0Fun, mkVec6]
  rw [hinv]
  field_simp [hd2]
  ring

lemma isAlgebraicAction_act0 : IsAlgebraicAction G0 I0 act0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [act0, act0Fun, mkVec6]
  · intro g₁ g₂ z
    apply Subtype.ext
    have hbd₁ := g₁.2; rcases hbd₁ with ⟨a02, a12, a20, a21⟩
    have hbd₂ := g₂.2; rcases hbd₂ with ⟨b02, b12, b20, b21⟩
    have hinv₁ := g0_invDet2 g₁
    have hinv₂ := g0_invDet2 g₂
    have hinv₁₂ := g0_invDet2 (g₁ * g₂)
    have hd₁ := g0_det2_ne_zero g₁
    have hd₂ := g0_det2_ne_zero g₂
    have hm00 : (g₁ * g₂).1.1 0 0 = g₁.1.1 0 0 * g₂.1.1 0 0 + g₁.1.1 0 1 * g₂.1.1 1 0 := by
      change (g₁.1.1 * g₂.1.1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, a02, b20]
    have hm01 : (g₁ * g₂).1.1 0 1 = g₁.1.1 0 0 * g₂.1.1 0 1 + g₁.1.1 0 1 * g₂.1.1 1 1 := by
      change (g₁.1.1 * g₂.1.1) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, a02, b21]
    have hm10 : (g₁ * g₂).1.1 1 0 = g₁.1.1 1 0 * g₂.1.1 0 0 + g₁.1.1 1 1 * g₂.1.1 1 0 := by
      change (g₁.1.1 * g₂.1.1) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, a12, b20]
    have hm11 : (g₁ * g₂).1.1 1 1 = g₁.1.1 1 0 * g₂.1.1 0 1 + g₁.1.1 1 1 * g₂.1.1 1 1 := by
      change (g₁.1.1 * g₂.1.1) 1 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, a12, b21]
    have hm22 : (g₁ * g₂).1.1 2 2 = g₁.1.1 2 2 * g₂.1.1 2 2 := by
      change (g₁.1.1 * g₂.1.1) 2 2 = _
      simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, b02, b12]
    have hd₁₂ : (g₁ * g₂).1.1 0 0 * (g₁ * g₂).1.1 1 1 -
        (g₁ * g₂).1.1 0 1 * (g₁ * g₂).1.1 1 0 =
        (g₁.1.1 0 0 * g₁.1.1 1 1 - g₁.1.1 0 1 * g₁.1.1 1 0) *
          (g₂.1.1 0 0 * g₂.1.1 1 1 - g₂.1.1 0 1 * g₂.1.1 1 0) := by
      rw [hm00, hm01, hm10, hm11]; ring
    ext k
    fin_cases k
    · dsimp only [act0, act0Fun, mkVec6]; rw [hd₁₂]; ring
    · dsimp only [act0, act0Fun, mkVec6]; rw [hm00, hm01, hm22]; ring
    · dsimp only [act0, act0Fun, mkVec6]; rw [hm10, hm11, hm22]; ring
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hinv₁₂, hinv₁, hinv₂, hd₁₂, hm10, hm11]
      field_simp [hd₁, hd₂]; ring
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hinv₁₂, hinv₁, hinv₂, hd₁₂, hm00, hm01, hm10, hm11]
      field_simp [hd₁, hd₂]; ring
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hinv₁₂, hinv₁, hinv₂, hd₁₂, hm00, hm01]
      field_simp [hd₁, hd₂]; ring
  · let G00 : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inl (0, 0)))
    let G01 : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inl (0, 1)))
    let G10 : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inl (1, 0)))
    let G11 : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inl (1, 1)))
    let Lam : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inl (2, 2)))
    let DetInv : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inl (Sum.inr ()))
    let Det2 := G00 * G11 - G01 * G10
    let InvD := Lam * DetInv
    let D : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (0 : Fin 6))
    let Xv : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (1 : Fin 6))
    let Yv : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (2 : Fin 6))
    let A : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (3 : Fin 6))
    let B : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (4 : Fin 6))
    let C : MvPolynomial (((Fin 3 × Fin 3) ⊕ Unit) ⊕ Fin 6) ℂ :=
      MvPolynomial.X (Sum.inr (5 : Fin 6))
    refine ⟨fun k => match k with
      | 0 => Det2 ^ 2 * D
      | 1 => Lam * (G00 * Xv + G01 * Yv)
      | 2 => Lam * (G10 * Xv + G11 * Yv)
      | 3 => InvD ^ 2 * (G11 ^ 2 * A - 2 * G11 * G10 * B + G10 ^ 2 * C)
      | 4 => InvD ^ 2 * (-G11 * G01 * A + (G00 * G11 + G01 * G10) * B - G00 * G10 * C)
      | 5 => InvD ^ 2 * (G01 ^ 2 * A - 2 * G01 * G00 * B + G00 ^ 2 * C), ?_⟩
    intro g z k
    fin_cases k <;>
      simp [act0, act0Fun, mkVec6, glCoords, G00, G01, G10, G11, Lam, DetInv, Det2, InvD,
        D, Xv, Yv, A, B, C]

/-! ### Section 4: The 3 orbits and their affineness -/

def rep0 : Fin 3 → affineLocus I0 := fun i =>
  match i with
  | 0 => ⟨mkVec6 (-1) 0 0 (-1) 0 1, mem_affineLocus_I0.mpr (by dsimp [mkVec6]; norm_num)⟩
  | 1 => ⟨mkVec6 (-1) 1 1 (-1) 0 1, mem_affineLocus_I0.mpr (by dsimp [mkVec6]; norm_num)⟩
  | 2 => ⟨mkVec6 (-1) 0 1 (-1) 0 1, mem_affineLocus_I0.mpr (by dsimp [mkVec6]; norm_num)⟩

lemma exists_cong_std (a b c : ℂ) (hdet : a * c - b ^ 2 ≠ 0) :
    ∃ (b00 b01 b10 b11 : ℂ),
      b00 * b11 - b01 * b10 ≠ 0 ∧
      -b00 ^ 2 + b10 ^ 2 = a ∧
      -b00 * b01 + b10 * b11 = b ∧
      -b01 ^ 2 + b11 ^ 2 = c := by
  by_cases hc : c ≠ 0
  · rcases IsAlgClosed.exists_eq_mul_self c with ⟨s, hs⟩
    have hs_sq : s ^ 2 = c := by rw [sq, ← hs]
    have hs0 : s ≠ 0 := by intro h; rw [h, zero_mul] at hs; exact hc hs
    rcases IsAlgClosed.exists_eq_mul_self ((b ^ 2 - a * c) / c) with ⟨t, ht⟩
    have ht_sq : t ^ 2 = (b ^ 2 - a * c) / c := by rw [sq, ← ht]
    have ht0 : t ≠ 0 := by
      intro h
      rw [h, zero_mul] at ht
      have hnum : b ^ 2 - a * c = 0 := (div_eq_zero_iff.mp ht).resolve_right hc
      exact hdet (by linear_combination -hnum)
    refine ⟨t, 0, b / s, s, ?_, ?_, ?_, ?_⟩
    · simp; exact ⟨ht0, hs0⟩
    · rw [ht_sq, div_pow, hs_sq]; field_simp [hc]; ring
    · field_simp [hs0]; ring
    · simp [hs_sq]
  · push Not at hc
    by_cases ha : a ≠ 0
    · rcases IsAlgClosed.exists_eq_mul_self a with ⟨s, hs⟩
      have hs_sq : s ^ 2 = a := by rw [sq, ← hs]
      have hs0 : s ≠ 0 := by intro h; rw [h, zero_mul] at hs; exact ha hs
      have hb0 : b ≠ 0 := by intro hb; apply hdet; rw [hc, hb]; ring
      rcases IsAlgClosed.exists_eq_mul_self (b ^ 2 / a) with ⟨t, ht⟩
      have ht_sq : t ^ 2 = b ^ 2 / a := by rw [sq, ← ht]
      have ht0 : t ≠ 0 := by
        intro h; rw [h, zero_mul] at ht
        have : b ^ 2 = 0 := (div_eq_zero_iff.mp ht).resolve_right ha
        exact hb0 (sq_eq_zero_iff.mp this)
      refine ⟨0, t, s, b / s, ?_, ?_, ?_, ?_⟩
      · simp; exact ⟨ht0, hs0⟩
      · simp [hs_sq]
      · field_simp [hs0]; ring
      · rw [ht_sq, div_pow, hs_sq, hc]; field_simp [ha]; ring
    · push Not at ha
      have hb0 : b ≠ 0 := by intro hb; apply hdet; rw [ha, hc, hb]; ring
      rcases IsAlgClosed.exists_eq_mul_self (b / 2) with ⟨s, hs⟩
      have hs_sq : s ^ 2 = b / 2 := by rw [sq, ← hs]
      have hs0 : s ≠ 0 := by
        intro h; rw [h, zero_mul] at hs
        have : b = 0 := by linear_combination 2 * hs
        exact hb0 this
      refine ⟨-s, s, s, s, ?_, ?_, ?_, ?_⟩
      · have : -s * s - s * s = -2 * s ^ 2 := by ring
        rw [this, hs_sq]; intro h; apply hb0; linear_combination -h
      · rw [ha]; ring
      · have : -(-s) * s + s * s = 2 * s ^ 2 := by ring
        rw [this, hs_sq]; ring
      · rw [hc]; ring

lemma orbit_mem_char (z : affineLocus I0) :
    (z ∈ orbitOf act0 (rep0 0) ↔ z.1 1 = 0 ∧ z.1 2 = 0) ∧
    (z ∈ orbitOf act0 (rep0 1) ↔
      (z.1 1 ≠ 0 ∨ z.1 2 ≠ 0) ∧
      z.1 3 * z.1 1 ^ 2 + 2 * z.1 4 * z.1 1 * z.1 2 + z.1 5 * z.1 2 ^ 2 = 0) ∧
    (z ∈ orbitOf act0 (rep0 2) ↔
      z.1 3 * z.1 1 ^ 2 + 2 * z.1 4 * z.1 1 * z.1 2 + z.1 5 * z.1 2 ^ 2 ≠ 0) := by
  have hQ_bring : ∀ w : affineLocus I0, ∃ g : G0,
      (act0 g w).1 3 = -1 ∧ (act0 g w).1 4 = 0 ∧ (act0 g w).1 5 = 1 := by
    intro w
    have hw := mem_affineLocus_I0.mp w.2
    have hdetw : w.1 3 * w.1 5 - w.1 4 ^ 2 ≠ 0 :=
      right_ne_zero_of_mul (by rw [hw]; exact one_ne_zero)
    rcases exists_cong_std (w.1 3) (w.1 4) (w.1 5) hdetw with
      ⟨b00, b01, b10, b11, hbdet, hba, hbb, hbc⟩
    let g := mkG0 b00 b01 b10 b11 1 hbdet one_ne_zero
    have hg_inv := g0_invDet2 g
    refine ⟨g, ?_, ?_, ?_⟩
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hg_inv]; dsimp only [g, mkG0_val, mkMat3]
      rw [← hba, ← hbb, ← hbc]; field_simp [hbdet]; ring
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hg_inv]; dsimp only [g, mkG0_val, mkMat3]
      rw [← hba, ← hbb, ← hbc]; field_simp [hbdet]; ring
    · dsimp only [act0, act0Fun, mkVec6]
      rw [hg_inv]; dsimp only [g, mkG0_val, mkMat3]
      rw [← hba, ← hbb, ← hbc]; field_simp [hbdet]; ring
  have hact_inj_v : ∀ (g : G0) (w : affineLocus I0),
      ((act0 g w).1 1 = 0 ∧ (act0 g w).1 2 = 0) ↔ (w.1 1 = 0 ∧ w.1 2 = 0) := by
    intro g w
    constructor
    · rintro ⟨h1, h2⟩
      have hlam := g0_lam_ne_zero g
      have hd2 := g0_det2_ne_zero g
      dsimp only [act0, act0Fun, mkVec6] at h1 h2
      have h1' : g.1.1 0 0 * w.1 1 + g.1.1 0 1 * w.1 2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left hlam
      have h2' : g.1.1 1 0 * w.1 1 + g.1.1 1 1 * w.1 2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left hlam
      have hx : (g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0) * w.1 1 = 0 := by
        linear_combination g.1.1 1 1 * h1' - g.1.1 0 1 * h2'
      have hy : (g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0) * w.1 2 = 0 := by
        linear_combination -g.1.1 1 0 * h1' + g.1.1 0 0 * h2'
      exact ⟨(mul_eq_zero.mp hx).resolve_left hd2, (mul_eq_zero.mp hy).resolve_left hd2⟩
    · rintro ⟨h1, h2⟩
      simp [act0, act0Fun, mkVec6, h1, h2]
  have hstd_eq : ∀ (w : affineLocus I0),
      w.1 3 = -1 → w.1 4 = 0 → w.1 5 = 1 → w.1 0 = -1 := by
    intro w h3 h4 h5
    have hw := mem_affineLocus_I0.mp w.2
    rw [h3, h4, h5] at hw
    linear_combination -hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact (hact_inj_v g (rep0 0)).mpr ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    rcases hQ_bring z with ⟨g, h3, h4, h5⟩
    have hv := (hact_inj_v g z).mpr ⟨hx, hy⟩
    have h0 := hstd_eq (act0 g z) h3 h4 h5
    have heq : act0 g z = rep0 0 := by
      apply Subtype.ext; ext k
      fin_cases k
      · exact h0
      · exact hv.1
      · exact hv.2
      · exact h3
      · exact h4
      · exact h5
    refine ⟨g⁻¹, ?_⟩
    rw [← heq, ← isAlgebraicAction_act0.2.1, inv_mul_cancel, isAlgebraicAction_act0.1]
  · rintro ⟨g, rfl⟩
    constructor
    · by_contra h
      push Not at h
      have h0 := (hact_inj_v g (rep0 1)).mp h
      exact one_ne_zero h0.1
    · have hq := qForm_act0 g (rep0 1).1
      simpa [act0, rep0, mkVec6] using hq
  · rintro ⟨hv, hq⟩
    rcases hQ_bring z with ⟨g, h3, h4, h5⟩
    let w := act0 g z
    have hw0 := hstd_eq w h3 h4 h5
    have hwv : w.1 1 ≠ 0 ∨ w.1 2 ≠ 0 := by
      by_contra h; push Not at h
      have h0 := (hact_inj_v g z).mp h
      rcases hv with hx | hy
      · exact hx h0.1
      · exact hy h0.2
    have hwq : -(w.1 1) ^ 2 + (w.1 2) ^ 2 = 0 := by
      have h1 := qForm_act0 g z.1
      change w.1 3 * w.1 1 ^ 2 + 2 * w.1 4 * w.1 1 * w.1 2 + w.1 5 * w.1 2 ^ 2 = _ at h1
      rw [h3, h4, h5, hq, mul_zero] at h1
      linear_combination h1
    have hx_ne : w.1 1 ≠ 0 := by
      intro hx
      rw [hx] at hwq
      have hy : w.1 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hwq)
      rcases hwv with h | h <;> contradiction
    have hcases : w.1 2 = w.1 1 ∨ w.1 2 = -w.1 1 := by
      have : (w.1 2 - w.1 1) * (w.1 2 + w.1 1) = 0 := by linear_combination hwq
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hcases with hpos | hneg
    · let g2 := mkG0 1 0 0 1 (w.1 1) (by norm_num) hx_ne
      have heq : act0 g2 (rep0 1) = w := by
        have hinv := g0_invDet2 g2
        apply Subtype.ext; apply ext_fin6
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hw0]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_22]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_10, mkMat3_11, mkMat3_22, hpos]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h3]; norm_num
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h4]; norm_num
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 1 (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h5]; norm_num
      refine ⟨g⁻¹ * g2, ?_⟩
      rw [isAlgebraicAction_act0.2.1, heq]
      change act0 g⁻¹ (act0 g z) = z
      rw [← isAlgebraicAction_act0.2.1, inv_mul_cancel, isAlgebraicAction_act0.1]
    · let g2 := mkG0 1 0 0 (-1) (w.1 1) (by norm_num) hx_ne
      have heq : act0 g2 (rep0 1) = w := by
        have hinv := g0_invDet2 g2
        apply Subtype.ext; apply ext_fin6
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hw0]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_22]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_10, mkMat3_11, mkMat3_22, hneg]; ring
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h3]; norm_num
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h4]; norm_num
        · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
          rw [show g2.1.1 = mkMat3 1 0 0 (-1) (w.1 1) from rfl,
            mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, h5]; norm_num
      refine ⟨g⁻¹ * g2, ?_⟩
      rw [isAlgebraicAction_act0.2.1, heq]
      change act0 g⁻¹ (act0 g z) = z
      rw [← isAlgebraicAction_act0.2.1, inv_mul_cancel, isAlgebraicAction_act0.1]
  · rintro ⟨g, rfl⟩
    have hq := qForm_act0 g (rep0 2).1
    have hlam := g0_lam_ne_zero g
    dsimp only [act0]
    rw [hq]
    have hrep2 : (rep0 2).1 3 * (rep0 2).1 1 ^ 2 +
        2 * (rep0 2).1 4 * (rep0 2).1 1 * (rep0 2).1 2 +
        (rep0 2).1 5 * (rep0 2).1 2 ^ 2 = 1 := by
      dsimp [rep0, mkVec6]; norm_num
    rw [hrep2, mul_one]
    exact pow_ne_zero 2 hlam
  · intro hq
    rcases hQ_bring z with ⟨g, h3, h4, h5⟩
    let w := act0 g z
    have hw0 := hstd_eq w h3 h4 h5
    have hwq_ne : -(w.1 1) ^ 2 + (w.1 2) ^ 2 ≠ 0 := by
      have h1 := qForm_act0 g z.1
      change w.1 3 * w.1 1 ^ 2 + 2 * w.1 4 * w.1 1 * w.1 2 + w.1 5 * w.1 2 ^ 2 = _ at h1
      rw [h3, h4, h5] at h1
      have h2 : -(w.1 1) ^ 2 + (w.1 2) ^ 2 =
          g.1.1 2 2 ^ 2 *
            (z.1 3 * z.1 1 ^ 2 + 2 * z.1 4 * z.1 1 * z.1 2 + z.1 5 * z.1 2 ^ 2) := by
        linear_combination h1
      rw [h2]
      exact mul_ne_zero (pow_ne_zero 2 (g0_lam_ne_zero g)) hq
    rcases IsAlgClosed.exists_eq_mul_self (-(w.1 1) ^ 2 + (w.1 2) ^ 2) with ⟨lam, hlam_eq⟩
    have hlam_sq : lam ^ 2 = -(w.1 1) ^ 2 + (w.1 2) ^ 2 := by rw [sq, ← hlam_eq]
    have hlam0 : lam ≠ 0 := by
      intro h; rw [h, zero_mul] at hlam_eq; exact hwq_ne hlam_eq
    have hdetA : (w.1 2 / lam) * (w.1 2 / lam) - (w.1 1 / lam) * (w.1 1 / lam) = 1 := by
      field_simp [hlam0]; linear_combination -hlam_sq
    let g2 := mkG0 (w.1 2 / lam) (w.1 1 / lam) (w.1 1 / lam) (w.1 2 / lam) lam
      (by rw [hdetA]; exact one_ne_zero) hlam0
    have heq : act0 g2 (rep0 2) = w := by
      have hinv := g0_invDet2 g2
      have hg2 : g2.1.1 =
          mkMat3 (w.1 2 / lam) (w.1 1 / lam) (w.1 1 / lam) (w.1 2 / lam) lam := rfl
      apply Subtype.ext; apply ext_fin6
      · dsimp only [act0, act0Fun, mkVec6, rep0]
        rw [hg2, mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hdetA, hw0]; ring
      · dsimp only [act0, act0Fun, mkVec6, rep0]
        rw [hg2, mkMat3_00, mkMat3_01, mkMat3_22]; field_simp [hlam0]; ring
      · dsimp only [act0, act0Fun, mkVec6, rep0]
        rw [hg2, mkMat3_10, mkMat3_11, mkMat3_22]; field_simp [hlam0]; ring
      · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
        rw [hg2, mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hdetA, h3]
        field_simp [hlam0]; linear_combination hlam_sq
      · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
        rw [hg2, mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hdetA, h4]; ring
      · dsimp only [act0, act0Fun, mkVec6, rep0]; rw [hinv]
        rw [hg2, mkMat3_00, mkMat3_01, mkMat3_10, mkMat3_11, hdetA, h5]
        field_simp [hlam0]; linear_combination -hlam_sq
    refine ⟨g⁻¹ * g2, ?_⟩
    rw [isAlgebraicAction_act0.2.1, heq]
    change act0 g⁻¹ (act0 g z) = z
    rw [← isAlgebraicAction_act0.2.1, inv_mul_cancel, isAlgebraicAction_act0.1]

lemma isFiniteOrbitDecomposition_rep0 : IsFiniteOrbitDecomposition act0 rep0 := by
  constructor
  · intro z
    by_cases hq : z.1 3 * z.1 1 ^ 2 + 2 * z.1 4 * z.1 1 * z.1 2 + z.1 5 * z.1 2 ^ 2 = 0
    · by_cases hv : z.1 1 = 0 ∧ z.1 2 = 0
      · exact ⟨0, (orbit_mem_char z).1.mpr hv⟩
      · refine ⟨1, (orbit_mem_char z).2.1.mpr ⟨?_, hq⟩⟩
        by_contra h; push Not at h; exact hv h
    · exact ⟨2, (orbit_mem_char z).2.2.mpr hq⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change rep0 1 ∉ orbitOf act0 (rep0 0)
      rw [(orbit_mem_char (rep0 1)).1]; simp [rep0, mkVec6]
    · change rep0 2 ∉ orbitOf act0 (rep0 0)
      rw [(orbit_mem_char (rep0 2)).1]; simp [rep0, mkVec6]
    · change rep0 0 ∉ orbitOf act0 (rep0 1)
      rw [(orbit_mem_char (rep0 0)).2.1]; simp [rep0, mkVec6]
    · exact (hij rfl).elim
    · change rep0 2 ∉ orbitOf act0 (rep0 1)
      rw [(orbit_mem_char (rep0 2)).2.1]; simp [rep0, mkVec6]
    · change rep0 0 ∉ orbitOf act0 (rep0 2)
      rw [(orbit_mem_char (rep0 0)).2.2]; simp [rep0, mkVec6]
    · change rep0 1 ∉ orbitOf act0 (rep0 2)
      rw [(orbit_mem_char (rep0 1)).2.2]; simp [rep0, mkVec6]
    · exact (hij rfl).elim

lemma isAffine_orbit0 : IsAffineSubvariety (orbitOf act0 (rep0 0)) := by
  let J : Ideal (MvPolynomial (Fin 6) ℂ) := Ideal.span {p0, MvPolynomial.X 1, MvPolynomial.X 2}
  have hmem : ∀ z : Fin 6 → ℂ, z ∈ affineLocus J ↔
      z 0 * (z 3 * z 5 - z 4 ^ 2) = 1 ∧ z 1 = 0 ∧ z 2 = 0 := by
    intro z
    constructor
    · intro hz
      have h0 := hz p0 (Ideal.subset_span (by simp))
      have h1 := hz (MvPolynomial.X 1) (Ideal.subset_span (by simp))
      have h2 := hz (MvPolynomial.X 2) (Ideal.subset_span (by simp))
      simp [p0] at h0 h1 h2
      exact ⟨sub_eq_zero.mp h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ p hp
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hp
      intro q hq
      rcases hq with rfl | rfl | rfl <;> simp [p0, h0, h1, h2]
  refine ⟨6, J,
    fun x => ⟨x.1.1, (hmem x.1.1).mpr
      ⟨mem_affineLocus_I0.mp x.1.2, (orbit_mem_char x.1).1.mp x.2⟩⟩,
    fun y => ⟨⟨y.1, mem_affineLocus_I0.mpr ((hmem y.1).mp y.2).1⟩,
      (orbit_mem_char _).1.mpr ((hmem y.1).mp y.2).2⟩,
    fun _ => rfl, fun _ => rfl,
    ⟨fun k => MvPolynomial.X k, fun _ _ => by simp⟩,
    ⟨1, fun _ j => MvPolynomial.X j, fun _ => 1,
      fun _ => ⟨0, by simp⟩, fun _ _ _ _ => by simp⟩⟩

def mkVec7 (z : Fin 6 → ℂ) (w6 : ℂ) : Fin 7 → ℂ :=
  fun j => if h : j.1 < 6 then z ⟨j.1, h⟩ else w6

lemma isAffine_orbit2 : IsAffineSubvariety (orbitOf act0 (rep0 2)) := by
  let p7 : MvPolynomial (Fin 7) ℂ :=
    MvPolynomial.X 0 * (MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2) - 1
  let q7 : MvPolynomial (Fin 7) ℂ :=
    MvPolynomial.X 6 * (MvPolynomial.X 3 * MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 4 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 5 * MvPolynomial.X 2 ^ 2) - 1
  let J : Ideal (MvPolynomial (Fin 7) ℂ) := Ideal.span {p7, q7}
  let q6 : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 4 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 5 * MvPolynomial.X 2 ^ 2
  have hmem : ∀ w : Fin 7 → ℂ, w ∈ affineLocus J ↔
      w 0 * (w 3 * w 5 - w 4 ^ 2) = 1 ∧
      w 6 * (w 3 * w 1 ^ 2 + 2 * w 4 * w 1 * w 2 + w 5 * w 2 ^ 2) = 1 := by
    intro w
    constructor
    · intro hw
      have h0 := hw p7 (Ideal.subset_span (by simp))
      have h1 := hw q7 (Ideal.subset_span (by simp))
      simp [p7, q7] at h0 h1
      exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
    · rintro ⟨h0, h1⟩ p hp
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hp
      intro r hr
      rcases hr with rfl | rfl <;> simp [p7, q7, h0, h1]
  let φ : orbitOf act0 (rep0 2) → affineLocus J := fun x =>
    ⟨mkVec7 x.1.1
      (x.1.1 3 * x.1.1 1 ^ 2 + 2 * x.1.1 4 * x.1.1 1 * x.1.1 2 + x.1.1 5 * x.1.1 2 ^ 2)⁻¹, by
      rw [hmem]
      have hq : x.1.1 3 * x.1.1 1 ^ 2 + 2 * x.1.1 4 * x.1.1 1 * x.1.1 2 +
          x.1.1 5 * x.1.1 2 ^ 2 ≠ 0 := (orbit_mem_char x.1).2.2.mp x.2
      exact ⟨mem_affineLocus_I0.mp x.1.2, inv_mul_cancel₀ hq⟩⟩
  let ψ : affineLocus J → orbitOf act0 (rep0 2) := fun y =>
    ⟨⟨fun k : Fin 6 => y.1 k.castSucc,
      mem_affineLocus_I0.mpr ((hmem y.1).mp y.2).1⟩,
      (orbit_mem_char _).2.2.mpr (by
        have h := ((hmem y.1).mp y.2).2
        exact right_ne_zero_of_mul (a := y.1 6) (by
          change y.1 6 * (y.1 3 * y.1 1 ^ 2 + 2 * y.1 4 * y.1 1 * y.1 2 + y.1 5 * y.1 2 ^ 2) ≠ 0
          rw [h]; exact one_ne_zero))⟩
  refine ⟨7, J, φ, ψ, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext; ext k
    fin_cases k <;> rfl
  · intro y
    apply Subtype.ext; ext j
    have hy := ((hmem y.1).mp y.2).2
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (y.1 3 * y.1 1 ^ 2 + 2 * y.1 4 * y.1 1 * y.1 2 + y.1 5 * y.1 2 ^ 2)⁻¹ = y.1 6
      have hq : y.1 3 * y.1 1 ^ 2 + 2 * y.1 4 * y.1 1 * y.1 2 + y.1 5 * y.1 2 ^ 2 ≠ 0 :=
        right_ne_zero_of_mul (by rw [hy]; exact one_ne_zero)
      apply mul_right_cancel₀ hq
      rw [inv_mul_cancel₀ hq, hy]
  · exact ⟨fun k => MvPolynomial.X k.castSucc, fun _ _ => by simp [ψ]⟩
  · refine ⟨1,
      fun _ j => if h : j.1 < 6 then MvPolynomial.X ⟨j.1, h⟩ * q6 else 1,
      fun _ => q6,
      fun x => ⟨0, by simpa [q6] using (orbit_mem_char x.1).2.2.mp x.2⟩,
      ?_⟩
    intro l x hne j
    fin_cases j
    · simp [φ, mkVec7, q6]
    · simp [φ, mkVec7, q6]
    · simp [φ, mkVec7, q6]
    · simp [φ, mkVec7, q6]
    · simp [φ, mkVec7, q6]
    · simp [φ, mkVec7, q6]
    · dsimp only [φ, mkVec7]
      have hq : x.1.1 3 * x.1.1 1 ^ 2 + 2 * x.1.1 4 * x.1.1 1 * x.1.1 2 +
          x.1.1 5 * x.1.1 2 ^ 2 ≠ 0 := by simpa [q6] using hne
      simpa [q6] using inv_mul_cancel₀ hq

def mkVec8 (z : Fin 6 → ℂ) (w6 w7 : ℂ) : Fin 8 → ℂ :=
  fun j =>
    match j with
    | 0 => z 0
    | 1 => z 1
    | 2 => z 2
    | 3 => z 3
    | 4 => z 4
    | 5 => z 5
    | 6 => w6
    | 7 => w7

def trunc6 (w : Fin 8 → ℂ) : Fin 6 → ℂ :=
  mkVec6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

lemma isAffine_orbit1 : IsAffineSubvariety (orbitOf act0 (rep0 1)) := by
  let p8 : MvPolynomial (Fin 8) ℂ :=
    MvPolynomial.X 0 * (MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 ^ 2) - 1
  let qv8 : MvPolynomial (Fin 8) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 4 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 5 * MvPolynomial.X 2 ^ 2
  let qu8 : MvPolynomial (Fin 8) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 6 ^ 2 +
      2 * MvPolynomial.X 4 * MvPolynomial.X 6 * MvPolynomial.X 7 +
      MvPolynomial.X 5 * MvPolynomial.X 7 ^ 2
  let buv8 : MvPolynomial (Fin 8) ℂ :=
    MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 6 +
      MvPolynomial.X 4 * (MvPolynomial.X 1 * MvPolynomial.X 7 +
        MvPolynomial.X 2 * MvPolynomial.X 6) +
      MvPolynomial.X 5 * MvPolynomial.X 2 * MvPolynomial.X 7 - 1
  let J : Ideal (MvPolynomial (Fin 8) ℂ) := Ideal.span {p8, qv8, qu8, buv8}
  have hmem : ∀ w : Fin 8 → ℂ, w ∈ affineLocus J ↔
      w 0 * (w 3 * w 5 - w 4 ^ 2) = 1 ∧
      w 3 * w 1 ^ 2 + 2 * w 4 * w 1 * w 2 + w 5 * w 2 ^ 2 = 0 ∧
      w 3 * w 6 ^ 2 + 2 * w 4 * w 6 * w 7 + w 5 * w 7 ^ 2 = 0 ∧
      w 3 * w 1 * w 6 + w 4 * (w 1 * w 7 + w 2 * w 6) + w 5 * w 2 * w 7 = 1 := by
    intro w
    constructor
    · intro hw
      have h0 := hw p8 (Ideal.subset_span (by simp))
      have h1 := hw qv8 (Ideal.subset_span (by simp))
      have h2 := hw qu8 (Ideal.subset_span (by simp))
      have h3 := hw buv8 (Ideal.subset_span (by simp))
      simp [p8, qv8, qu8, buv8] at h0 h1 h2 h3
      exact ⟨sub_eq_zero.mp h0, h1, h2, sub_eq_zero.mp h3⟩
    · rintro ⟨h0, h1, h2, h3⟩ p hp
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hp
      intro r hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [p8, qv8, qu8, buv8, h0, h1, h2, h3]
  let rVal (z : Fin 6 → ℂ) : ℂ :=
    if z 1 ≠ 0 then z 5 * z 1 * z 0 / (2 * z 1 ^ 2)
    else -(z 3 * z 1 + 2 * z 4 * z 2) * z 0 / (2 * z 2 ^ 2)
  let sVal (z : Fin 6 → ℂ) : ℂ :=
    if z 1 ≠ 0 then -(z 5 * z 2 + 2 * z 4 * z 1) * z 0 / (2 * z 1 ^ 2)
    else z 3 * z 2 * z 0 / (2 * z 2 ^ 2)
  have hrs_eq_x : ∀ z : orbitOf act0 (rep0 1), z.1.1 1 ≠ 0 →
      rVal z.1.1 * (2 * z.1.1 1 ^ 2) = z.1.1 5 * z.1.1 1 * z.1.1 0 ∧
      sVal z.1.1 * (2 * z.1.1 1 ^ 2) =
        -(z.1.1 5 * z.1.1 2 + 2 * z.1.1 4 * z.1.1 1) * z.1.1 0 := by
    intro z hx
    have h2x : (2 : ℂ) * z.1.1 1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
    simp only [rVal, sVal, if_pos hx]
    exact ⟨div_mul_cancel₀ _ h2x, div_mul_cancel₀ _ h2x⟩
  have hrs_eq_y : ∀ z : orbitOf act0 (rep0 1), z.1.1 2 ≠ 0 →
      rVal z.1.1 * (2 * z.1.1 2 ^ 2) =
        -(z.1.1 3 * z.1.1 1 + 2 * z.1.1 4 * z.1.1 2) * z.1.1 0 ∧
      sVal z.1.1 * (2 * z.1.1 2 ^ 2) = z.1.1 3 * z.1.1 2 * z.1.1 0 := by
    intro z hy
    have h2y : (2 : ℂ) * z.1.1 2 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy)
    have hq := ((orbit_mem_char z.1).2.1.mp z.2).2
    by_cases hx : z.1.1 1 ≠ 0
    · simp only [rVal, sVal, if_pos hx]
      constructor
      · field_simp [hx]
        linear_combination z.1.1 0 * hq
      · field_simp [hx]
        linear_combination -z.1.1 0 * hq
    · simp only [rVal, sVal, if_neg hx]
      exact ⟨div_mul_cancel₀ _ h2y, div_mul_cancel₀ _ h2y⟩
  let φ : orbitOf act0 (rep0 1) → affineLocus J := fun z =>
    ⟨mkVec8 z.1.1 (rVal z.1.1) (sVal z.1.1), by
      rw [hmem]
      have hd := mem_affineLocus_I0.mp z.1.2
      have hchar := (orbit_mem_char z.1).2.1.mp z.2
      refine ⟨hd, hchar.2, ?_, ?_⟩
      · by_cases hx : z.1.1 1 ≠ 0
        · dsimp only [mkVec8, rVal, sVal]; rw [if_pos hx, if_pos hx]
          have h2x : (2 : ℂ) * z.1.1 1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
          field_simp [h2x]
          linear_combination z.1.1 5 ^ 2 * z.1.1 0 ^ 2 * hchar.2
        · push Not at hx
          have hy : z.1.1 2 ≠ 0 := hchar.1.resolve_left (not_not.mpr hx)
          dsimp only [mkVec8, rVal, sVal]
          rw [if_neg (not_not.mpr hx), if_neg (not_not.mpr hx)]
          have h2y : (2 : ℂ) * z.1.1 2 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy)
          have hc0 : z.1.1 5 = 0 := by
            rw [hx] at hchar
            have hcy : z.1.1 5 * z.1.1 2 ^ 2 = 0 := by linear_combination hchar.2
            exact (mul_eq_zero.mp hcy).resolve_right (pow_ne_zero 2 hy)
          rw [hx, hc0]
          field_simp [h2y]; ring
      · by_cases hx : z.1.1 1 ≠ 0
        · dsimp only [mkVec8, rVal, sVal]; rw [if_pos hx, if_pos hx]
          have h2x : (2 : ℂ) * z.1.1 1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
          field_simp [h2x]
          linear_combination 2 * z.1.1 1 ^ 2 * hd - z.1.1 5 * z.1.1 0 * hchar.2
        · push Not at hx
          have hy : z.1.1 2 ≠ 0 := hchar.1.resolve_left (not_not.mpr hx)
          dsimp only [mkVec8, rVal, sVal]
          rw [if_neg (not_not.mpr hx), if_neg (not_not.mpr hx)]
          have h2y : (2 : ℂ) * z.1.1 2 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy)
          have hc0 : z.1.1 5 = 0 := by
            rw [hx] at hchar
            have hcy : z.1.1 5 * z.1.1 2 ^ 2 = 0 := by linear_combination hchar.2
            exact (mul_eq_zero.mp hcy).resolve_right (pow_ne_zero 2 hy)
          rw [hx, hc0]
          field_simp [h2y]
          rw [hc0] at hd
          linear_combination 2 * z.1.1 2 ^ 2 * hd⟩
  let ψ : affineLocus J → orbitOf act0 (rep0 1) := fun y =>
    ⟨⟨trunc6 y.1, mem_affineLocus_I0.mpr ((hmem y.1).mp y.2).1⟩,
      (orbit_mem_char _).2.1.mpr ⟨by
        by_contra hv; push Not at hv
        have hb := ((hmem y.1).mp y.2).2.2.2
        change y.1 1 = 0 ∧ y.1 2 = 0 at hv
        rw [hv.1, hv.2] at hb
        norm_num at hb,
        ((hmem y.1).mp y.2).2.1⟩⟩
  refine ⟨8, J, φ, ψ, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext; apply ext_fin6 <;> rfl
  · intro y
    rcases (hmem y.1).mp y.2 with ⟨hd, hqv, hqu, hbuv⟩
    have hv : y.1 1 ≠ 0 ∨ y.1 2 ≠ 0 := by
      by_contra h; push Not at h
      rw [h.1, h.2] at hbuv; norm_num at hbuv
    have h67 : rVal (trunc6 y.1) = y.1 6 ∧ sVal (trunc6 y.1) = y.1 7 := by
      by_cases hx : y.1 1 ≠ 0
      · have h2x : (2 : ℂ) * y.1 1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
        have h1 : (y.1 4 * y.1 1 + y.1 5 * y.1 2) ^ 2 =
            -(y.1 3 * y.1 5 - y.1 4 ^ 2) * y.1 1 ^ 2 := by
          linear_combination y.1 5 * hqv
        have h2 : (y.1 4 * y.1 1 + y.1 5 * y.1 2) *
            (y.1 1 * y.1 7 - y.1 2 * y.1 6) = y.1 1 := by
          linear_combination y.1 1 * hbuv - y.1 6 * hqv
        have hr_id : 2 * y.1 1 * (y.1 3 * y.1 5 - y.1 4 ^ 2) * y.1 6 = y.1 5 := by
          have h5 : (y.1 4 * y.1 1 + y.1 5 * y.1 2) ^ 2 *
              (y.1 1 ^ 2 *
                (y.1 3 * y.1 6 ^ 2 + 2 * y.1 4 * y.1 6 * y.1 7 + y.1 5 * y.1 7 ^ 2)) =
              (y.1 4 * y.1 1 + y.1 5 * y.1 2) ^ 2 * y.1 6 ^ 2 *
                (y.1 3 * y.1 1 ^ 2 + 2 * y.1 4 * y.1 1 * y.1 2 + y.1 5 * y.1 2 ^ 2) +
              2 * y.1 6 * (y.1 4 * y.1 1 + y.1 5 * y.1 2) ^ 2 *
                ((y.1 4 * y.1 1 + y.1 5 * y.1 2) * (y.1 1 * y.1 7 - y.1 2 * y.1 6)) +
              y.1 5 *
                ((y.1 4 * y.1 1 + y.1 5 * y.1 2) * (y.1 1 * y.1 7 - y.1 2 * y.1 6)) ^ 2 := by
            ring
          rw [hqu, mul_zero, mul_zero, hqv, mul_zero, zero_add, h2, h1] at h5
          have h6 : y.1 1 ^ 2 *
              (y.1 5 - 2 * y.1 1 * (y.1 3 * y.1 5 - y.1 4 ^ 2) * y.1 6) = 0 := by
            linear_combination -h5
          have h7 := (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 2 hx)
          linear_combination -h7
        have hs_id : 2 * y.1 1 ^ 2 * (y.1 3 * y.1 5 - y.1 4 ^ 2) * y.1 7 =
            -(y.1 5 * y.1 2 + 2 * y.1 4 * y.1 1) := by
          have h10 : 2 * (y.1 4 * y.1 1 + y.1 5 * y.1 2) ^ 2 *
              (y.1 1 * y.1 7 - y.1 2 * y.1 6) =
              2 * y.1 1 * (y.1 4 * y.1 1 + y.1 5 * y.1 2) := by
            linear_combination 2 * (y.1 4 * y.1 1 + y.1 5 * y.1 2) * h2
          rw [h1] at h10
          have h11 : y.1 1 * (2 * y.1 1 ^ 2 * (y.1 3 * y.1 5 - y.1 4 ^ 2) * y.1 7 +
              (y.1 5 * y.1 2 + 2 * y.1 4 * y.1 1)) = 0 := by
            linear_combination -h10 + y.1 1 * y.1 2 * hr_id
          have h12 := (mul_eq_zero.mp h11).resolve_left hx
          linear_combination h12
        have hr_val : rVal (trunc6 y.1) = y.1 5 * y.1 1 * y.1 0 / (2 * y.1 1 ^ 2) := if_pos hx
        have hs_val : sVal (trunc6 y.1) =
            -(y.1 5 * y.1 2 + 2 * y.1 4 * y.1 1) * y.1 0 / (2 * y.1 1 ^ 2) := if_pos hx
        rw [hr_val, hs_val]
        constructor
        · rw [div_eq_iff h2x]
          have : y.1 5 * y.1 1 * y.1 0 =
              y.1 6 * (2 * y.1 1 ^ 2) * (y.1 0 * (y.1 3 * y.1 5 - y.1 4 ^ 2)) := by
            linear_combination -y.1 1 * y.1 0 * hr_id
          rw [hd, mul_one] at this; exact this
        · rw [div_eq_iff h2x]
          have : -(y.1 5 * y.1 2 + 2 * y.1 4 * y.1 1) * y.1 0 =
              y.1 7 * (2 * y.1 1 ^ 2) * (y.1 0 * (y.1 3 * y.1 5 - y.1 4 ^ 2)) := by
            linear_combination -y.1 0 * hs_id
          rw [hd, mul_one] at this; exact this
      · push Not at hx
        have hy : y.1 2 ≠ 0 := hv.resolve_left (not_not.mpr hx)
        have h2y : (2 : ℂ) * y.1 2 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy)
        have hc0 : y.1 5 = 0 := by
          rw [hx] at hqv
          have : y.1 5 * y.1 2 ^ 2 = 0 := by linear_combination hqv
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hy)
        rw [hc0] at hd hqu hbuv
        rw [hx] at hbuv
        have hr_eq : y.1 4 * y.1 2 * y.1 6 = 1 := by linear_combination hbuv
        have hb0 : y.1 4 ≠ 0 := by intro hb; rw [hb] at hr_eq; norm_num at hr_eq
        have hs_eq : y.1 6 * (y.1 3 * y.1 6 + 2 * y.1 4 * y.1 7) = 0 := by
          linear_combination hqu
        have hr0 : y.1 6 ≠ 0 := by intro hr; rw [hr] at hr_eq; norm_num at hr_eq
        have hs_lin : y.1 3 * y.1 6 + 2 * y.1 4 * y.1 7 = 0 :=
          (mul_eq_zero.mp hs_eq).resolve_left hr0
        have hd' : -y.1 0 * y.1 4 ^ 2 = 1 := by linear_combination hd
        have hr_val : rVal (trunc6 y.1) =
            -(y.1 3 * y.1 1 + 2 * y.1 4 * y.1 2) * y.1 0 / (2 * y.1 2 ^ 2) :=
          if_neg (not_not.mpr hx)
        have hs_val : sVal (trunc6 y.1) = y.1 3 * y.1 2 * y.1 0 / (2 * y.1 2 ^ 2) :=
          if_neg (not_not.mpr hx)
        rw [hr_val, hs_val, hx]
        constructor
        · rw [div_eq_iff h2y]
          have hmul : y.1 4 *
              (-(y.1 3 * 0 + 2 * y.1 4 * y.1 2) * y.1 0 - y.1 6 * (2 * y.1 2 ^ 2)) = 0 := by
            linear_combination 2 * y.1 2 * hd' - 2 * y.1 2 * hr_eq
          have := (mul_eq_zero.mp hmul).resolve_left hb0
          linear_combination this
        · rw [div_eq_iff h2y]
          have hmul : y.1 4 ^ 2 * (y.1 3 * y.1 2 * y.1 0 - y.1 7 * (2 * y.1 2 ^ 2)) = 0 := by
            linear_combination -y.1 3 * y.1 2 * hd' + y.1 3 * y.1 2 * hr_eq -
              y.1 4 * y.1 2 ^ 2 * hs_lin
          have := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hb0)
          linear_combination this
    apply Subtype.ext; ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h67.1
    · exact h67.2
  · exact ⟨fun k => match k with
      | 0 => MvPolynomial.X 0
      | 1 => MvPolynomial.X 1
      | 2 => MvPolynomial.X 2
      | 3 => MvPolynomial.X 3
      | 4 => MvPolynomial.X 4
      | 5 => MvPolynomial.X 5,
      fun y k => by fin_cases k <;> simp [ψ, trunc6, mkVec6]⟩
  · refine ⟨2,
      fun l j => match l, j with
        | 0, 0 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0
        | 0, 1 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 1
        | 0, 2 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2
        | 0, 3 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3
        | 0, 4 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4
        | 0, 5 => 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 5
        | 0, 6 => MvPolynomial.X 5 * MvPolynomial.X 1 * MvPolynomial.X 0
        | 0, 7 => -(MvPolynomial.X 5 * MvPolynomial.X 2 + 2 * MvPolynomial.X 4 * MvPolynomial.X 1) *
            MvPolynomial.X 0
        | 1, 0 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0
        | 1, 1 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1
        | 1, 2 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 2
        | 1, 3 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3
        | 1, 4 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 4
        | 1, 5 => 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5
        | 1, 6 => -(MvPolynomial.X 3 * MvPolynomial.X 1 + 2 * MvPolynomial.X 4 * MvPolynomial.X 2) *
            MvPolynomial.X 0
        | 1, 7 => MvPolynomial.X 3 * MvPolynomial.X 2 * MvPolynomial.X 0,
      fun l => match l with
        | 0 => 2 * MvPolynomial.X 1 ^ 2
        | 1 => 2 * MvPolynomial.X 2 ^ 2,
      ?_, ?_⟩
    · intro x
      rcases ((orbit_mem_char x.1).2.1.mp x.2).1 with hx | hy
      · exact ⟨0, by simp [mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)]⟩
      · exact ⟨1, by simp [mul_ne_zero two_ne_zero (pow_ne_zero 2 hy)]⟩
    · intro l x hne j
      fin_cases l
      · have hx : x.1.1 1 ≠ 0 := by simp at hne; exact hne
        fin_cases j
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · simpa [φ, mkVec8] using (hrs_eq_x x hx).1
        · simpa [φ, mkVec8] using (hrs_eq_x x hx).2
      · have hy : x.1.1 2 ≠ 0 := by simp at hne; exact hne
        fin_cases j
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · dsimp only [φ, mkVec8]; simp; ring
        · simpa [φ, mkVec8] using (hrs_eq_y x hy).1
        · simpa [φ, mkVec8] using (hrs_eq_y x hy).2

lemma all_orbits_affine : ∀ i : Fin 3, IsAffineSubvariety (orbitOf act0 (rep0 i)) := by
  intro i
  fin_cases i
  · exact isAffine_orbit0
  · exact isAffine_orbit1
  · exact isAffine_orbit2

/-! ### Section 5: Locally constant sheaves and the monodromy detection morphism -/

noncomputable section

def lcPresheaf (Y : TopCat.{0}) : TopCat.Presheaf (ModuleCat.{0} ℂ) Y where
  obj U := ModuleCat.of ℂ (LocallyConstant U.unop ℂ)
  map i := ModuleCat.ofHom
    { toFun := fun f => f.comap ⟨Opens.inclusion i.unop.le,
        Continuous.subtype_mk continuous_subtype_val _⟩
      map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
      map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro f
    apply LocallyConstant.ext; intro x
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro f
    apply LocallyConstant.ext; intro x
    rfl

lemma isSheaf_lcPresheaf (Y : TopCat.{0}) : (lcPresheaf Y).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sfi (i : ι) : LocallyConstant (U i) ℂ := sf i
  have hmem : ∀ x : ↑(⨆ i, U i), ∃ i : ι, x.1 ∈ U i := fun x => Opens.mem_iSup.mp x.2
  let gFun : ↑(⨆ i, U i) → ℂ := fun x =>
    sfi (hmem x).choose ⟨x.1, (hmem x).choose_spec⟩
  have hg_eq : ∀ (i : ι) (x : ↑(⨆ k, U k)) (hx : x.1 ∈ U i),
      gFun x = sfi i ⟨x.1, hx⟩ := by
    intro i x hx
    dsimp only [gFun]
    set j := (hmem x).choose
    have hj : x.1 ∈ U j := (hmem x).choose_spec
    have hcomp := hsf j i
    exact congr_arg (fun f : LocallyConstant ↑(U j ⊓ U i) ℂ => f ⟨x.1, hj, hx⟩) hcomp
  have hg_lc : IsLocallyConstant gFun := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases hmem x with ⟨i, hi⟩
    have hsf_ev := (sfi i).isLocallyConstant.eventually_eq ⟨x.1, hi⟩
    rw [Filter.eventually_iff_exists_mem] at hsf_ev ⊢
    rcases hsf_ev with ⟨V, hV, hVeq⟩
    rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, hxW⟩
    let W' : Set ↑(⨆ k, U k) := {y | ∃ hy : y.1 ∈ U i, (⟨y.1, hy⟩ : U i) ∈ W}
    have hW'open : IsOpen W' := by
      have : W' = (Subtype.val ⁻¹' (Subtype.val '' W : Set Y)) := by
        ext y
        constructor
        · rintro ⟨hy, hW⟩; exact ⟨⟨y.1, hy⟩, hW, rfl⟩
        · rintro ⟨⟨z, hz⟩, hW, hzy⟩; dsimp at hzy; subst hzy; exact ⟨hz, hW⟩
      rw [this]
      exact ((U i).isOpen.isOpenMap_subtype_val W hWopen).preimage continuous_subtype_val
    refine ⟨W', hW'open.mem_nhds ⟨hi, hxW⟩, ?_⟩
    rintro y ⟨hyi, hyW⟩
    rw [hg_eq i y hyi, hg_eq i x hi]
    exact hVeq ⟨y.1, hyi⟩ (hWV hyW)
  refine ⟨(⟨gFun, hg_lc⟩ : LocallyConstant _ ℂ), ?_, ?_⟩
  · intro i
    apply LocallyConstant.ext; intro y
    exact hg_eq i ⟨y.1, Opens.mem_iSup.mpr ⟨i, y.2⟩⟩ y.2
  · intro s hs
    let sLC : LocallyConstant ↑(⨆ i, U i) ℂ := s
    apply LocallyConstant.ext; intro x
    rcases hmem x with ⟨i, hi⟩
    have hsi := congr_arg (fun f : LocallyConstant (U i) ℂ => f ⟨x.1, hi⟩) (hs i)
    change sLC x = gFun x
    rw [hg_eq i x hi]
    exact hsi

def lcSheaf (Y : TopCat.{0}) : TopCat.Sheaf (ModuleCat.{0} ℂ) Y :=
  ⟨lcPresheaf Y, isSheaf_lcPresheaf Y⟩

def constGlobalMap (Y : TopCat.{0}) :
    ModuleCat.of ℂ ℂ ⟶ (lcSheaf Y).obj.obj (Opposite.op ⊤) :=
  ModuleCat.ofHom (X := ModuleCat.of ℂ ℂ)
    (Y := ModuleCat.of ℂ (LocallyConstant (⊤ : Opens Y) ℂ))
    { toFun := fun c => LocallyConstant.const (⊤ : Opens Y) c
      map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
      map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }

def alphaLC (Y : TopCat.{0}) :
    constComplexSheaf Y (ModuleCat.of ℂ ℂ) ⟶ lcSheaf Y :=
  ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)
      CategoryTheory.Limits.isTerminalTop).homEquiv (ModuleCat.of ℂ ℂ) (lcSheaf Y)).symm
    (constGlobalMap Y)

def oneGlobalSec (Y : TopCat.{0}) :
    (constComplexSheaf Y (ModuleCat.of ℂ ℂ)).obj.obj (Opposite.op ⊤) :=
  ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)
      CategoryTheory.Limits.isTerminalTop).homEquiv
    (ModuleCat.of ℂ ℂ) (constComplexSheaf Y (ModuleCat.of ℂ ℂ)) (𝟙 _)) (1 : ℂ)

lemma alphaLC_oneGlobalSec (Y : TopCat.{0}) :
    ((alphaLC Y).hom.app (Opposite.op ⊤)) (oneGlobalSec Y) =
      LocallyConstant.const (⊤ : Opens Y) (1 : ℂ) := by
  set adj := CategoryTheory.constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)
    CategoryTheory.Limits.isTerminalTop
  have hnat := adj.homEquiv_naturality_right (𝟙 (constComplexSheaf Y (ModuleCat.of ℂ ℂ)))
    (alphaLC Y)
  have hid : (adj.homEquiv (ModuleCat.of ℂ ℂ) (lcSheaf Y))
      (𝟙 (constComplexSheaf Y (ModuleCat.of ℂ ℂ)) ≫ alphaLC Y) = constGlobalMap Y :=
    (congr_arg (adj.homEquiv (ModuleCat.of ℂ ℂ) (lcSheaf Y))
      (Category.id_comp (alphaLC Y))).trans
      ((adj.homEquiv (ModuleCat.of ℂ ℂ) (lcSheaf Y)).apply_symm_apply (constGlobalMap Y))
  have heq : constGlobalMap Y =
      (adj.homEquiv (ModuleCat.of ℂ ℂ) (constComplexSheaf Y (ModuleCat.of ℂ ℂ))) (𝟙 _) ≫
        (alphaLC Y).hom.app (Opposite.op ⊤) :=
    hid.symm.trans hnat
  exact (congr_arg (fun m => m (1 : ℂ)) heq).symm

abbrev CStar : Type := {μ : ℂ // μ ≠ 0}

lemma isConnected_CStar : IsConnected (Set.univ : Set CStar) := by
  apply IsPathConnected.isConnected
  refine ⟨⟨1, one_ne_zero⟩, Set.mem_univ _, ?_⟩
  intro μ _
  rcases joinedIn_complex_ne_zero μ.1 μ.2 with ⟨γ, hγ⟩
  refine ⟨{ toFun := fun t => ⟨γ t, hγ t⟩
            continuous_toFun := γ.continuous.subtype_mk _
            source' := Subtype.ext γ.source
            target' := Subtype.ext γ.target }, fun _ => Set.mem_univ _⟩

def hCover (μ : CStar) : orbitOf act0 (rep0 0) :=
  ⟨⟨mkVec6 (-(μ.1 ^ 2)⁻¹) 0 0 (-(μ.1 ^ 2)) 0 1,
    mem_affineLocus_I0.mpr (by
      have hμ2 : μ.1 ^ 2 ≠ 0 := pow_ne_zero 2 μ.2
      dsimp only [mkVec6]
      field_simp [μ.2, hμ2]; ring)⟩,
    (orbit_mem_char _).1.mpr ⟨rfl, rfl⟩⟩

lemma continuous_hCover : Continuous hCover := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact ((continuous_subtype_val.pow 2).inv₀ (fun μ => pow_ne_zero 2 μ.2)).neg
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_subtype_val.pow 2).neg
  · exact continuous_const
  · exact continuous_const

def hCoverHom : TopCat.of CStar ⟶ TopCat.of (orbitOf act0 (rep0 0)) :=
  TopCat.ofHom ⟨hCover, continuous_hCover⟩

def p0Orbit : orbitOf act0 (rep0 0) :=
  ⟨rep0 0, ⟨1, isAlgebraicAction_act0.1 (rep0 0)⟩⟩

def ptP0Hom : TopCat.of PUnit.{1} ⟶ TopCat.of (orbitOf act0 (rep0 0)) :=
  TopCat.ofHom ⟨fun _ => p0Orbit, continuous_const⟩

def skySheafP0 : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (orbitOf act0 (rep0 0))) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) ptP0Hom).obj (lcSheaf (TopCat.of PUnit.{1}))

def ESheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (orbitOf act0 (rep0 0))) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) hCoverHom).obj (lcSheaf (TopCat.of CStar))

lemma hCover_one : hCover ⟨1, one_ne_zero⟩ = p0Orbit := by
  apply Subtype.ext; apply Subtype.ext; apply ext_fin6 <;> simp [hCover, p0Orbit, rep0, mkVec6]

lemma hCover_neg_one : hCover ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ = p0Orbit := by
  apply Subtype.ext; apply Subtype.ext; apply ext_fin6 <;> simp [hCover, p0Orbit, rep0, mkVec6]

def evSheafHom (μ₀ : CStar) (hμ₀ : hCover μ₀ = p0Orbit) : ESheaf ⟶ skySheafP0 where
  hom :=
    { app := fun W => ModuleCat.ofHom
        (X := ModuleCat.of ℂ (LocallyConstant ((Opens.map hCoverHom).obj W.unop) ℂ))
        (Y := ModuleCat.of ℂ (LocallyConstant ((Opens.map ptP0Hom).obj W.unop) ℂ))
        { toFun := fun t =>
            ⟨fun x => t ⟨μ₀, by
                change hCover μ₀ ∈ W.unop
                rw [hμ₀]
                exact x.2⟩,
              IsLocallyConstant.of_discrete _⟩
          map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
          map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
      naturality := fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro _
        apply LocallyConstant.ext; intro _
        rfl }

def evPlus : ESheaf ⟶ skySheafP0 := evSheafHom ⟨1, one_ne_zero⟩ hCover_one
def evMinus : ESheaf ⟶ skySheafP0 :=
  evSheafHom ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ hCover_neg_one

def rayPtX (μ : CStar) (ε : ℝ) : affineLocus I0 :=
  ⟨mkVec6 (-(μ.1 ^ 2)⁻¹) (ε : ℂ) (μ.1 * (ε : ℂ)) (-(μ.1 ^ 2)) 0 1,
    mem_affineLocus_I0.mpr (by
      have hμ2 : μ.1 ^ 2 ≠ 0 := pow_ne_zero 2 μ.2
      dsimp only [mkVec6]
      field_simp [μ.2, hμ2]; ring)⟩

def rayPt (μ : CStar) (ε : ℝ) (hε : 0 < ε) : orbitOf act0 (rep0 1) :=
  ⟨rayPtX μ ε,
    (orbit_mem_char _).2.1.mpr ⟨Or.inl (by dsimp [rayPtX, mkVec6]; simp [ne_of_gt hε]),
      by dsimp [rayPtX, mkVec6]; ring⟩⟩

lemma continuous_rayPtX : Continuous (fun p : CStar × ℝ => rayPtX p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact (((continuous_subtype_val.comp continuous_fst).pow 2).inv₀
      (fun p => pow_ne_zero 2 p.1.2)).neg
  · exact Complex.continuous_ofReal.comp continuous_snd
  · exact (continuous_subtype_val.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp continuous_snd)
  · exact ((continuous_subtype_val.comp continuous_fst).pow 2).neg
  · exact continuous_const
  · exact continuous_const

lemma continuous_rayPtX_right (μ : CStar) : Continuous (fun ε : ℝ => rayPtX μ ε) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact continuous_const
  · exact Complex.continuous_ofReal
  · exact continuous_const.mul Complex.continuous_ofReal
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma continuous_rayPtX_left (ε : ℝ) : Continuous (fun μ : CStar => rayPtX μ ε) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact ((continuous_subtype_val.pow 2).inv₀ (fun μ => pow_ne_zero 2 μ.2)).neg
  · exact continuous_const
  · exact continuous_subtype_val.mul continuous_const
  · exact (continuous_subtype_val.pow 2).neg
  · exact continuous_const
  · exact continuous_const

lemma rayPtX_zero (μ : CStar) : rayPtX μ 0 = (hCover μ).1 := by
  apply Subtype.ext; apply ext_fin6 <;> simp [rayPtX, hCover, mkVec6]

lemma exists_delta_ray (U : Opens (affineLocus I0)) (μ : CStar) (hμ : (hCover μ).1 ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → rayPtX μ ε ∈ U := by
  have hcont : Continuous (fun ε : ℝ => rayPtX μ ε) := continuous_rayPtX_right μ
  have hmem : (0 : ℝ) ∈ (fun ε : ℝ => rayPtX μ ε) ⁻¹' (U : Set (affineLocus I0)) := by
    change rayPtX μ 0 ∈ U
    rwa [rayPtX_zero]
  have hopen : IsOpen ((fun ε : ℝ => rayPtX μ ε) ⁻¹' (U : Set (affineLocus I0))) :=
    U.isOpen.preimage hcont
  rcases Metric.isOpen_iff.mp hopen 0 hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
  exact hεδ

def psiEval (U : Opens (affineLocus I0))
    (t : LocallyConstant ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U) ℂ)
    (μ : ((Opens.map hCoverHom).obj
      ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 0)))).obj U))) : ℂ :=
  let h := exists_delta_ray U μ.1 μ.2
  let δ := h.choose
  t ⟨rayPt μ.1 (δ / 2) (half_pos h.choose_spec.1),
    h.choose_spec.2 (δ / 2) (half_pos h.choose_spec.1) (half_lt_self h.choose_spec.1)⟩

lemma psiEval_eq_of_mem (U : Opens (affineLocus I0))
    (t : LocallyConstant ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U) ℂ)
    (μ : ((Opens.map hCoverHom).obj
      ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 0)))).obj U)))
    (δ : ℝ) (hδ : 0 < δ) (hray : ∀ ε : ℝ, 0 < ε → ε < δ → rayPtX μ.1 ε ∈ U)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₀δ : ε₀ < δ) :
    psiEval U t μ = t ⟨rayPt μ.1 ε₀ hε₀, hray ε₀ hε₀ hε₀δ⟩ := by
  dsimp only [psiEval]
  set h := exists_delta_ray U μ.1 μ.2
  set δ₁ := h.choose
  have hδ₁ : 0 < δ₁ := h.choose_spec.1
  set δm := min δ δ₁
  have hδm : 0 < δm := lt_min hδ hδ₁
  have const_on_Ioo : ∀ (R : ℝ) (_hR : 0 < R)
      (hRmem : ∀ ε : ℝ, 0 < ε → ε < R → rayPtX μ.1 ε ∈ U)
      (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he₁R : e₁ < R) (he₂ : 0 < e₂) (he₂R : e₂ < R),
      t ⟨rayPt μ.1 e₁ he₁, hRmem e₁ he₁ he₁R⟩ =
      t ⟨rayPt μ.1 e₂ he₂, hRmem e₂ he₂ he₂R⟩ := by
    intro R _hR hRmem e₁ e₂ he₁ he₁R he₂ he₂R
    let γ : Set.Ioo (0 : ℝ) R →
        ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U) :=
      fun e => ⟨rayPt μ.1 e.1 e.2.1, hRmem e.1 e.2.1 e.2.2⟩
    have hγ : Continuous γ := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (continuous_rayPtX_right μ.1).comp continuous_subtype_val
    have hlc : IsLocallyConstant (t ∘ γ) := t.isLocallyConstant.comp_continuous hγ
    have hconn : _root_.IsPreconnected (Set.univ : Set (Set.Ioo (0 : ℝ) R)) :=
      (isPreconnected_iff_preconnectedSpace.mp
        (isPreconnected_Ioo (a := (0 : ℝ)) (b := R))).isPreconnected_univ
    exact hlc.apply_eq_of_isPreconnected hconn (Set.mem_univ ⟨e₁, he₁, he₁R⟩)
      (Set.mem_univ ⟨e₂, he₂, he₂R⟩)
  have h1 := const_on_Ioo δ₁ hδ₁ h.choose_spec.2 (δ₁ / 2) (δm / 2)
    (half_pos hδ₁) (half_lt_self hδ₁) (half_pos hδm)
    (lt_of_lt_of_le (half_lt_self hδm) (min_le_right _ _))
  have h2 := const_on_Ioo δ hδ hray (δm / 2) ε₀
    (half_pos hδm) (lt_of_lt_of_le (half_lt_self hδm) (min_le_left _ _)) hε₀ hε₀δ
  exact h1.trans h2

lemma isLocallyConstant_psiEval (U : Opens (affineLocus I0))
    (t : LocallyConstant ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U) ℂ) :
    IsLocallyConstant (psiEval U t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro μ₀
  have hmem : (μ₀.1, (0 : ℝ)) ∈
      (fun p : CStar × ℝ => rayPtX p.1 p.2) ⁻¹' (U : Set (affineLocus I0)) := by
    change rayPtX μ₀.1 0 ∈ U
    rw [rayPtX_zero]
    exact μ₀.2
  have hopen : IsOpen ((fun p : CStar × ℝ => rayPtX p.1 p.2) ⁻¹' (U : Set (affineLocus I0))) :=
    U.isOpen.preimage continuous_rayPtX
  rcases isOpen_prod_iff.mp hopen μ₀.1 0 hmem with ⟨V₁, V₂, hV₁, hV₂, hμV₁, h0V₂, hprod⟩
  rcases Metric.isOpen_iff.mp hV₂ 0 h0V₂ with ⟨δ, hδ, hball⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hδ2lt : δ / 2 < δ := half_lt_self hδ
  let W : Set ((Opens.map hCoverHom).obj
      ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 0)))).obj U)) :=
    {μ | μ.1 ∈ V₁}
  have hWopen : IsOpen W := hV₁.preimage continuous_subtype_val
  have hWmem : μ₀ ∈ W := hμV₁
  have hrayW : ∀ μ ∈ W, ∀ ε : ℝ, 0 < ε → ε < δ → rayPtX μ.1 ε ∈ U := by
    intro μ hμ ε hε0 hεδ
    exact @hprod (μ.1, ε) ⟨hμ, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact hεδ)⟩
  let mapW : W → ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U) :=
    fun μ => ⟨rayPt μ.1.1 (δ / 2) hδ2, hrayW μ.1 μ.2 (δ / 2) hδ2 hδ2lt⟩
  have hmapW : Continuous mapW := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_rayPtX_left (δ / 2)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hlcW : IsLocallyConstant (t ∘ mapW) := t.isLocallyConstant.comp_continuous hmapW
  have hev := hlcW.eventually_eq ⟨μ₀, hWmem⟩
  rw [Filter.eventually_iff_exists_mem] at hev ⊢
  rcases hev with ⟨S, hS, hSeq⟩
  rcases mem_nhds_iff.mp hS with ⟨S', hS'S, hS'open, hμS'⟩
  let S'' : Set ((Opens.map hCoverHom).obj
      ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 0)))).obj U)) :=
    Subtype.val '' S'
  have hS''open : IsOpen S'' := hWopen.isOpenMap_subtype_val S' hS'open
  refine ⟨S'', hS''open.mem_nhds ⟨⟨μ₀, hWmem⟩, hμS', rfl⟩, ?_⟩
  rintro μ ⟨⟨μ', hμ'W⟩, hμ'S', rfl⟩
  rw [psiEval_eq_of_mem U t μ' δ hδ (hrayW μ' hμ'W) (δ / 2) hδ2 hδ2lt,
    psiEval_eq_of_mem U t μ₀ δ hδ (hrayW μ₀ hWmem) (δ / 2) hδ2 hδ2lt]
  exact hSeq ⟨μ', hμ'W⟩ (hS'S hμ'S')

def psiSheafHom :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (subtypeInclusion (orbitOf act0 (rep0 1)))).obj
      (lcSheaf (TopCat.of (orbitOf act0 (rep0 1)))) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (subtypeInclusion (orbitOf act0 (rep0 0)))).obj
      ESheaf where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (X := ModuleCat.of ℂ
          (LocallyConstant ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U.unop) ℂ))
        (Y := ModuleCat.of ℂ
          (LocallyConstant ((Opens.map hCoverHom).obj
            ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 0)))).obj U.unop)) ℂ))
        { toFun := fun t => ⟨psiEval U.unop t, isLocallyConstant_psiEval U.unop t⟩
          map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
          map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
      naturality := fun U V i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro t
        apply LocallyConstant.ext; intro μ
        rcases exists_delta_ray V.unop μ.1 μ.2 with ⟨δ, hδ, hrayV⟩
        have hrayU : ∀ ε : ℝ, 0 < ε → ε < δ → rayPtX μ.1 ε ∈ U.unop :=
          fun ε h1 h2 => i.unop.le (hrayV ε h1 h2)
        have h1 := psiEval_eq_of_mem V.unop
          (t.comap ⟨Opens.inclusion
            ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).map i.unop).le,
            Continuous.subtype_mk continuous_subtype_val _⟩)
          μ δ hδ hrayV (δ / 2) (half_pos hδ) (half_lt_self hδ)
        have h2 := psiEval_eq_of_mem U.unop t ⟨μ.1, i.unop.le μ.2⟩
          δ hδ hrayU (δ / 2) (half_pos hδ) (half_lt_self hδ)
        change psiEval V.unop
          (t.comap ⟨Opens.inclusion
            ((Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).map i.unop).le,
            Continuous.subtype_mk continuous_subtype_val _⟩) μ =
          psiEval U.unop t ⟨μ.1, i.unop.le μ.2⟩
        rw [h1, h2]
        rfl }

/-! ### Section 6: Gluing the sheet-indicator section and final contradiction -/

def U0 : Opens (affineLocus I0) :=
  ⟨{z | ‖z.1 3 + 1‖ < (1 : ℝ) / 4 ∧ ‖z.1 4‖ < (1 : ℝ) / 4 ∧ ‖z.1 5 - 1‖ < (1 : ℝ) / 4}, by
    have h3 : Continuous (fun z : affineLocus I0 => ‖z.1 3 + 1‖) :=
      (((continuous_apply (3 : Fin 6)).comp continuous_subtype_val).add continuous_const).norm
    have h4 : Continuous (fun z : affineLocus I0 => ‖z.1 4‖) :=
      ((continuous_apply (4 : Fin 6)).comp continuous_subtype_val).norm
    have h5 : Continuous (fun z : affineLocus I0 => ‖z.1 5 - 1‖) :=
      (((continuous_apply (5 : Fin 6)).comp continuous_subtype_val).sub continuous_const).norm
    exact (isOpen_lt h3 continuous_const).inter
      ((isOpen_lt h4 continuous_const).inter (isOpen_lt h5 continuous_const))⟩

lemma p0_mem_U0 : p0Orbit.1 ∈ U0 := by
  change ‖(rep0 0).1 3 + 1‖ < 1 / 4 ∧ ‖(rep0 0).1 4‖ < 1 / 4 ∧ ‖(rep0 0).1 5 - 1‖ < 1 / 4
  dsimp [rep0, mkVec6]
  norm_num

lemma x_ne_zero_on_U0_O1 (z : orbitOf act0 (rep0 1)) (hz : z.1 ∈ U0) : z.1.1 1 ≠ 0 := by
  intro hx
  have hchar := (orbit_mem_char z.1).2.1.mp z.2
  have hy : z.1.1 2 ≠ 0 := hchar.1.resolve_left (not_not.mpr hx)
  have hq := hchar.2
  rw [hx] at hq
  have hcy : z.1.1 5 * z.1.1 2 ^ 2 = 0 := by linear_combination hq
  have hc0 : z.1.1 5 = 0 := (mul_eq_zero.mp hcy).resolve_right (pow_ne_zero 2 hy)
  have h5 : ‖z.1.1 5 - 1‖ < (1 : ℝ) / 4 := hz.2.2
  rw [hc0, zero_sub, norm_neg, norm_one] at h5
  norm_num at h5

lemma re_ratio_ne_zero_on_U0_O1 (z : orbitOf act0 (rep0 1)) (hz : z.1 ∈ U0) :
    (z.1.1 2 / z.1.1 1).re ≠ 0 := by
  intro hre
  have hx := x_ne_zero_on_U0_O1 z hz
  set r : ℂ := z.1.1 2 / z.1.1 1
  have hq := ((orbit_mem_char z.1).2.1.mp z.2).2
  have hrq : z.1.1 5 * r ^ 2 + 2 * z.1.1 4 * r + z.1.1 3 = 0 := by
    dsimp only [r]
    field_simp [hx]
    linear_combination hq
  have hdiff : r ^ 2 - 1 = (1 - z.1.1 5) * r ^ 2 - 2 * z.1.1 4 * r - (z.1.1 3 + 1) := by
    linear_combination hrq
  have hr_eq : r = (r.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hr_norm_sq : ‖r‖ ^ 2 = r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
  have hnorm_lhs : ‖r ^ 2 - 1‖ = ‖r‖ ^ 2 + 1 := by
    have hr2 : r ^ 2 - 1 = ((-(r.im ^ 2 + 1) : ℝ) : ℂ) := by
      have hstep : r ^ 2 - 1 = ((r.im : ℂ) * Complex.I) ^ 2 - 1 :=
        congr_arg (fun w : ℂ => w ^ 2 - 1) hr_eq
      calc r ^ 2 - 1 = ((r.im : ℂ) * Complex.I) ^ 2 - 1 := hstep
        _ = (r.im : ℂ) ^ 2 * Complex.I ^ 2 - 1 := by ring
        _ = (r.im : ℂ) ^ 2 * (-1) - 1 := by rw [Complex.I_sq]
        _ = ((-(r.im ^ 2 + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hr2, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < r.im ^ 2 + 1), hr_norm_sq]
  have ha : ‖z.1.1 3 + 1‖ < (1 : ℝ) / 4 := hz.1
  have hb : ‖z.1.1 4‖ < (1 : ℝ) / 4 := hz.2.1
  have hc : ‖1 - z.1.1 5‖ < (1 : ℝ) / 4 := by
    rw [norm_sub_rev]; exact hz.2.2
  have hnorm_rhs : ‖r ^ 2 - 1‖ ≤ (1 / 4 : ℝ) * ‖r‖ ^ 2 + (1 / 2 : ℝ) * ‖r‖ + 1 / 4 := by
    rw [hdiff]
    calc ‖(1 - z.1.1 5) * r ^ 2 - 2 * z.1.1 4 * r - (z.1.1 3 + 1)‖
        ≤ ‖(1 - z.1.1 5) * r ^ 2 - 2 * z.1.1 4 * r‖ + ‖z.1.1 3 + 1‖ := norm_sub_le _ _
      _ ≤ ‖(1 - z.1.1 5) * r ^ 2‖ + ‖2 * z.1.1 4 * r‖ + ‖z.1.1 3 + 1‖ := by
          linarith [norm_sub_le ((1 - z.1.1 5) * r ^ 2) (2 * z.1.1 4 * r)]
      _ = ‖1 - z.1.1 5‖ * ‖r‖ ^ 2 + 2 * ‖z.1.1 4‖ * ‖r‖ + ‖z.1.1 3 + 1‖ := by
          simp [norm_pow]
      _ ≤ (1 / 4 : ℝ) * ‖r‖ ^ 2 + 2 * (1 / 4 : ℝ) * ‖r‖ + 1 / 4 := by
          have h1 : ‖1 - z.1.1 5‖ * ‖r‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)
          have h2 : 2 * ‖z.1.1 4‖ * ‖r‖ ≤ 2 * (1 / 4 : ℝ) * ‖r‖ := by
            have := mul_le_mul_of_nonneg_right hb.le (norm_nonneg r)
            linarith
          linarith
      _ = (1 / 4 : ℝ) * ‖r‖ ^ 2 + (1 / 2 : ℝ) * ‖r‖ + 1 / 4 := by ring
  rw [hnorm_lhs] at hnorm_rhs
  nlinarith [sq_nonneg (‖r‖ - 1 / 3)]

def WPlus : Opens (orbitOf act0 (rep0 1)) :=
  ⟨{z | z.1 ∈ U0 ∧ 0 < (z.1.1 2 / z.1.1 1).re}, by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzre⟩
    have hUopen : IsOpen {w : orbitOf act0 (rep0 1) | w.1 ∈ U0} :=
      U0.isOpen.preimage continuous_subtype_val
    have hcont : ContinuousOn (fun w : orbitOf act0 (rep0 1) => (w.1.1 2 / w.1.1 1).re)
        {w | w.1 ∈ U0} := by
      refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.div
        (((continuous_apply (2 : Fin 6)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).continuousOn)
        (((continuous_apply (1 : Fin 6)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).continuousOn)
        (fun w hw => x_ne_zero_on_U0_O1 w hw)
    have hnhds : {w : orbitOf act0 (rep0 1) | w.1 ∈ U0} ∈ nhds z := hUopen.mem_nhds hzU
    have hcontAt : ContinuousAt (fun w : orbitOf act0 (rep0 1) => (w.1.1 2 / w.1.1 1).re) z :=
      hcont.continuousAt hnhds
    have hpos : {w : orbitOf act0 (rep0 1) | 0 < (w.1.1 2 / w.1.1 1).re} ∈ nhds z :=
      hcontAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzre)
    exact Filter.inter_mem hnhds hpos⟩

def WMinus : Opens (orbitOf act0 (rep0 1)) :=
  ⟨{z | z.1 ∈ U0 ∧ (z.1.1 2 / z.1.1 1).re < 0}, by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzre⟩
    have hUopen : IsOpen {w : orbitOf act0 (rep0 1) | w.1 ∈ U0} :=
      U0.isOpen.preimage continuous_subtype_val
    have hcont : ContinuousOn (fun w : orbitOf act0 (rep0 1) => (w.1.1 2 / w.1.1 1).re)
        {w | w.1 ∈ U0} := by
      refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.div
        (((continuous_apply (2 : Fin 6)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).continuousOn)
        (((continuous_apply (1 : Fin 6)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).continuousOn)
        (fun w hw => x_ne_zero_on_U0_O1 w hw)
    have hnhds : {w : orbitOf act0 (rep0 1) | w.1 ∈ U0} ∈ nhds z := hUopen.mem_nhds hzU
    have hcontAt : ContinuousAt (fun w : orbitOf act0 (rep0 1) => (w.1.1 2 / w.1.1 1).re) z :=
      hcont.continuousAt hnhds
    have hneg : {w : orbitOf act0 (rep0 1) | (w.1.1 2 / w.1.1 1).re < 0} ∈ nhds z :=
      hcontAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hzre)
    exact Filter.inter_mem hnhds hneg⟩

lemma WPlus_sup_WMinus :
    (⨆ b : Bool, if b then WPlus else WMinus) =
      (Opens.map (subtypeInclusion (orbitOf act0 (rep0 1)))).obj U0 := by
  apply SetLike.ext
  intro z
  simp only [Opens.mem_iSup]
  constructor
  · rintro ⟨b, hb⟩
    cases b <;> exact hb.1
  · intro hz
    have hne := re_ratio_ne_zero_on_U0_O1 z hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨false, hz, hlt⟩
    · exact ⟨true, hz, hgt⟩

lemma WPlus_inf_WMinus : WPlus ⊓ WMinus = ⊥ := by
  apply SetLike.ext
  intro z
  simp only [Opens.mem_inf, Opens.mem_bot, iff_false]
  rintro ⟨⟨_, hpos⟩, ⟨_, hneg⟩⟩
  linarith

lemma subsingleton_sheaf_bot {Y : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) Y) :
    Subsingleton (F.obj.obj (Opposite.op ⊥)) := by
  have huniq := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F.obj).mp F.property
    (Empty.elim : Empty → Opens Y) (fun i => Empty.elim i) (fun i => Empty.elim i)
  have hbot : (⨆ i : Empty, (Empty.elim i : Opens Y)) = ⊥ := by
    apply SetLike.ext; intro x; simp
  rw [← hbot]
  refine ⟨fun a b => ?_⟩
  exact huniq.unique (fun i => Empty.elim i) (fun i => Empty.elim i)

lemma not_isomorphic_to_constSheaf (V : ModuleCat.{0} ℂ) :
    IsEmpty
      ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ)
          (subtypeInclusion (orbitOf act0 (rep0 0)))).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
            (subtypeInclusion (orbitOf act0 (rep0 1)))).obj
          (constComplexSheaf (TopCat.of (orbitOf act0 (rep0 1))) (ModuleCat.of ℂ ℂ))) ≅
        constComplexSheaf (TopCat.of (orbitOf act0 (rep0 0))) V) := by
  refine ⟨fun e => ?_⟩
  let f0 := subtypeInclusion (orbitOf act0 (rep0 0))
  let f1 := subtypeInclusion (orbitOf act0 (rep0 1))
  let C1 := constComplexSheaf (TopCat.of (orbitOf act0 (rep0 1))) (ModuleCat.of ℂ ℂ)
  let adj0 := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f0
  let adjConst0 := CategoryTheory.constantSheafAdj
    (Opens.grothendieckTopology (TopCat.of (orbitOf act0 (rep0 0))))
    (ModuleCat.{0} ℂ) CategoryTheory.Limits.isTerminalTop
  let psiComp : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f1).obj C1 ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).obj ESheaf :=
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f1).map
      (alphaLC (TopCat.of (orbitOf act0 (rep0 1)))) ≫ psiSheafHom
  let Φ : (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f0).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f1).obj C1) ⟶ ESheaf :=
    (adj0.homEquiv _ ESheaf).symm psiComp
  let θ : constComplexSheaf (TopCat.of (orbitOf act0 (rep0 0))) V ⟶ ESheaf := e.inv ≫ Φ
  have hθ_eq : θ ≫ evPlus = θ ≫ evMinus := by
    apply (adjConst0.homEquiv V skySheafP0).injective
    refine (adjConst0.homEquiv_naturality_right θ evPlus).trans ?_
    refine Eq.trans ?_ (adjConst0.homEquiv_naturality_right θ evMinus).symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro v
    apply LocallyConstant.ext; intro x
    let φLC : LocallyConstant ((Opens.map hCoverHom).obj ⊤) ℂ :=
      ((adjConst0.homEquiv V ESheaf) θ) v
    change φLC ⟨⟨1, one_ne_zero⟩, trivial⟩ =
      φLC ⟨⟨-1, neg_ne_zero.mpr one_ne_zero⟩, trivial⟩
    let φCStar : CStar → ℂ := fun μ => φLC ⟨μ, trivial⟩
    have hlc : IsLocallyConstant φCStar :=
      φLC.isLocallyConstant.comp_continuous (Continuous.subtype_mk continuous_id _)
    exact hlc.apply_eq_of_isPreconnected isConnected_CStar.isPreconnected
      (Set.mem_univ _) (Set.mem_univ _)
  have hΦ_eq : Φ ≫ evPlus = Φ ≫ evMinus := by
    have h := congr_arg (fun m => e.hom ≫ m) hθ_eq
    simpa [θ, Category.assoc] using h
  have hpsi_eq : psiComp ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).map evPlus =
      psiComp ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).map evMinus := by
    have h1 := congr_arg (adj0.homEquiv _ skySheafP0) hΦ_eq
    rw [adj0.homEquiv_naturality_right, adj0.homEquiv_naturality_right] at h1
    simpa [Φ] using h1
  let oneGlobal : C1.obj.obj (Opposite.op ⊤) :=
    oneGlobalSec (TopCat.of (orbitOf act0 (rep0 1)))
  let cover : Bool → Opens (orbitOf act0 (rep0 1)) := fun b => if b then WPlus else WMinus
  let sf : ∀ b : Bool, C1.obj.obj (Opposite.op (cover b)) := fun b =>
    match b with
    | true => (C1.obj.map (homOfLE (le_top : WPlus ≤ ⊤)).op) oneGlobal
    | false => 0
  have hcompat : TopCat.Presheaf.IsCompatible C1.obj cover sf := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · have hbot : cover false ⊓ cover true = ⊥ := by
        change WMinus ⊓ WPlus = ⊥; rw [inf_comm]; exact WPlus_inf_WMinus
      have hsub : Subsingleton (C1.obj.obj (Opposite.op (cover false ⊓ cover true))) := by
        rw [hbot]; exact subsingleton_sheaf_bot C1
      exact @Subsingleton.elim _ hsub _ _
    · have hbot : cover true ⊓ cover false = ⊥ := by
        change WPlus ⊓ WMinus = ⊥; exact WPlus_inf_WMinus
      have hsub : Subsingleton (C1.obj.obj (Opposite.op (cover true ⊓ cover false))) := by
        rw [hbot]; exact subsingleton_sheaf_bot C1
      exact @Subsingleton.elim _ hsub _ _
    · rfl
  rcases (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing C1.obj).mp C1.property
      cover sf hcompat with ⟨sSup, hsSup, _⟩
  let s0 : ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f1).obj C1).obj.obj (Opposite.op U0) :=
    (C1.obj.map (eqToHom WPlus_sup_WMinus.symm).op) sSup
  let evalP0 (m : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f1).obj C1 ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).obj skySheafP0) : ℂ :=
    let sec : LocallyConstant ((Opens.map ptP0Hom).obj ((Opens.map f0).obj U0)) ℂ :=
      (m.hom.app (Opposite.op U0)) s0
    sec ⟨PUnit.unit, p0_mem_U0⟩
  have heval := congr_arg evalP0 hpsi_eq
  let t0 : LocallyConstant ((Opens.map f1).obj U0) ℂ :=
    ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.app (Opposite.op ((Opens.map f1).obj U0))) s0
  have hray_all : ∀ (μ : CStar), hCover μ = p0Orbit → ∀ (ε : ℝ), 0 < ε → rayPtX μ ε ∈ U0 := by
    intro μ hμ ε _
    have hμ2 : -(μ.1 ^ 2) = -1 := by
      have := congr_fun (congr_arg (fun z : orbitOf act0 (rep0 0) => z.1.1) hμ) 3
      simpa [hCover, p0Orbit, rep0, mkVec6] using this
    change ‖-(μ.1 ^ 2) + 1‖ < 1 / 4 ∧ ‖(0 : ℂ)‖ < 1 / 4 ∧ ‖(1 : ℂ) - 1‖ < 1 / 4
    rw [hμ2]; norm_num
  have ht0_plus : t0 ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, hray_all _ hCover_one 1 one_pos⟩ = 1 := by
    have hmemP : rayPt ⟨1, one_ne_zero⟩ 1 one_pos ∈ WPlus := by
      refine ⟨hray_all _ hCover_one 1 one_pos, ?_⟩
      dsimp [rayPt, rayPtX, mkVec6]
      norm_num
    have hleP : WPlus ≤ (Opens.map f1).obj U0 := by
      rw [← WPlus_sup_WMinus]; exact le_iSup cover true
    have hnat := congr_arg (fun m => m s0)
      ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.naturality (homOfLE hleP).op)
    have hres_s0 : (C1.obj.map (homOfLE hleP).op) s0 = sf true := by
      dsimp only [s0]
      rw [← ConcreteCategory.comp_apply, ← C1.obj.map_comp]
      have hcomp_eq : (eqToHom WPlus_sup_WMinus.symm).op ≫ (homOfLE hleP).op =
          (homOfLE (le_iSup cover true)).op := by
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim _ _
      rw [hcomp_eq]
      exact hsSup true
    have hres_one := congr_arg (fun m => m oneGlobal)
      ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.naturality
        (homOfLE (le_top : WPlus ≤ ⊤)).op)
    have hpt1 := congr_arg
      (fun f : LocallyConstant WPlus ℂ => f ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, hmemP⟩) hnat
    have hpt2 := congr_arg
      (fun f : LocallyConstant WPlus ℂ => f ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, hmemP⟩) hres_one
    have htop1 := alphaLC_oneGlobalSec (TopCat.of (orbitOf act0 (rep0 1)))
    let evalWPlus (s : C1.obj.obj (Opposite.op WPlus)) : ℂ :=
      let g : LocallyConstant WPlus ℂ :=
        ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.app (Opposite.op WPlus)) s
      g ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, hmemP⟩
    have hpt1' : evalWPlus ((C1.obj.map (homOfLE hleP).op) s0) =
        t0 ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, hray_all _ hCover_one 1 one_pos⟩ := hpt1
    rw [← hpt1', hres_s0]
    have hpt2' : evalWPlus ((C1.obj.map (homOfLE (le_top : WPlus ≤ ⊤)).op) oneGlobal) =
        (LocallyConstant.const (⊤ : Opens (orbitOf act0 (rep0 1))) (1 : ℂ))
          ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, trivial⟩ :=
      hpt2.trans (congr_arg
        (fun f : LocallyConstant (⊤ : Opens (orbitOf act0 (rep0 1))) ℂ =>
          f ⟨rayPt ⟨1, one_ne_zero⟩ 1 one_pos, trivial⟩) htop1)
    exact hpt2'
  have ht0_minus : t0 ⟨rayPt ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 one_pos,
      hray_all _ hCover_neg_one 1 one_pos⟩ = 0 := by
    have hmemM : rayPt ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 one_pos ∈ WMinus := by
      refine ⟨hray_all _ hCover_neg_one 1 one_pos, ?_⟩
      dsimp [rayPt, rayPtX, mkVec6]
      norm_num
    have hleM : WMinus ≤ (Opens.map f1).obj U0 := by
      rw [← WPlus_sup_WMinus]; exact le_iSup cover false
    have hnat := congr_arg (fun m => m s0)
      ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.naturality (homOfLE hleM).op)
    have hres_s0 : (C1.obj.map (homOfLE hleM).op) s0 = sf false := by
      dsimp only [s0]
      rw [← ConcreteCategory.comp_apply, ← C1.obj.map_comp]
      have hcomp_eq : (eqToHom WPlus_sup_WMinus.symm).op ≫ (homOfLE hleM).op =
          (homOfLE (le_iSup cover false)).op := by
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim _ _
      rw [hcomp_eq]
      exact hsSup false
    have hpt1 := congr_arg
      (fun f : LocallyConstant WMinus ℂ =>
        f ⟨rayPt ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 one_pos, hmemM⟩) hnat
    let evalWMinus (s : C1.obj.obj (Opposite.op WMinus)) : ℂ :=
      let g : LocallyConstant WMinus ℂ :=
        ((alphaLC (TopCat.of (orbitOf act0 (rep0 1)))).hom.app (Opposite.op WMinus)) s
      g ⟨rayPt ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 one_pos, hmemM⟩
    have hpt1' : evalWMinus ((C1.obj.map (homOfLE hleM).op) s0) =
        t0 ⟨rayPt ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 one_pos,
          hray_all _ hCover_neg_one 1 one_pos⟩ := hpt1
    rw [← hpt1', hres_s0]
    change evalWMinus 0 = 0
    dsimp only [evalWMinus]
    rw [map_zero]
    rfl
  let μPlus : (Opens.map hCoverHom).obj ((Opens.map f0).obj U0) :=
    ⟨⟨1, one_ne_zero⟩, by
      change (hCover ⟨1, one_ne_zero⟩).1 ∈ U0; rw [hCover_one]; exact p0_mem_U0⟩
  let μMinus : (Opens.map hCoverHom).obj ((Opens.map f0).obj U0) :=
    ⟨⟨-1, neg_ne_zero.mpr one_ne_zero⟩, by
      change (hCover ⟨-1, neg_ne_zero.mpr one_ne_zero⟩).1 ∈ U0
      rw [hCover_neg_one]; exact p0_mem_U0⟩
  have hlhs :
      evalP0 (psiComp ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).map evPlus) = 1 := by
    change psiEval U0 t0 μPlus = 1
    rw [psiEval_eq_of_mem U0 t0 μPlus 2 two_pos (fun ε hε _ => hray_all _ hCover_one ε hε)
      1 one_pos one_lt_two]
    exact ht0_plus
  have hrhs :
      evalP0 (psiComp ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f0).map evMinus) = 0 := by
    change psiEval U0 t0 μMinus = 0
    rw [psiEval_eq_of_mem U0 t0 μMinus 2 two_pos (fun ε hε _ => hray_all _ hCover_neg_one ε hε)
      1 one_pos one_lt_two]
    exact ht0_minus
  rw [hlhs, hrhs] at heval
  exact one_ne_zero heval

end

end MO149912Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149912.main) := by
  intro h
  rcases h 3 6 1 3 MO149912Proof.I0 MO149912Proof.G0 MO149912Proof.act0 MO149912Proof.rep0
    MO149912Proof.isSmooth_I0 MO149912Proof.isConnected_G0
    MO149912Proof.isAlgebraicAction_act0 MO149912Proof.isFiniteOrbitDecomposition_rep0
    MO149912Proof.all_orbits_affine 1 0 with ⟨V, ⟨e⟩⟩
  exact (MO149912Proof.not_isomorphic_to_constSheaf V).false e
