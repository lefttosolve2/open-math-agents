import OMAStatements.S_mo_401200

/-!
# Proof of MathOverflow 401200: Affine variety with homotopy type of the suspension

Given any prime ideal `I` of `MvPolynomial (Fin n) ℂ` with complex zero locus `X = V(I) ⊆ ℂⁿ`,
we construct the prime ideal `J = ker Φ` of `MvPolynomial (Fin (n + 1)) ℂ`, where
`Φ : ℂ[z, y₀, …, y_{n-1}] → (ℂ[x₀, …, x_{n-1}] / I)[T]` sends `z ↦ T` and
`y_i ↦ (1 - T²) * x̄_i`. Its zero locus `Y = V(J) ⊆ ℂ^{n+1}` is an irreducible complex affine
variety carrying an explicit homotopy equivalence `Y ≃ₕ Suspension X`:
- `fromSusp : Suspension X → Y` sends `[x, t] ↦ (s, (1 - s²) • x)` with `s = 2t - 1`,
  collapsing the poles `t = 0, 1` to `(±1, 0) ∈ Y`.
- `toSusp : Y → Suspension X` sends `v = (z, y)` to the south pole for `z.re ≤ -1/2`, the
  north pole for `z.re ≥ 1/2`, and `[(1 - z²)⁻¹ • y, z.re + 1/2]` on the strip `|z.re| ≤ 1/2`.
- The left homotopy `(z, y) ↦ (z_r, Λ(r, z) • y)` satisfies `1 - z_r² = Λ(r, z) * (1 - z²)`
  with `Λ` continuous everywhere on `[0, 1] × ℂ` (the `(1 ± z)` factors cancel at `z = ∓1`),
  preserving `Y` by homogeneous decomposition of `ker Φ` in `(y, 1 - z²)`.
-/

namespace MO401200Proof

open OMA.S_mo_401200

/-! ### Part 1: Polynomial linear-independence lemma for `(1 - X^2)^d` and `X * (1 - X^2)^d` -/

private lemma natDegree_one_sub_X_sq_pow_le {R : Type*} [CommRing R] (d : ℕ) :
    ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).natDegree ≤ 2 * d := by
  have h1 : (1 - Polynomial.X ^ 2 : Polynomial R).natDegree ≤ 2 := by
    calc (1 - Polynomial.X ^ 2 : Polynomial R).natDegree
        ≤ max (1 : Polynomial R).natDegree (Polynomial.X ^ 2 : Polynomial R).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max 0 2 := by
          gcongr
          · simp
          · exact Polynomial.natDegree_X_pow_le 2
      _ = 2 := by norm_num
  calc ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).natDegree
      ≤ d * (1 - Polynomial.X ^ 2 : Polynomial R).natDegree := Polynomial.natDegree_pow_le
    _ ≤ d * 2 := Nat.mul_le_mul_left d h1
    _ = 2 * d := Nat.mul_comm d 2

private lemma coeff_one_sub_X_sq_pow_of_gt {R : Type*} [CommRing R] (d m : ℕ) (hm : 2 * d < m) :
    ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_one_sub_X_sq_pow_le d) hm)

private lemma coeff_one_sub_X_sq_pow_top {R : Type*} [CommRing R] (d : ℕ) :
    ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).coeff (2 * d) = (-1 : R) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : (1 - Polynomial.X ^ 2 : Polynomial R) ^ (d + 1) =
        (1 - Polynomial.X ^ 2) ^ d - (1 - Polynomial.X ^ 2) ^ d * Polynomial.X ^ 2 := by
      rw [pow_succ, mul_sub, mul_one]
    rw [hsplit, Polynomial.coeff_sub]
    have h0 : ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).coeff (2 * (d + 1)) = 0 :=
      coeff_one_sub_X_sq_pow_of_gt d (2 * (d + 1)) (by omega)
    have h2 : ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d * Polynomial.X ^ 2).coeff (2 * (d + 1)) =
        ((1 - Polynomial.X ^ 2 : Polynomial R) ^ d).coeff (2 * d) := by
      have : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [this, Polynomial.coeff_mul_X_pow]
    rw [h0, h2, ih]
    ring

private lemma coeff_C_mul_one_sub_X_sq_pow_of_gt {R : Type*} [CommRing R] (r : R) (d m : ℕ)
    (hm : 2 * d < m) :
    (Polynomial.C r * (1 - Polynomial.X ^ 2 : Polynomial R) ^ d).coeff m = 0 := by
  rw [Polynomial.coeff_C_mul, coeff_one_sub_X_sq_pow_of_gt d m hm, mul_zero]

private lemma coeff_X_mul_C_mul_one_sub_X_sq_pow_of_gt {R : Type*} [CommRing R] (r : R) (d m : ℕ)
    (hm : 2 * d + 1 < m) :
    (Polynomial.X * (Polynomial.C r * (1 - Polynomial.X ^ 2 : Polynomial R) ^ d)).coeff m = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_one_sub_X_sq_pow_of_gt d k (by omega), mul_zero]

private lemma coeff_eq_zero_of_even_odd_one_sub_sq {R : Type*} [CommRing R] :
    ∀ (N : ℕ) (a b : ℕ → R),
      (∑ d ∈ Finset.range N, Polynomial.C (a d) * (1 - Polynomial.X ^ 2) ^ d) +
      Polynomial.X *
        (∑ d ∈ Finset.range N, Polynomial.C (b d) * (1 - Polynomial.X ^ 2) ^ d) = 0 →
      ∀ d < N, a d = 0 ∧ b d = 0 := by
  intro N
  induction N with
  | zero =>
    intro a b _ d hd
    omega
  | succ D ih =>
    intro a b h
    have hsum :
        (∑ d ∈ Finset.range D, Polynomial.C (a d) * (1 - Polynomial.X ^ 2) ^ d) +
        Polynomial.C (a D) * (1 - Polynomial.X ^ 2) ^ D +
        (∑ d ∈ Finset.range D,
          Polynomial.X * (Polynomial.C (b d) * (1 - Polynomial.X ^ 2) ^ d)) +
        Polynomial.X * (Polynomial.C (b D) * (1 - Polynomial.X ^ 2) ^ D) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum] at h
      simpa [add_assoc] using h
    have hbD : b D = 0 := by
      have hc := congr_arg (fun p : Polynomial R => p.coeff (2 * D + 1)) hsum
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      have hs1 : ∑ x ∈ Finset.range D,
          (Polynomial.C (a x) * (1 - Polynomial.X ^ 2) ^ x).coeff (2 * D + 1) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          coeff_C_mul_one_sub_X_sq_pow_of_gt (a x) x (2 * D + 1) (by
            have := Finset.mem_range.mp hx; omega)
      have hs2 : (Polynomial.C (a D) * (1 - Polynomial.X ^ 2) ^ D).coeff (2 * D + 1) = 0 :=
        coeff_C_mul_one_sub_X_sq_pow_of_gt (a D) D (2 * D + 1) (by omega)
      have hs3 : ∑ x ∈ Finset.range D,
          (Polynomial.X * (Polynomial.C (b x) * (1 - Polynomial.X ^ 2) ^ x)).coeff (2 * D + 1) =
          0 :=
        Finset.sum_eq_zero fun x hx =>
          coeff_X_mul_C_mul_one_sub_X_sq_pow_of_gt (b x) x (2 * D + 1) (by
            have := Finset.mem_range.mp hx; omega)
      have hs4 : (Polynomial.X * (Polynomial.C (b D) * (1 - Polynomial.X ^ 2) ^ D)).coeff
          (2 * D + 1) = b D * (-1 : R) ^ D := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_one_sub_X_sq_pow_top]
      rw [hs1, hs2, hs3, hs4] at hc
      simp only [zero_add] at hc
      have hmul := congr_arg (fun t : R => t * (-1 : R) ^ D) hc
      simp only [zero_mul] at hmul
      calc b D = b D * ((-1 : R) ^ D * (-1 : R) ^ D) := by
            rw [← mul_pow]; norm_num
        _ = b D * (-1 : R) ^ D * (-1 : R) ^ D := by ring
        _ = 0 := hmul
    have haD : a D = 0 := by
      have hc := congr_arg (fun p : Polynomial R => p.coeff (2 * D)) hsum
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, hbD,
        map_zero, zero_mul, mul_zero, add_zero] at hc
      have hs1 : ∑ x ∈ Finset.range D,
          (Polynomial.C (a x) * (1 - Polynomial.X ^ 2) ^ x).coeff (2 * D) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          coeff_C_mul_one_sub_X_sq_pow_of_gt (a x) x (2 * D) (by
            have := Finset.mem_range.mp hx; omega)
      have hs2 : (Polynomial.C (a D) * (1 - Polynomial.X ^ 2) ^ D).coeff (2 * D) =
          a D * (-1 : R) ^ D := by
        rw [Polynomial.coeff_C_mul, coeff_one_sub_X_sq_pow_top]
      have hs3 : ∑ x ∈ Finset.range D,
          (Polynomial.X * (Polynomial.C (b x) * (1 - Polynomial.X ^ 2) ^ x)).coeff (2 * D) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          coeff_X_mul_C_mul_one_sub_X_sq_pow_of_gt (b x) x (2 * D) (by
            have := Finset.mem_range.mp hx; omega)
      rw [hs1, hs2, hs3] at hc
      simp only [zero_add, add_zero] at hc
      have hmul := congr_arg (fun t : R => t * (-1 : R) ^ D) hc
      simp only [zero_mul] at hmul
      calc a D = a D * ((-1 : R) ^ D * (-1 : R) ^ D) := by
            rw [← mul_pow]; norm_num
        _ = a D * (-1 : R) ^ D * (-1 : R) ^ D := by ring
        _ = 0 := hmul
    have hprev :
        (∑ d ∈ Finset.range D, Polynomial.C (a d) * (1 - Polynomial.X ^ 2) ^ d) +
        Polynomial.X *
          (∑ d ∈ Finset.range D, Polynomial.C (b d) * (1 - Polynomial.X ^ 2) ^ d) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, haD, hbD] at h
      simpa using h
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact ih a b hprev d hlt
    · exact ⟨haD, hbD⟩

/-! ### Part 2: Homogeneous polynomial scaling lemma -/

private lemma aeval_smul_of_isHomogeneous {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {d : ℕ} {H : MvPolynomial σ R} (hH : H.IsHomogeneous d) (lam : S) (v : σ → S) :
    MvPolynomial.aeval (fun k => lam * v k) H = lam ^ d * MvPolynomial.aeval v H := by
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ k ∈ m.support, m k = d := by
    have := hH (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hprod : ∏ k ∈ m.support, (lam * v k) ^ m k =
      lam ^ (∑ k ∈ m.support, m k) * ∏ k ∈ m.support, v k ^ m k := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg]
  ring

private lemma sum_homogeneousComponent_of_gt {σ R : Type*} [CommSemiring R]
    (q : MvPolynomial σ R) {N : ℕ} (hN : q.totalDegree < N) :
    ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d q = q := by
  calc ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d q
      = ∑ d ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent d q :=
        (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun d _ hd =>
          MvPolynomial.homogeneousComponent_eq_zero d q (by
            simp only [Finset.mem_range] at hd; omega)).symm
    _ = q := MvPolynomial.sum_homogeneousComponent q

/-! ### Part 3: Algebraic suspension ideal `J` and properties of `zeroLocus ℂ J` -/

section AlgebraicSuspension

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- The algebraic suspension ring homomorphism
`Φ : ℂ[z, y₀, …, y_{n-1}] → (ℂ[x₀, …, x_{n-1}] / I)[T]` sending `z ↦ T` and
`y_i ↦ (1 - T^2) * x̄_i`. -/
private noncomputable def suspHom :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) :=
  MvPolynomial.aeval (Fin.cons Polynomial.X fun i : Fin n =>
    (1 - Polynomial.X ^ 2) * Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)))

/-- The defining ideal `J = ker Φ` of the algebraic suspension `Y ⊆ ℂ^{n+1}`. -/
noncomputable def suspIdeal : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  RingHom.ker (suspHom I).toRingHom

lemma suspIdeal_isPrime (hI : I.IsPrime) : (suspIdeal I).IsPrime := by
  have : I.IsPrime := hI
  have : IsDomain (MvPolynomial (Fin n) ℂ ⧸ I) := Ideal.Quotient.isDomain I
  exact RingHom.ker_isPrime (suspHom I).toRingHom

/-- Substitution `w ↦ 1 - z^2`, `y_i ↦ y_i` on `MvPolynomial (Fin (n + 1)) ℂ`. -/
private noncomputable def substW :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (Fin.cons (1 - MvPolynomial.X 0 ^ 2) fun i : Fin n => MvPolynomial.X i.succ)

/-- Evaluation `w ↦ 1`, `y_i ↦ x_i` from `MvPolynomial (Fin (n + 1)) ℂ` to
`MvPolynomial (Fin n) ℂ`. -/
private noncomputable def evalW1 :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Fin.cons 1 fun i : Fin n => MvPolynomial.X i)

/-- Even `z`-degree part of `P` rewritten in `w = 1 - z^2`. -/
private noncomputable def polyQ0 (P : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  let p := MvPolynomial.finSuccEquiv ℂ n P
  ∑ k ∈ Finset.range (p.natDegree + 1),
    MvPolynomial.rename Fin.succ (p.coeff (2 * k)) * (1 - MvPolynomial.X 0) ^ k

/-- Odd `z`-degree part of `P` rewritten in `w = 1 - z^2`. -/
private noncomputable def polyQ1 (P : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  let p := MvPolynomial.finSuccEquiv ℂ n P
  ∑ k ∈ Finset.range (p.natDegree + 1),
    MvPolynomial.rename Fin.succ (p.coeff (2 * k + 1)) * (1 - MvPolynomial.X 0) ^ k

private lemma substW_rename_succ (g : MvPolynomial (Fin n) ℂ) :
    substW (MvPolynomial.rename Fin.succ g) = MvPolynomial.rename Fin.succ g := by
  have h : (substW (n := n)).comp (MvPolynomial.rename Fin.succ) =
      MvPolynomial.rename Fin.succ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substW]
  exact AlgHom.congr_fun h g

private lemma finSuccEquiv_rename_succ (g : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename Fin.succ g) = Polynomial.C g := by
  have h : (MvPolynomial.finSuccEquiv ℂ n).toAlgHom.comp (MvPolynomial.rename Fin.succ) =
      (Polynomial.CAlgHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [MvPolynomial.finSuccEquiv_X_succ]
  exact AlgHom.congr_fun h g

private lemma substW_one_sub_X_zero :
    substW (1 - MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) =
      MvPolynomial.X 0 ^ 2 := by
  simp [substW]

private lemma poly_decomp (P : MvPolynomial (Fin (n + 1)) ℂ) :
    substW (polyQ0 P) + MvPolynomial.X 0 * substW (polyQ1 P) = P := by
  apply (MvPolynomial.finSuccEquiv ℂ n).injective
  set p := MvPolynomial.finSuccEquiv ℂ n P
  have h0 : MvPolynomial.finSuccEquiv ℂ n (substW (polyQ0 P)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff (2 * k)) * Polynomial.X ^ (2 * k) := by
    simp only [polyQ0, map_sum, map_mul, map_pow, substW_rename_succ, substW_one_sub_X_zero,
      finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero, ← pow_mul]
    rfl
  have h1 : MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X 0 * substW (polyQ1 P)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) := by
    simp only [polyQ1, map_mul, map_sum, map_pow, substW_rename_succ, substW_one_sub_X_zero,
      finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero, ← pow_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [map_add, h0, h1]
  apply Polynomial.ext
  intro m
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hodd : ∑ x ∈ Finset.range (p.natDegree + 1),
        (if 2 * k = 2 * x + 1 then p.coeff (2 * x + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg (by omega)
    rw [hodd, add_zero]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        exact if_neg (by omega)
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hzero : ∑ x ∈ Finset.range (p.natDegree + 1),
          (if 2 * k = 2 * x then p.coeff (2 * x) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          if_neg (by have := Finset.mem_range.mp hx; omega)
      rw [hzero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := 2 * k) (by omega)).symm
  · have heven : ∑ x ∈ Finset.range (p.natDegree + 1),
        (if 2 * k + 1 = 2 * x then p.coeff (2 * x) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg (by omega)
    rw [heven, zero_add]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        exact if_neg (by omega)
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hzero : ∑ x ∈ Finset.range (p.natDegree + 1),
          (if 2 * k + 1 = 2 * x + 1 then p.coeff (2 * x + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          if_neg (by have := Finset.mem_range.mp hx; omega)
      rw [hzero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := 2 * k + 1) (by omega)).symm

private lemma suspHom_substW_of_isHomogeneous {d : ℕ} {H : MvPolynomial (Fin (n + 1)) ℂ}
    (hH : H.IsHomogeneous d) :
    suspHom I (substW H) =
      Polynomial.C (Ideal.Quotient.mk I (evalW1 H)) * (1 - Polynomial.X ^ 2) ^ d := by
  let wPoly : Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) := 1 - Polynomial.X ^ 2
  let baseVec : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) :=
    Fin.cons 1 (fun i : Fin n => Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)))
  have hcomp : (suspHom I).comp substW =
      MvPolynomial.aeval (fun k : Fin (n + 1) => wPoly * baseVec k) := by
    apply MvPolynomial.algHom_ext
    intro k
    refine Fin.cases ?_ ?_ k
    · simp [suspHom, substW, wPoly, baseVec]
    · intro i
      simp [suspHom, substW, wPoly, baseVec]
  have h1 : suspHom I (substW H) = ((suspHom I).comp substW) H := rfl
  rw [h1, hcomp, aeval_smul_of_isHomogeneous hH]
  have h2 : MvPolynomial.aeval baseVec H =
      Polynomial.C (Ideal.Quotient.mk I (evalW1 H)) := by
    have heq : MvPolynomial.aeval baseVec =
        ((Polynomial.CAlgHom : _ →ₐ[ℂ] Polynomial _).comp
          ((Ideal.Quotient.mkₐ ℂ I).comp (evalW1 (n := n)))) := by
      apply MvPolynomial.algHom_ext
      intro k
      refine Fin.cases ?_ ?_ k
      · simp [evalW1, baseVec]
      · intro i
        simp [evalW1, baseVec]
    exact AlgHom.congr_fun heq H
  rw [h2]
  dsimp only [wPoly]
  ring

private lemma suspHom_rename_succ_of_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin n) ℂ}
    (hg : g.IsHomogeneous d) :
    suspHom I (MvPolynomial.rename Fin.succ g) =
      Polynomial.C (Ideal.Quotient.mk I g) * (1 - Polynomial.X ^ 2) ^ d := by
  let wPoly : Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) := 1 - Polynomial.X ^ 2
  let baseVec : Fin n → Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) :=
    fun i => Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i))
  have hcomp : (suspHom I).comp (MvPolynomial.rename Fin.succ) =
      MvPolynomial.aeval (fun i : Fin n => wPoly * baseVec i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [suspHom, wPoly, baseVec]
  have h1 : suspHom I (MvPolynomial.rename Fin.succ g) =
      ((suspHom I).comp (MvPolynomial.rename Fin.succ)) g := rfl
  rw [h1, hcomp, aeval_smul_of_isHomogeneous hg]
  have h2 : MvPolynomial.aeval baseVec g = Polynomial.C (Ideal.Quotient.mk I g) := by
    have heq : MvPolynomial.aeval baseVec =
        ((Polynomial.CAlgHom : _ →ₐ[ℂ] Polynomial _).comp (Ideal.Quotient.mkₐ ℂ I)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [baseVec]
    exact AlgHom.congr_fun heq g
  rw [h2]
  dsimp only [wPoly]
  ring

private lemma homogeneousComponents_mem_suspIdeal {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ∈ suspIdeal I) :
    ∀ d : ℕ,
      substW (MvPolynomial.homogeneousComponent d (polyQ0 P)) ∈ suspIdeal I ∧
      substW (MvPolynomial.homogeneousComponent d (polyQ1 P)) ∈ suspIdeal I ∧
      evalW1 (MvPolynomial.homogeneousComponent d (polyQ0 P)) ∈ I ∧
      evalW1 (MvPolynomial.homogeneousComponent d (polyQ1 P)) ∈ I := by
  have hPhi : suspHom I (substW (polyQ0 P) + MvPolynomial.X 0 * substW (polyQ1 P)) = 0 := by
    rw [poly_decomp P]
    exact hP
  generalize polyQ0 P = q0 at hPhi ⊢
  generalize polyQ1 P = q1 at hPhi ⊢
  set N := max q0.totalDegree q1.totalDegree + 1
  have hQ0 : ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d q0 = q0 :=
    sum_homogeneousComponent_of_gt q0 (by omega)
  have hQ1 : ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d q1 = q1 :=
    sum_homogeneousComponent_of_gt q1 (by omega)
  rw [← hQ0, ← hQ1] at hPhi
  simp only [map_add, map_mul, map_sum] at hPhi
  have hX0 : suspHom I (MvPolynomial.X 0) = Polynomial.X := by simp [suspHom]
  rw [hX0] at hPhi
  have hsum0 :
      ∑ d ∈ Finset.range N,
        suspHom I (substW (MvPolynomial.homogeneousComponent d q0)) =
      ∑ d ∈ Finset.range N,
        Polynomial.C (Ideal.Quotient.mk I
          (evalW1 (MvPolynomial.homogeneousComponent d q0))) *
          (1 - Polynomial.X ^ 2) ^ d :=
    Finset.sum_congr rfl fun d _ =>
      suspHom_substW_of_isHomogeneous I (MvPolynomial.homogeneousComponent_isHomogeneous d _)
  have hsum1 :
      ∑ d ∈ Finset.range N,
        suspHom I (substW (MvPolynomial.homogeneousComponent d q1)) =
      ∑ d ∈ Finset.range N,
        Polynomial.C (Ideal.Quotient.mk I
          (evalW1 (MvPolynomial.homogeneousComponent d q1))) *
          (1 - Polynomial.X ^ 2) ^ d :=
    Finset.sum_congr rfl fun d _ =>
      suspHom_substW_of_isHomogeneous I (MvPolynomial.homogeneousComponent_isHomogeneous d _)
  rw [hsum0, hsum1] at hPhi
  have hall := coeff_eq_zero_of_even_odd_one_sub_sq N _ _ hPhi
  intro d
  by_cases hd : d < N
  · obtain ⟨ha, hb⟩ := hall d hd
    have haI : evalW1 (MvPolynomial.homogeneousComponent d q0) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hbI : evalW1 (MvPolynomial.homogeneousComponent d q1) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp hb
    refine ⟨?_, ?_, haI, hbI⟩
    · change suspHom I (substW (MvPolynomial.homogeneousComponent d q0)) = 0
      rw [suspHom_substW_of_isHomogeneous I (MvPolynomial.homogeneousComponent_isHomogeneous d _),
        ha, map_zero, zero_mul]
    · change suspHom I (substW (MvPolynomial.homogeneousComponent d q1)) = 0
      rw [suspHom_substW_of_isHomogeneous I (MvPolynomial.homogeneousComponent_isHomogeneous d _),
        hb, map_zero, zero_mul]
  · have hz0 : MvPolynomial.homogeneousComponent d q0 = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero d _ (by omega)
    have hz1 : MvPolynomial.homogeneousComponent d q1 = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero d _ (by omega)
    simp [hz0, hz1, suspIdeal]

private lemma aeval_substW (v : Fin (n + 1) → ℂ) (H : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.aeval v (substW H) =
      MvPolynomial.aeval (Fin.cons (1 - (v 0) ^ 2) (Fin.tail v)) H := by
  have h : (MvPolynomial.aeval v).comp substW =
      MvPolynomial.aeval (Fin.cons (1 - (v 0) ^ 2) (Fin.tail v)) := by
    apply MvPolynomial.algHom_ext
    intro k
    refine Fin.cases ?_ ?_ k
    · simp [substW]
    · intro i
      simp [substW, Fin.tail]
  exact AlgHom.congr_fun h H

/-- Lemma 3a: For `x ∈ V(I)` and any `z ∈ ℂ`, `(z, (1 - z^2) • x) ∈ V(J)`. -/
private lemma mem_Y_of_mem_X {x : Fin n → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ I) (z : ℂ) :
    Fin.cons z (fun i => (1 - z ^ 2) * x i) ∈ MvPolynomial.zeroLocus ℂ (suspIdeal I) := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  have hlift_cond : ∀ f ∈ I, (MvPolynomial.aeval x).toRingHom f = 0 := fun f hf =>
    (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
  let evA : MvPolynomial (Fin n) ℂ ⧸ I →+* ℂ :=
    Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hlift_cond
  let evP : Polynomial (MvPolynomial (Fin n) ℂ ⧸ I) →+* ℂ :=
    Polynomial.eval₂RingHom evA z
  have hcomp : evP.comp (suspHom I).toRingHom =
      (MvPolynomial.aeval (Fin.cons z (fun i => (1 - z ^ 2) * x i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : suspHom I (MvPolynomial.C c) =
          Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C c)) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply]
        rfl
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1]
      simp [evP, evA]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [evP, evA, suspHom]
      · intro i
        simp [evP, evA, suspHom]
  have hzero : evP (suspHom I P) = 0 := by
    change evP ((suspHom I).toRingHom P) = 0
    rw [RingHom.mem_ker.mp hP, map_zero]
  have heq : (MvPolynomial.aeval (Fin.cons z (fun i => (1 - z ^ 2) * x i))).toRingHom P =
      evP (suspHom I P) := (RingHom.congr_fun hcomp P).symm
  exact heq.trans hzero

/-- Lemma 3b: For `v ∈ V(J)` with `1 - (v 0)^2 ≠ 0`, `(1 - (v 0)^2)⁻¹ • tail(v) ∈ V(I)`. -/
private lemma mem_X_of_mem_Y {v : Fin (n + 1) → ℂ}
    (hv : v ∈ MvPolynomial.zeroLocus ℂ (suspIdeal I)) (hw : 1 - (v 0) ^ 2 ≠ 0) :
    (fun i => (1 - (v 0) ^ 2)⁻¹ * v i.succ) ∈ MvPolynomial.zeroLocus ℂ I := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  set d := f.totalDegree
  let Ff : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      (1 - MvPolynomial.X 0 ^ 2) ^ (d - k) *
        MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)
  have hFf_mem : Ff ∈ suspIdeal I := by
    change suspHom I Ff = 0
    simp only [Ff, map_sum, map_mul, map_pow, map_sub, map_one]
    have hX0 : suspHom I (MvPolynomial.X 0) = Polynomial.X := by simp [suspHom]
    rw [hX0]
    have hrewrite :
        ∑ k ∈ Finset.range (d + 1),
          (1 - Polynomial.X ^ 2) ^ (d - k) *
            suspHom I (MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)) =
        (1 - Polynomial.X ^ 2) ^ d *
          Polynomial.C (Ideal.Quotient.mk I
            (∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k f)) := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [suspHom_rename_succ_of_isHomogeneous I
        (MvPolynomial.homogeneousComponent_isHomogeneous k f)]
      have hpow : (1 - Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin n) ℂ ⧸ I)) ^ (d - k) *
          (1 - Polynomial.X ^ 2) ^ k = (1 - Polynomial.X ^ 2) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      calc (1 - Polynomial.X ^ 2) ^ (d - k) *
            (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent k f)) *
              (1 - Polynomial.X ^ 2) ^ k)
          = ((1 - Polynomial.X ^ 2) ^ (d - k) * (1 - Polynomial.X ^ 2) ^ k) *
              Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent k f)) := by ring
        _ = (1 - Polynomial.X ^ 2) ^ d *
              Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent k f)) := by
            rw [hpow]
    rw [hrewrite, MvPolynomial.sum_homogeneousComponent f,
      Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, mul_zero]
  have hev : MvPolynomial.aeval v Ff = 0 :=
    (MvPolynomial.mem_zeroLocus_iff.mp hv) Ff hFf_mem
  set w : ℂ := 1 - (v 0) ^ 2
  set x : Fin n → ℂ := fun i => w⁻¹ * v i.succ
  have hcomp_eval :
      MvPolynomial.aeval v Ff = w ^ d * MvPolynomial.aeval x f := by
    simp only [Ff, map_sum, map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hren : MvPolynomial.aeval v
        (MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)) =
        w ^ k * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent k f) := by
      rw [MvPolynomial.aeval_rename]
      have hvec : v ∘ Fin.succ = fun i => w * x i := by
        funext i
        simp [x, mul_inv_cancel_left₀ hw]
      rw [hvec]
      exact aeval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k f) w x
    rw [hren]
    have hpow : w ^ (d - k) * w ^ k = w ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc w ^ (d - k) * (w ^ k * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent k f))
        = (w ^ (d - k) * w ^ k) * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent k f) := by
          ring
      _ = w ^ d * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent k f) := by rw [hpow]
  rw [hcomp_eval] at hev
  exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero d hw)

/-- Lemma 3c: Homotopy scaling invariance of `V(J)`. If `v ∈ V(J)` and
`1 - z'^2 = lam * (1 - (v 0)^2)`, then `(z', lam • tail(v)) ∈ V(J)`. -/
private lemma scaling_mem_Y {v : Fin (n + 1) → ℂ}
    (hv : v ∈ MvPolynomial.zeroLocus ℂ (suspIdeal I)) {z' lam : ℂ}
    (hrel : 1 - z' ^ 2 = lam * (1 - (v 0) ^ 2)) :
    Fin.cons z' (fun i => lam * v i.succ) ∈ MvPolynomial.zeroLocus ℂ (suspIdeal I) := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  have hcomp := homogeneousComponents_mem_suspIdeal I hP
  set v' : Fin (n + 1) → ℂ := Fin.cons z' (fun i => lam * v i.succ)
  have hvec : Fin.cons (1 - (v' 0) ^ 2) (Fin.tail v') =
      fun k => lam * Fin.cons (1 - (v 0) ^ 2) (Fin.tail v) k := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [v', hrel]
    · intro i
      simp [v', Fin.tail]
  have heval_zero : ∀ (H : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ),
      H.IsHomogeneous d → substW H ∈ suspIdeal I → MvPolynomial.aeval v' (substW H) = 0 := by
    intro H d hHd hHmem
    rw [aeval_substW, hvec, aeval_smul_of_isHomogeneous hHd, ← aeval_substW]
    rw [(MvPolynomial.mem_zeroLocus_iff.mp hv) (substW H) hHmem, mul_zero]
  have h0 : MvPolynomial.aeval v' (substW (polyQ0 P)) = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent (polyQ0 P), map_sum, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      heval_zero _ d (MvPolynomial.homogeneousComponent_isHomogeneous d _) (hcomp d).1
  have h1 : MvPolynomial.aeval v' (substW (polyQ1 P)) = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent (polyQ1 P), map_sum, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      heval_zero _ d (MvPolynomial.homogeneousComponent_isHomogeneous d _) (hcomp d).2.1
  rw [← poly_decomp P, map_add, map_mul, h0, h1, mul_zero, add_zero]

/-- Lemma 3d: Both poles `(±1, 0)` lie in `V(J)` whenever `I.IsPrime`. -/
private lemma pole_mem_Y (hI : I.IsPrime) {z₀ : ℂ} (hz₀ : 1 - z₀ ^ 2 = 0) :
    Fin.cons z₀ (fun _ : Fin n => (0 : ℂ)) ∈ MvPolynomial.zeroLocus ℂ (suspIdeal I) := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  have hcomp := homogeneousComponents_mem_suspIdeal I hP
  set v₀ : Fin (n + 1) → ℂ := Fin.cons z₀ (fun _ => 0)
  have hvec0 : Fin.cons (1 - (v₀ 0) ^ 2) (Fin.tail v₀) = fun _ => (0 : ℂ) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [v₀, hz₀]
    · intro i
      simp [v₀]
  have hconst_zero : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0 := by
    intro c hc
    by_contra hne
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ I := by
      have : (1 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c⁻¹ * MvPolynomial.C c := by
        rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      rw [this]
      exact I.mul_mem_left _ hc
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  have heval_zero : ∀ (H : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ),
      H.IsHomogeneous d → evalW1 H ∈ I → MvPolynomial.aeval v₀ (substW H) = 0 := by
    intro H d hHd hHI
    rw [aeval_substW, hvec0]
    cases d with
    | zero =>
      set c : ℂ := MvPolynomial.coeff 0 H
      have hH0 : H = MvPolynomial.C c := by
        rw [← MvPolynomial.homogeneousComponent_eq_self hHd, MvPolynomial.homogeneousComponent_zero]
      rw [hH0] at hHI ⊢
      have hev1 : evalW1 (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) ℂ) = MvPolynomial.C c := by
        simp [evalW1]
      rw [hev1] at hHI
      rw [hconst_zero c hHI]
      simp
    | succ d =>
      have h0vec : (fun _ : Fin (n + 1) => (0 : ℂ)) = fun _ => (0 : ℂ) * (0 : ℂ) := by
        funext _; simp
      rw [h0vec, aeval_smul_of_isHomogeneous hHd, zero_pow (Nat.succ_ne_zero d), zero_mul]
  have h0 : MvPolynomial.aeval v₀ (substW (polyQ0 P)) = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent (polyQ0 P), map_sum, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      heval_zero _ d (MvPolynomial.homogeneousComponent_isHomogeneous d _) (hcomp d).2.2.1
  have h1 : MvPolynomial.aeval v₀ (substW (polyQ1 P)) = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent (polyQ1 P), map_sum, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      heval_zero _ d (MvPolynomial.homogeneousComponent_isHomogeneous d _) (hcomp d).2.2.2
  rw [← poly_decomp P, map_add, map_mul, h0, h1, mul_zero, add_zero]

/-! ### Part 4: Explicit homotopy equivalence `V(J) ≃ₕ Suspension V(I)` -/

private lemma one_sub_sq_ne_zero_of_abs_re_lt_one {z : ℂ} (h1 : -1 < z.re) (h2 : z.re < 1) :
    1 - z ^ 2 ≠ 0 := by
  intro h
  have hsq : z ^ 2 = 1 := by linear_combination -h
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hz | hz
  · have : z = 1 := sub_eq_zero.mp hz
    rw [this] at h2
    norm_num at h2
  · have : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [this] at h1
    norm_num at h1

private lemma one_sub_ne_zero_of_re_le {z : ℂ} (h : z.re ≤ -1 / 2) : 1 - z ≠ 0 := by
  intro hz
  have : z = 1 := (sub_eq_zero.mp hz).symm
  rw [this] at h
  norm_num at h

private lemma one_add_ne_zero_of_re_ge {z : ℂ} (h : 1 / 2 ≤ z.re) : 1 + z ≠ 0 := by
  intro hz
  have : z = -1 := eq_neg_of_add_eq_zero_right hz
  rw [this] at h
  norm_num at h

/-- Clamped suspension parameter `τ(u) = projIcc 0 1 (u + 1/2) ∈ [0, 1]`. -/
private noncomputable def tauParam (u : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (u + 1 / 2)

private lemma continuous_tauParam : Continuous tauParam :=
  continuous_projIcc.comp (continuous_id.add continuous_const)

private lemma tauParam_eq_zero_of_le {u : ℝ} (h : u ≤ -1 / 2) : tauParam u = 0 := by
  dsimp [tauParam]
  exact Set.projIcc_of_le_left (a := (0 : ℝ)) (b := 1) zero_le_one (x := u + 1 / 2) (by linarith)

private lemma tauParam_eq_one_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : tauParam u = 1 := by
  dsimp [tauParam]
  exact Set.projIcc_of_right_le (a := (0 : ℝ)) (b := 1) zero_le_one (x := u + 1 / 2) (by linarith)

/-- Target `z`-coordinate `2 * τ(z.re) - 1 ∈ [-1, 1] ⊂ ℂ`. -/
private noncomputable def zTarget (z : ℂ) : ℂ :=
  ((2 * (tauParam z.re : ℝ) - 1 : ℝ) : ℂ)

private lemma continuous_zTarget : Continuous zTarget :=
  Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_tauParam.comp
      Complex.continuous_re))).sub continuous_const)

private lemma zTarget_of_le {z : ℂ} (h : z.re ≤ -1 / 2) : zTarget z = -1 := by
  simp [zTarget, tauParam_eq_zero_of_le h]

private lemma zTarget_of_ge {z : ℂ} (h : 1 / 2 ≤ z.re) : zTarget z = 1 := by
  simp [zTarget, tauParam_eq_one_of_ge h]
  norm_num

/-- Homotopy `z`-coordinate `(1 - r) * zTarget(z) + r * z`. -/
private noncomputable def zHom (r : unitInterval) (z : ℂ) : ℂ :=
  (((1 - (r : ℝ) : ℝ) : ℂ) * zTarget z) + (((r : ℝ) : ℂ) * z)

private lemma continuous_zHom : Continuous (fun p : unitInterval × ℂ => zHom p.1 p.2) := by
  have h1 : Continuous (fun p : unitInterval × ℂ => ((1 - (p.1 : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have h2 : Continuous (fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  exact (h1.mul (continuous_zTarget.comp continuous_snd)).add (h2.mul continuous_snd)

/-- Continuous scaling factor `Λ(r, z)` satisfying `1 - zHom(r, z)^2 = Λ(r, z) * (1 - z^2)`. -/
private noncomputable def lamHom (r : unitInterval) (z : ℂ) : ℂ :=
  if z.re ≤ -1 / 2 then
    ((r : ℝ) : ℂ) * (1 - zHom r z) / (1 - z)
  else if 1 / 2 ≤ z.re then
    ((r : ℝ) : ℂ) * (1 + zHom r z) / (1 + z)
  else
    (1 - zHom r z ^ 2) / (1 - z ^ 2)

private lemma lamHom_spec (r : unitInterval) (z : ℂ) :
    1 - zHom r z ^ 2 = lamHom r z * (1 - z ^ 2) := by
  unfold lamHom
  split_ifs with hS hN
  · have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_re_le hS
    have hzt : zTarget z = -1 := zTarget_of_le hS
    have h1plus : 1 + zHom r z = ((r : ℝ) : ℂ) * (1 + z) := by
      simp [zHom, hzt]
      ring
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]
    field_simp [hne]
    linear_combination (1 - zHom r z) * h1plus
  · have hne : 1 + z ≠ 0 := one_add_ne_zero_of_re_ge hN
    have hzt : zTarget z = 1 := zTarget_of_ge hN
    have h1minus : 1 - zHom r z = ((r : ℝ) : ℂ) * (1 - z) := by
      simp [zHom, hzt]
      ring
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]
    field_simp [hne]
    linear_combination (1 + zHom r z) * h1minus
  · have hne : 1 - z ^ 2 ≠ 0 :=
      one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith) (by linarith)
    field_simp [hne]

private lemma lamHom_eq_mid {r : unitInterval} {z : ℂ} (h1 : -1 / 2 ≤ z.re) (h2 : z.re ≤ 1 / 2) :
    lamHom r z = (1 - zHom r z ^ 2) / (1 - z ^ 2) := by
  have hne : 1 - z ^ 2 ≠ 0 :=
    one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith) (by linarith)
  have hspec := lamHom_spec r z
  exact eq_div_of_mul_eq hne hspec.symm

private lemma lamHom_eq_north {r : unitInterval} {z : ℂ} (h : 1 / 2 ≤ z.re) :
    lamHom r z = ((r : ℝ) : ℂ) * (1 + zHom r z) / (1 + z) := by
  unfold lamHom
  rw [if_neg (by linarith), if_pos h]

private lemma continuous_lamHom : Continuous (fun p : unitInterval × ℂ => lamHom p.1 p.2) := by
  rw [← continuousOn_univ]
  set CS : Set (unitInterval × ℂ) := {p | p.2.re ≤ -1 / 2}
  set CM : Set (unitInterval × ℂ) := {p | -1 / 2 ≤ p.2.re ∧ p.2.re ≤ 1 / 2}
  set CN : Set (unitInterval × ℂ) := {p | 1 / 2 ≤ p.2.re}
  have hCS_cl : IsClosed CS :=
    isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const
  have hCM_cl : IsClosed CM :=
    (isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      (isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const)
  have hCN_cl : IsClosed CN :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
  have hr_cont : Continuous (fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hS : ContinuousOn (fun p : unitInterval × ℂ => lamHom p.1 p.2) CS := by
    have hg : ContinuousOn
        (fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ) * (1 - zHom p.1 p.2) / (1 - p.2)) CS :=
      (hr_cont.mul (continuous_const.sub continuous_zHom)).continuousOn.div
        (continuous_const.sub continuous_snd).continuousOn
        fun p hp => one_sub_ne_zero_of_re_le hp
    exact hg.congr fun p hp => by
      have hp' : p.2.re ≤ -1 / 2 := hp
      simp [lamHom, hp']
  have hM : ContinuousOn (fun p : unitInterval × ℂ => lamHom p.1 p.2) CM := by
    have hg : ContinuousOn
        (fun p : unitInterval × ℂ => (1 - zHom p.1 p.2 ^ 2) / (1 - p.2 ^ 2)) CM :=
      (continuous_const.sub (continuous_zHom.pow 2)).continuousOn.div
        (continuous_const.sub (continuous_snd.pow 2)).continuousOn
        fun p hp => one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith [hp.1]) (by linarith [hp.2])
    exact hg.congr fun p hp => lamHom_eq_mid hp.1 hp.2
  have hN : ContinuousOn (fun p : unitInterval × ℂ => lamHom p.1 p.2) CN := by
    have hg : ContinuousOn
        (fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ) * (1 + zHom p.1 p.2) / (1 + p.2)) CN :=
      (hr_cont.mul (continuous_const.add continuous_zHom)).continuousOn.div
        (continuous_const.add continuous_snd).continuousOn
        fun p hp => one_add_ne_zero_of_re_ge hp
    exact hg.congr fun p hp => lamHom_eq_north hp
  have hunion : CS ∪ CM ∪ CN = Set.univ := by
    ext p
    simp only [CS, CM, CN, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h1 : p.2.re ≤ -1 / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.2.re ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← hunion]
  exact (hS.union_of_isClosed hM hCS_cl hCM_cl).union_of_isClosed hN (hCS_cl.union hCM_cl) hCN_cl

private def suspMk {X : Type*} (a : Bool ⊕ (X × unitInterval)) : Suspension X :=
  Quot.mk (SuspensionRel X) a

/-- Forward map `Y → Suspension X`. -/
private noncomputable def toSuspFun (v : MvPolynomial.zeroLocus ℂ (suspIdeal I)) :
    Suspension (MvPolynomial.zeroLocus ℂ I) :=
  if hS : (v.1 0).re ≤ -1 / 2 then
    suspMk (Sum.inl false)
  else if hN : 1 / 2 ≤ (v.1 0).re then
    suspMk (Sum.inl true)
  else
    suspMk (Sum.inr (
      ⟨fun i => (1 - (v.1 0) ^ 2)⁻¹ * v.1 i.succ,
        mem_X_of_mem_Y I v.2 (one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith) (by linarith))⟩,
      tauParam (v.1 0).re))

private lemma toSuspFun_of_le (v : MvPolynomial.zeroLocus ℂ (suspIdeal I))
    (h : (v.1 0).re ≤ -1 / 2) :
    toSuspFun I v = suspMk (Sum.inl false) := by
  unfold toSuspFun
  rw [dif_pos h]

private lemma toSuspFun_of_ge (v : MvPolynomial.zeroLocus ℂ (suspIdeal I))
    (h : 1 / 2 ≤ (v.1 0).re) :
    toSuspFun I v = suspMk (Sum.inl true) := by
  unfold toSuspFun
  rw [dif_neg (by linarith), dif_pos h]

private lemma toSuspFun_of_lt (v : MvPolynomial.zeroLocus ℂ (suspIdeal I))
    (h1 : -1 / 2 < (v.1 0).re) (h2 : (v.1 0).re < 1 / 2) :
    toSuspFun I v = suspMk (Sum.inr (
      ⟨fun i => (1 - (v.1 0) ^ 2)⁻¹ * v.1 i.succ,
        mem_X_of_mem_Y I v.2 (one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith) (by linarith))⟩,
      tauParam (v.1 0).re)) := by
  unfold toSuspFun
  rw [dif_neg (by linarith), dif_neg (by linarith)]

private lemma continuous_toSuspFun : Continuous (toSuspFun I) := by
  rw [← continuousOn_univ]
  set Y := MvPolynomial.zeroLocus ℂ (suspIdeal I)
  set CS : Set Y := {v | (v.1 0).re ≤ -1 / 2}
  set CM : Set Y := {v | -1 / 2 ≤ (v.1 0).re ∧ (v.1 0).re ≤ 1 / 2}
  set CN : Set Y := {v | 1 / 2 ≤ (v.1 0).re}
  have hz_cont : Continuous (fun v : Y => v.1 0) :=
    (continuous_apply (0 : Fin (n + 1))).comp continuous_subtype_val
  have hre_cont : Continuous (fun v : Y => (v.1 0).re) :=
    Complex.continuous_re.comp hz_cont
  have hCS_cl : IsClosed CS := isClosed_le hre_cont continuous_const
  have hCM_cl : IsClosed CM :=
    (isClosed_le continuous_const hre_cont).inter (isClosed_le hre_cont continuous_const)
  have hCN_cl : IsClosed CN := isClosed_le continuous_const hre_cont
  have hS : ContinuousOn (toSuspFun I) CS :=
    continuousOn_const.congr fun v hv => toSuspFun_of_le I v hv
  have hN : ContinuousOn (toSuspFun I) CN :=
    continuousOn_const.congr fun v hv => toSuspFun_of_ge I v hv
  have hM : ContinuousOn (toSuspFun I) CM := by
    let gX : CM → MvPolynomial.zeroLocus ℂ I := fun v =>
      ⟨fun i => (1 - (v.1.1 0) ^ 2)⁻¹ * v.1.1 i.succ,
        mem_X_of_mem_Y I v.1.2 (one_sub_sq_ne_zero_of_abs_re_lt_one
          (by linarith [v.2.1]) (by linarith [v.2.2]))⟩
    have hgX : Continuous gX := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have hzM : Continuous (fun v : CM => v.1.1 0) := hz_cont.comp continuous_subtype_val
      have hne : ∀ v : CM, 1 - (v.1.1 0) ^ 2 ≠ 0 := fun v =>
        one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith [v.2.1]) (by linarith [v.2.2])
      exact ((continuous_const.sub (hzM.pow 2)).inv₀ hne).mul
        (((continuous_apply i.succ).comp continuous_subtype_val).comp continuous_subtype_val)
    have hgM : Continuous (fun v : CM =>
        suspMk (Sum.inr (gX v, tauParam (v.1.1 0).re))) :=
      continuous_quot_mk.comp (continuous_inr.comp
        (hgX.prodMk (continuous_tauParam.comp (hre_cont.comp continuous_subtype_val))))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hgM.congr fun v => ?_
    change suspMk (Sum.inr (gX v, tauParam (v.1.1 0).re)) = toSuspFun I v.1
    by_cases h1 : (v.1.1 0).re ≤ -1 / 2
    · rw [toSuspFun_of_le I v.1 h1, tauParam_eq_zero_of_le h1]
      exact Quot.sound (SuspensionRel.south (gX v))
    · by_cases h2 : 1 / 2 ≤ (v.1.1 0).re
      · rw [toSuspFun_of_ge I v.1 h2, tauParam_eq_one_of_ge h2]
        exact Quot.sound (SuspensionRel.north (gX v))
      · rw [toSuspFun_of_lt I v.1 (by linarith) (by linarith)]
  have hunion : CS ∪ CM ∪ CN = Set.univ := by
    ext v
    simp only [CS, CM, CN, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h1 : (v.1 0).re ≤ -1 / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (v.1 0).re ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← hunion]
  exact (hS.union_of_isClosed hM hCS_cl hCM_cl).union_of_isClosed hN (hCS_cl.union hCM_cl) hCN_cl

private noncomputable def toSusp :
    C(MvPolynomial.zeroLocus ℂ (suspIdeal I), Suspension (MvPolynomial.zeroLocus ℂ I)) :=
  ⟨toSuspFun I, continuous_toSuspFun I⟩

/-- Raw pre-quotient backward map `Bool ⊕ (X × I) → Y`. -/
private noncomputable def fromSuspRaw (hI : I.IsPrime) :
    Bool ⊕ (MvPolynomial.zeroLocus ℂ I × unitInterval) →
      MvPolynomial.zeroLocus ℂ (suspIdeal I)
  | Sum.inl false => ⟨Fin.cons (-1) (fun _ => 0), pole_mem_Y I hI (by norm_num)⟩
  | Sum.inl true => ⟨Fin.cons 1 (fun _ => 0), pole_mem_Y I hI (by norm_num)⟩
  | Sum.inr (x, t) =>
    let s : ℂ := ((2 * (t : ℝ) - 1 : ℝ) : ℂ)
    ⟨Fin.cons s (fun i => (1 - s ^ 2) * x.1 i), mem_Y_of_mem_X I x.2 s⟩

private lemma fromSuspRaw_respects (hI : I.IsPrime) :
    ∀ a b, SuspensionRel (MvPolynomial.zeroLocus ℂ I) a b →
      fromSuspRaw I hI a = fromSuspRaw I hI b := by
  intro a b hab
  cases hab with
  | south x =>
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [fromSuspRaw]
    · intro i
      simp [fromSuspRaw]
  | north x =>
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [fromSuspRaw]; norm_num
    · intro i
      simp [fromSuspRaw]; norm_num

private lemma continuous_fromSuspRaw (hI : I.IsPrime) : Continuous (fromSuspRaw I hI) := by
  have heq : fromSuspRaw I hI =
      Sum.elim (fun b : Bool => fromSuspRaw I hI (Sum.inl b))
        (fun p : MvPolynomial.zeroLocus ℂ I × unitInterval => fromSuspRaw I hI (Sum.inr p)) := by
    funext s
    cases s <;> rfl
  rw [heq]
  refine Continuous.sumElim continuous_of_discreteTopology ?_
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  refine Fin.cases ?_ ?_ k
  · simp only [Fin.cons_zero]
    exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
  · intro i
    simp only [Fin.cons_succ]
    have hs : Continuous (fun p : MvPolynomial.zeroLocus ℂ I × unitInterval =>
        ((2 * (p.2 : ℝ) - 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
    exact (continuous_const.sub (hs.pow 2)).mul
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_fst)

/-- Backward map `Suspension X → Y`. -/
private noncomputable def fromSusp (hI : I.IsPrime) :
    C(Suspension (MvPolynomial.zeroLocus ℂ I), MvPolynomial.zeroLocus ℂ (suspIdeal I)) :=
  ⟨Quot.lift (fromSuspRaw I hI) (fromSuspRaw_respects I hI),
    continuous_quot_lift _ (continuous_fromSuspRaw I hI)⟩

private lemma fromSusp_suspMk (hI : I.IsPrime)
    (a : Bool ⊕ (MvPolynomial.zeroLocus ℂ I × unitInterval)) :
    fromSusp I hI (suspMk a) = fromSuspRaw I hI a :=
  rfl

/-- Left homotopy `(fromSusp ∘ toSusp) ~ id_Y`. -/
private noncomputable def leftHomotopy (hI : I.IsPrime) :
    ContinuousMap.Homotopy ((fromSusp I hI).comp (toSusp I)) (ContinuousMap.id _) where
  toFun := fun p =>
    ⟨Fin.cons (zHom p.1 (p.2.1 0)) (fun i => lamHom p.1 (p.2.1 0) * p.2.1 i.succ),
      scaling_mem_Y I p.2.2 (lamHom_spec p.1 (p.2.1 0))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have hz : Continuous (fun p : unitInterval × MvPolynomial.zeroLocus ℂ (suspIdeal I) =>
        (p.1, p.2.1 0)) :=
      continuous_fst.prodMk ((continuous_apply (0 : Fin (n + 1))).comp
        (continuous_subtype_val.comp continuous_snd))
    refine Fin.cases ?_ ?_ k
    · exact continuous_zHom.comp hz
    · intro i
      exact (continuous_lamHom.comp hz).mul
        ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_snd))
  map_zero_left := by
    intro v
    apply Subtype.ext
    funext k
    dsimp only [ContinuousMap.comp_apply]
    change Fin.cons (α := fun _ => ℂ) (zHom 0 (v.1 0)) (fun i => lamHom 0 (v.1 0) * v.1 i.succ) k =
      (fromSusp I hI (toSuspFun I v)).1 k
    have hz0 : zHom 0 (v.1 0) = zTarget (v.1 0) := by simp [zHom]
    by_cases hS : (v.1 0).re ≤ -1 / 2
    · rw [toSuspFun_of_le I v hS, fromSusp_suspMk]
      have hlam0 : lamHom 0 (v.1 0) = 0 := by simp [lamHom, hS]
      rw [hz0, zTarget_of_le hS, hlam0]
      refine Fin.cases ?_ ?_ k <;> simp [fromSuspRaw]
    · by_cases hN : 1 / 2 ≤ (v.1 0).re
      · rw [toSuspFun_of_ge I v hN, fromSusp_suspMk]
        have hlam0 : lamHom 0 (v.1 0) = 0 := by simp [lamHom_eq_north hN]
        rw [hz0, zTarget_of_ge hN, hlam0]
        refine Fin.cases ?_ ?_ k <;> simp [fromSuspRaw]
      · rw [toSuspFun_of_lt I v (by linarith) (by linarith), fromSusp_suspMk]
        have hlam : lamHom 0 (v.1 0) = (1 - zTarget (v.1 0) ^ 2) / (1 - (v.1 0) ^ 2) := by
          rw [lamHom_eq_mid (by linarith) (by linarith), hz0]
        rw [hz0, hlam]
        refine Fin.cases ?_ ?_ k
        · simp [fromSuspRaw, zTarget]
        · intro i
          simp only [fromSuspRaw, Fin.cons_succ, zTarget, div_eq_mul_inv]
          ring
  map_one_left := by
    intro v
    apply Subtype.ext
    funext k
    dsimp only [ContinuousMap.id_apply]
    have hz1 : zHom 1 (v.1 0) = v.1 0 := by simp [zHom]
    have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hlam1 : lamHom 1 (v.1 0) = 1 := by
      unfold lamHom
      split_ifs with hS hN
      · rw [hz1, hcoe1, Complex.ofReal_one, one_mul,
          div_self (one_sub_ne_zero_of_re_le hS)]
      · rw [hz1, hcoe1, Complex.ofReal_one, one_mul,
          div_self (one_add_ne_zero_of_re_ge hN)]
      · rw [hz1, div_self (one_sub_sq_ne_zero_of_abs_re_lt_one (by linarith) (by linarith))]
    rw [hz1, hlam1]
    refine Fin.cases ?_ ?_ k
    · simp
    · intro i
      simp

/-- Interpolated parameter `(1 - r) * τ(2t - 1) + r * t ∈ [0, 1]` for the right homotopy. -/
private noncomputable def rightParam (t r : unitInterval) : unitInterval :=
  ⟨(1 - (r : ℝ)) * (tauParam (2 * (t : ℝ) - 1) : ℝ) + (r : ℝ) * (t : ℝ), by
    have hr0 : 0 ≤ (r : ℝ) := unitInterval.nonneg r
    have hr1 : 0 ≤ 1 - (r : ℝ) := unitInterval.one_minus_nonneg r
    have htau0 : 0 ≤ (tauParam (2 * (t : ℝ) - 1) : ℝ) := unitInterval.nonneg _
    have htau1 : (tauParam (2 * (t : ℝ) - 1) : ℝ) ≤ 1 := unitInterval.le_one _
    have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
    constructor
    · nlinarith
    · nlinarith⟩

private lemma continuous_rightParam :
    Continuous (fun p : unitInterval × unitInterval => rightParam p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : unitInterval × unitInterval => 1 - (p.2 : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun p : unitInterval × unitInterval =>
      (tauParam (2 * (p.1 : ℝ) - 1) : ℝ)) :=
    continuous_subtype_val.comp (continuous_tauParam.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))
  have h3 : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ) * (p.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  exact (h1.mul h2).add h3

private lemma rightParam_zero_left (r : unitInterval) : rightParam 0 r = 0 := by
  apply Subtype.ext
  have htau : tauParam (-1) = 0 := tauParam_eq_zero_of_le (by norm_num)
  simp [rightParam, htau]

private lemma rightParam_one_left (r : unitInterval) : rightParam 1 r = 1 := by
  apply Subtype.ext
  have htau : tauParam (2 - 1) = 1 := tauParam_eq_one_of_ge (by norm_num)
  simp [rightParam, htau]

/-- Raw curried homotopy `(Bool ⊕ (X × I)) × I → Suspension X`. -/
private noncomputable def rightHomRaw :
    (Bool ⊕ (MvPolynomial.zeroLocus ℂ I × unitInterval)) × unitInterval →
      Suspension (MvPolynomial.zeroLocus ℂ I)
  | (Sum.inl b, _) => Quot.mk _ (Sum.inl b)
  | (Sum.inr (x, t), r) => Quot.mk _ (Sum.inr (x, rightParam t r))

private lemma continuous_rightHomRaw : Continuous (rightHomRaw I) := by
  let g : (Bool × unitInterval) ⊕ ((MvPolynomial.zeroLocus ℂ I × unitInterval) × unitInterval) →
      Suspension (MvPolynomial.zeroLocus ℂ I) :=
    Sum.elim (fun p => Quot.mk _ (Sum.inl p.1))
      (fun p => Quot.mk _ (Sum.inr (p.1.1, rightParam p.1.2 p.2)))
  let e := Homeomorph.sumProdDistrib (X := Bool)
    (Y := MvPolynomial.zeroLocus ℂ I × unitInterval) (Z := unitInterval)
  have heq : rightHomRaw I = g ∘ e := by
    funext ⟨a, r⟩
    cases a <;> rfl
  rw [heq]
  refine Continuous.comp ?_ e.continuous
  refine Continuous.sumElim ?_ ?_
  · exact continuous_quot_mk.comp (continuous_inl.comp continuous_fst)
  · exact continuous_quot_mk.comp (continuous_inr.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_rightParam.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- Curried map `Suspension X → C(unitInterval, Suspension X)` for the right homotopy. -/
private noncomputable def rightHomCurried :
    C(Suspension (MvPolynomial.zeroLocus ℂ I),
      C(unitInterval, Suspension (MvPolynomial.zeroLocus ℂ I))) := by
  let rawC : C(Bool ⊕ (MvPolynomial.zeroLocus ℂ I × unitInterval),
      C(unitInterval, Suspension (MvPolynomial.zeroLocus ℂ I))) :=
    ContinuousMap.curry ⟨rightHomRaw I, continuous_rightHomRaw I⟩
  have hresp : ∀ a b, SuspensionRel (MvPolynomial.zeroLocus ℂ I) a b → rawC a = rawC b := by
    intro a b hab
    cases hab with
    | south x =>
      ext r
      change Quot.mk _ (Sum.inr (x, rightParam 0 r)) = Quot.mk _ (Sum.inl false)
      rw [rightParam_zero_left]
      exact Quot.sound (SuspensionRel.south x)
    | north x =>
      ext r
      change Quot.mk _ (Sum.inr (x, rightParam 1 r)) = Quot.mk _ (Sum.inl true)
      rw [rightParam_one_left]
      exact Quot.sound (SuspensionRel.north x)
  exact ⟨Quot.lift rawC hresp, continuous_quot_lift _ rawC.continuous⟩

/-- Right homotopy `(toSusp ∘ fromSusp) ~ id_{Suspension X}`. -/
private noncomputable def rightHomotopy (hI : I.IsPrime) :
    ContinuousMap.Homotopy ((toSusp I).comp (fromSusp I hI)) (ContinuousMap.id _) where
  toFun := fun p => rightHomCurried I p.2 p.1
  continuous_toFun :=
    (ContinuousMap.continuous_uncurry_of_continuous (rightHomCurried I)).comp continuous_swap
  map_zero_left := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    cases a with
    | inl b =>
      cases b
      · change Quot.mk _ (Sum.inl false) = toSuspFun I (fromSuspRaw I hI (Sum.inl false))
        exact (toSuspFun_of_le I _ (by simp [fromSuspRaw]; norm_num)).symm
      · change Quot.mk _ (Sum.inl true) = toSuspFun I (fromSuspRaw I hI (Sum.inl true))
        exact (toSuspFun_of_ge I _ (by simp [fromSuspRaw]; norm_num)).symm
    | inr xt =>
      rcases xt with ⟨x, t⟩
      change Quot.mk _ (Sum.inr (x, rightParam t 0)) =
        toSuspFun I (fromSuspRaw I hI (Sum.inr (x, t)))
      have hrp : rightParam t 0 = tauParam (2 * (t : ℝ) - 1) := by
        apply Subtype.ext
        simp [rightParam]
      rw [hrp]
      have hre : ((fromSuspRaw I hI (Sum.inr (x, t))).1 0).re = 2 * (t : ℝ) - 1 := by
        simp [fromSuspRaw]
      by_cases hS : 2 * (t : ℝ) - 1 ≤ -1 / 2
      · rw [toSuspFun_of_le I _ (by rw [hre]; exact hS), tauParam_eq_zero_of_le hS]
        exact Quot.sound (SuspensionRel.south x)
      · by_cases hN : 1 / 2 ≤ 2 * (t : ℝ) - 1
        · rw [toSuspFun_of_ge I _ (by rw [hre]; exact hN), tauParam_eq_one_of_ge hN]
          exact Quot.sound (SuspensionRel.north x)
        · rw [toSuspFun_of_lt I _ (by rw [hre]; linarith) (by rw [hre]; linarith)]
          change suspMk (Sum.inr (x, tauParam (2 * (t : ℝ) - 1))) = suspMk (Sum.inr _)
          apply congr_arg suspMk
          apply congr_arg Sum.inr
          apply Prod.ext
          · apply Subtype.ext
            funext i
            simp only [fromSuspRaw, Fin.cons_zero, Fin.cons_succ]
            have hne : 1 - (((2 * (t : ℝ) - 1 : ℝ) : ℂ) ^ 2) ≠ 0 := by
              refine one_sub_sq_ne_zero_of_abs_re_lt_one ?_ ?_
              · simp only [Complex.ofReal_re]; linarith
              · simp only [Complex.ofReal_re]; linarith
            exact (inv_mul_cancel_left₀ hne (x.1 i)).symm
          · dsimp only
            rw [hre]
  map_one_left := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    cases a with
    | inl b => rfl
    | inr xt =>
      rcases xt with ⟨x, t⟩
      change Quot.mk _ (Sum.inr (x, rightParam t 1)) = Quot.mk _ (Sum.inr (x, t))
      have hrp : rightParam t 1 = t := by
        apply Subtype.ext
        simp [rightParam]
      rw [hrp]

/-- The homotopy equivalence `V(J) ≃ₕ Suspension V(I)`. -/
noncomputable def suspHomotopyEquiv (hI : I.IsPrime) :
    ContinuousMap.HomotopyEquiv
      (MvPolynomial.zeroLocus ℂ (suspIdeal I))
      (Suspension (MvPolynomial.zeroLocus ℂ I)) where
  toFun := toSusp I
  invFun := fromSusp I hI
  left_inv := ⟨leftHomotopy I hI⟩
  right_inv := ⟨rightHomotopy I hI⟩

end AlgebraicSuspension

end MO401200Proof

theorem OMA.solution : type_of% @OMA.S_mo_401200.main := by
  intro n I hI
  exact ⟨n + 1, MO401200Proof.suspIdeal I, MO401200Proof.suspIdeal_isPrime I hI,
    ⟨MO401200Proof.suspHomotopyEquiv I hI⟩⟩
