import OMAStatements.S_mo_404550
import Mathlib

/-!
# Finite tilted expansion for the expected inverse Gaussian Gram compression

Source: https://mathoverflow.net/questions/404550

Given `0 < m ≤ n` and `0 < a i ≤ b`, let `G(X) = X * diagonal a * Xᵀ` for
`X : Fin m → Fin n → ℝ` with i.i.d. `N(0, 1)` entries. Flipping column `i` negates
off-diagonal entries `(i, j)` while preserving `matrixGaussian m n`, giving `meanEntry = 0`.
Because `G(X) = Y * Yᵀ` is positive semidefinite and `det G` is a nonzero polynomial,
`0 < det G` holds almost everywhere and symmetric idempotence of `Yᵀ G⁻¹ Y` yields
`0 ≤ estimate (diagonal a) X i i ≤ (a i)⁻¹` a.e. By eigenvalue AM-GM and `u ≤ exp u`,
`q(X) = (θ/b)^m exp(-θ ‖X‖²) det G(X)` lies in `(0, 1]` a.e. Identifying `tilted` with
exponentially tilted Gaussian moments of homogeneous polynomials turns `errorFactor` into
`E[(1 - q)^{K+1}]` and `partialEntry` into `E[estimate_{ii} (1 - (1 - q)^{K+1})]`,
giving the two-sided bound and `errorFactor → 0` via dominated convergence.
-/

namespace OMA.P_mo_404550

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology BigOperators

private abbrev Sample (m n : ℕ) := OMA.S_mo_404550.Sample m n
private abbrev Poly (m n : ℕ) := OMA.S_mo_404550.Poly m n

private def IsHomog {σ : Type*} (P : MvPolynomial σ ℝ) (d : ℕ) : Prop :=
  ∀ f ∈ P.support, f.sum (fun _ e => e) = d

private lemma isHomog_zero {σ : Type*} (d : ℕ) : IsHomog (0 : MvPolynomial σ ℝ) d := by
  intro f hf
  simp at hf

private lemma isHomog_C {σ : Type*} (c : ℝ) : IsHomog (MvPolynomial.C c : MvPolynomial σ ℝ) 0 := by
  intro f hf
  rw [MvPolynomial.support_C] at hf
  split_ifs at hf
  · simp at hf
  · simp only [Finset.mem_singleton] at hf
    subst hf
    simp

private lemma isHomog_X {σ : Type*} (i : σ) : IsHomog (MvPolynomial.X i : MvPolynomial σ ℝ) 1 := by
  intro f hf
  rw [MvPolynomial.support_X] at hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  simp

private lemma isHomog_add {σ : Type*} {P Q : MvPolynomial σ ℝ} {d : ℕ}
    (hP : IsHomog P d) (hQ : IsHomog Q d) : IsHomog (P + Q) d := by
  classical
  intro f hf
  rcases Finset.mem_union.mp (MvPolynomial.support_add hf) with h | h
  · exact hP f h
  · exact hQ f h

private lemma isHomog_neg {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : IsHomog P d) : IsHomog (-P) d := by
  intro f hf
  rw [MvPolynomial.support_neg] at hf
  exact hP f hf

private lemma isHomog_smul {σ : Type*} (c : ℝ) {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : IsHomog P d) : IsHomog (c • P) d := by
  intro f hf
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hf
  exact hP f (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hf))

private lemma isHomog_mul {σ : Type*} {P Q : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (hP : IsHomog P d₁) (hQ : IsHomog Q d₂) : IsHomog (P * Q) (d₁ + d₂) := by
  classical
  intro f hf
  obtain ⟨f₁, hf₁, f₂, hf₂, hf_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hf)
  rw [← hf_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact congrArg₂ (· + ·) (hP f₁ hf₁) (hQ f₂ hf₂)

private lemma isHomog_pow {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : IsHomog P d) : ∀ l : ℕ, IsHomog (P ^ l) (d * l)
  | 0 => by simpa [Nat.mul_zero] using isHomog_C (1 : ℝ)
  | l + 1 => by
      rw [pow_succ, Nat.mul_succ]
      exact isHomog_mul (isHomog_pow hP l) hP

private lemma isHomog_finsetSum {σ ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    {d : ℕ} (hf : ∀ i ∈ s, IsHomog (f i) d) : IsHomog (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomog_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isHomog_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma isHomog_gram_entry {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (r₁ r₂ : Fin m) :
    IsHomog (OMA.S_mo_404550.gram m a r₁ r₂) 2 := by
  simp only [OMA.S_mo_404550.gram, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, OMA.S_mo_404550.polynomialSample]
  refine isHomog_finsetSum fun k _ => ?_
  refine isHomog_mul ?_ (isHomog_X (r₂, k))
  refine isHomog_finsetSum fun j _ => ?_
  by_cases hkj : j = k
  · subst hkj
    simp only [↓reduceIte]
    simpa [Nat.add_zero] using isHomog_mul (isHomog_X (r₁, j)) (isHomog_C (a j))
  · simp [hkj, isHomog_zero]

private lemma isHomog_det_of_deg2 {σ : Type*} {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ))
    (hM : ∀ i j, IsHomog (M i j) 2) :
    IsHomog M.det (2 * m) := by
  rw [Matrix.det_apply]
  refine isHomog_finsetSum fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ),
    ← Nat.zero_add (2 * m)]
  refine isHomog_mul (isHomog_C _) ?_
  have hprod : ∀ (s : Finset (Fin m)),
      IsHomog (∏ i ∈ s, M (τ i) i) (2 * s.card) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isHomog_C (1 : ℝ)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
      exact isHomog_mul (hM (τ i) i) ih
  simpa using hprod Finset.univ

private lemma isHomog_gram_det {n : ℕ} (m : ℕ) (a : Fin n → ℝ) :
    IsHomog (OMA.S_mo_404550.gram m a).det (2 * m) :=
  isHomog_det_of_deg2 _ (isHomog_gram_entry m a)

private lemma isHomog_gram_adjugate_entry {n : ℕ} (m : ℕ) (_hm : 0 < m) (a : Fin n → ℝ)
    (r₁ r₂ : Fin m) :
    IsHomog ((OMA.S_mo_404550.gram m a).adjugate r₁ r₂) (2 * (m - 1)) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine isHomog_finsetSum fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : ℝ →+* Poly m n),
    ← Nat.zero_add (2 * (m - 1))]
  refine isHomog_mul (isHomog_C _) ?_
  by_cases hτ : τ r₁ = r₂
  · have hprod : ∀ (s : Finset (Fin m)), r₁ ∉ s →
        IsHomog (∏ i ∈ s, (Matrix.updateRow (OMA.S_mo_404550.gram m a) r₂ (Pi.single r₁ 1))
          (τ i) i) (2 * s.card) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isHomog_C (1 : ℝ)
      | @insert i s hi ih =>
        have hir1 : i ≠ r₁ := fun h => hs (h ▸ Finset.mem_insert_self i s)
        have hr1s : r₁ ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
        have hτne : τ i ≠ r₂ := fun h => hir1 (τ.injective (h.trans hτ.symm))
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
        refine isHomog_mul ?_ (ih hr1s)
        rw [Matrix.updateRow_ne hτne]
        exact isHomog_gram_entry m a (τ i) i
    have huniv : (Finset.univ : Finset (Fin m)) = insert r₁ (Finset.univ.erase r₁) :=
      (Finset.insert_erase (Finset.mem_univ r₁)).symm
    rw [huniv, Finset.prod_insert (Finset.notMem_erase r₁ _)]
    have hrow : (Matrix.updateRow (OMA.S_mo_404550.gram m a) r₂ (Pi.single r₁ 1)) (τ r₁) r₁ = 1 := by
      rw [hτ]
      simp [Matrix.updateRow_self]
    rw [hrow, one_mul]
    have hcard : (Finset.univ.erase r₁ : Finset (Fin m)).card = m - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ r₁)]
    rw [← hcard]
    exact hprod _ (Finset.notMem_erase r₁ _)
  · have hzero : (∏ i : Fin m,
        (Matrix.updateRow (OMA.S_mo_404550.gram m a) r₂ (Pi.single r₁ 1)) (τ i) i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm r₂)) ?_
      simp only [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : τ.symm r₂ ≠ r₁ := fun h => hτ (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    rw [hzero]
    exact isHomog_zero _

private lemma isHomog_cofactorEntry {n : ℕ} (m : ℕ) (hm : 0 < m) (a : Fin n → ℝ) (i : Fin n) :
    IsHomog (OMA.S_mo_404550.cofactorEntry m a i) (2 * m) := by
  simp only [OMA.S_mo_404550.cofactorEntry, Matrix.mul_apply, Matrix.transpose_apply,
    OMA.S_mo_404550.polynomialSample]
  refine isHomog_finsetSum fun r₂ _ => ?_
  have hdeg : 2 * (m - 1) + 1 + 1 = 2 * m := by omega
  rw [← hdeg]
  refine isHomog_mul ?_ (isHomog_X (r₂, i))
  refine isHomog_finsetSum fun r₁ _ => ?_
  rw [add_comm (2 * (m - 1)) 1]
  exact isHomog_mul (isHomog_X (r₁, i)) (isHomog_gram_adjugate_entry m hm a r₁ r₂)

private lemma eval_gram {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) :
    (OMA.S_mo_404550.gram m a).map (MvPolynomial.eval (Function.uncurry X)) =
      Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ := by
  ext r₁ r₂
  simp [OMA.S_mo_404550.gram, OMA.S_mo_404550.polynomialSample, Matrix.mul_apply,
    Matrix.diagonal_apply]

private lemma eval_gram_det {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) :
    MvPolynomial.eval (Function.uncurry X) (OMA.S_mo_404550.gram m a).det =
      (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det := by
  rw [← eval_gram a X]
  exact (MvPolynomial.eval (Function.uncurry X)).map_det (OMA.S_mo_404550.gram m a)

private lemma eval_cofactorEntry {m n : ℕ} (a : Fin n → ℝ) (i : Fin n) (X : Sample m n) :
    MvPolynomial.eval (Function.uncurry X) (OMA.S_mo_404550.cofactorEntry m a i) =
      ((Matrix.of X)ᵀ * (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).adjugate *
        Matrix.of X) i i := by
  have hadj :
      (OMA.S_mo_404550.gram m a).adjugate.map (MvPolynomial.eval (Function.uncurry X)) =
        (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).adjugate := by
    rw [← eval_gram a X]
    exact (MvPolynomial.eval (Function.uncurry X)).map_adjugate (OMA.S_mo_404550.gram m a)
  simp only [OMA.S_mo_404550.cofactorEntry, map_sum, map_mul, MvPolynomial.eval_X,
    Matrix.mul_apply, Matrix.transpose_apply, OMA.S_mo_404550.polynomialSample, Function.uncurry]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  congr 1
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M r₁ r₂) hadj
  simpa using h

private lemma gram_eq_mul_transpose {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (X : Sample m n) :
    Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ =
      (Matrix.of fun r j => X r j * Real.sqrt (a j)) *
        (Matrix.of fun r j => X r j * Real.sqrt (a j))ᵀ := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    calc (X r₁ k * a k) * X r₂ k
        = X r₁ k * X r₂ k * (Real.sqrt (a k) * Real.sqrt (a k)) := by
          rw [Real.mul_self_sqrt (ha k).le]; ring
      _ = (X r₁ k * Real.sqrt (a k)) * (X r₂ k * Real.sqrt (a k)) := by ring
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma posSemidef_mul_transpose_self {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    (Y * Yᵀ).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  · simp only [star_trivial]
    have hx1 : ∀ r₁ : Fin m, (x.sum fun r₂ x₂ => x r₁ * (Y * Yᵀ) r₁ r₂ * x₂) =
        ∑ r₂ : Fin m, x r₁ * (Y * Yᵀ) r₁ r₂ * x r₂ :=
      fun r₁ => Finsupp.sum_fintype _ _ (fun _ => by simp)
    have hquad : (x.sum fun r₁ x₁ => x.sum fun r₂ x₂ => x₁ * (Y * Yᵀ) r₁ r₂ * x₂) =
        ∑ k : Fin n, (∑ r : Fin m, x r * Y r k) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp_rw [hx1, Matrix.mul_apply, Matrix.transpose_apply]
      calc (∑ r₁ : Fin m, ∑ r₂ : Fin m, x r₁ * (∑ k : Fin n, Y r₁ k * Y r₂ k) * x r₂)
          = ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ k : Fin n, (x r₁ * Y r₁ k) * (x r₂ * Y r₂ k) := by
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin n, ∑ r₁ : Fin m, ∑ r₂ : Fin m, (x r₁ * Y r₁ k) * (x r₂ * Y r₂ k) := by
            trans ∑ r₁ : Fin m, ∑ k : Fin n, ∑ r₂ : Fin m, (x r₁ * Y r₁ k) * (x r₂ * Y r₂ k)
            · exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ k : Fin n, (∑ r : Fin m, x r * Y r k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _

private lemma gram_det_nonneg {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (X : Sample m n) :
    0 ≤ (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det := by
  let Y : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r j => X r j * Real.sqrt (a j)
  rw [gram_eq_mul_transpose a ha X]
  exact (posSemidef_mul_transpose_self Y).det_nonneg

private lemma estimate_diag_bounds {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (X : Sample m n) (hdet : (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det ≠ 0)
    (i : Fin n) :
    0 ≤ OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i ∧
      OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i ≤ (a i)⁻¹ := by
  let Y : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r j => X r j * Real.sqrt (a j)
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ
  have hG : G = Y * Yᵀ := gram_eq_mul_transpose a ha X
  have hG_symm : Gᵀ = G := by
    rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_inv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm]
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  let M : Matrix (Fin n) (Fin n) ℝ := Yᵀ * G⁻¹ * Y
  have hM_symm : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hG_inv_symm, Matrix.mul_assoc]
  have hM_idem : M * M = M := by
    calc M * M = Yᵀ * G⁻¹ * (Y * Yᵀ) * G⁻¹ * Y := by simp only [M, Matrix.mul_assoc]
      _ = Yᵀ * (G⁻¹ * G) * G⁻¹ * Y := by rw [← hG]; simp only [Matrix.mul_assoc]
      _ = Yᵀ * G⁻¹ * Y := by rw [Matrix.nonsing_inv_mul G hG_unit, Matrix.mul_one]
  have hM_sq_eq : M i i = ∑ k : Fin n, (M k i) ^ 2 := by
    calc M i i = (Mᵀ * M) i i := by rw [hM_symm, hM_idem]
      _ = ∑ k : Fin n, M k i * M k i := by simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ k : Fin n, (M k i) ^ 2 := by simp_rw [sq]
  have hM_sq_le : (M i i) ^ 2 ≤ M i i := by
    calc (M i i) ^ 2 ≤ ∑ k : Fin n, (M k i) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (M k i)) (Finset.mem_univ i)
      _ = M i i := hM_sq_eq.symm
  have hM_bounds : 0 ≤ M i i ∧ M i i ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hD_rel : Matrix.of X = Y * Matrix.diagonal (fun j => (Real.sqrt (a j))⁻¹) := by
    ext r j
    simp only [Y, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hsq : Real.sqrt (a j) ≠ 0 := (Real.sqrt_pos.mpr (ha j)).ne'
      field_simp [hsq]
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hest_eq : OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i =
      (a i)⁻¹ * M i i := by
    simp only [OMA.S_mo_404550.estimate]
    change ((Matrix.of X)ᵀ * G⁻¹ * Matrix.of X) i i = (a i)⁻¹ * M i i
    rw [hD_rel, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hmat :
        (Matrix.diagonal (fun j => (Real.sqrt (a j))⁻¹) * Yᵀ * G⁻¹ *
          (Y * Matrix.diagonal (fun j => (Real.sqrt (a j))⁻¹))) =
        Matrix.diagonal (fun j => (Real.sqrt (a j))⁻¹) * M *
          Matrix.diagonal (fun j => (Real.sqrt (a j))⁻¹) := by
      simp only [M, Matrix.mul_assoc]
    rw [hmat]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i := Real.mul_self_sqrt (ha i).le
        calc (Real.sqrt (a i))⁻¹ * M i i * (Real.sqrt (a i))⁻¹
            = (Real.sqrt (a i) * Real.sqrt (a i))⁻¹ * M i i := by
                rw [mul_inv]; ring
          _ = (a i)⁻¹ * M i i := by rw [hsq]
      · intro k _ hki
        simp [hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hest_eq]
  have hai_nn : 0 ≤ (a i)⁻¹ := (inv_pos.mpr (ha i)).le
  exact ⟨mul_nonneg hai_nn hM_bounds.1, by nlinarith⟩

private lemma gram_det_le_tilted_bound {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin n → ℝ) (θ b : ℝ) (hθ : 0 < θ) (ha : ∀ i, 0 < a i ∧ a i ≤ b) (X : Sample m n) :
    (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det ≤
      (b / θ) ^ m * Real.exp (θ * ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2) := by
  let G := Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ
  let Y : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r j => X r j * Real.sqrt (a j)
  have hG : G = Y * Yᵀ := gram_eq_mul_transpose a (fun i => (ha i).1) X
  have hG_psd : G.PosSemidef := hG ▸ posSemidef_mul_transpose_self Y
  let ev := hG_psd.isHermitian.eigenvalues
  have hev_nn : ∀ r : Fin m, 0 ≤ ev r := hG_psd.eigenvalues_nonneg
  have hdet_eq : G.det = ∏ r : Fin m, ev r := hG_psd.isHermitian.det_eq_prod_eigenvalues
  have htr_eq : G.trace = ∑ r : Fin m, ev r := hG_psd.isHermitian.trace_eq_sum_eigenvalues
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hamgm : G.det ≤ (G.trace / (m : ℝ)) ^ m := by
    have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (m : ℝ)⁻¹ := fun _ _ => by positivity
    have hw_sum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hm_ne]
    have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹) ev
      hw_nn hw_sum (fun r _ => hev_nn r)
    have hprod_nn : 0 ≤ ∏ r : Fin m, ev r ^ (m : ℝ)⁻¹ :=
      Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hev_nn r) _
    have hpow := pow_le_pow_left₀ hprod_nn hmean m
    have hlhs : (∏ r : Fin m, ev r ^ (m : ℝ)⁻¹) ^ m = G.det := by
      rw [← Finset.prod_pow, hdet_eq]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Real.rpow_natCast (ev r ^ (m : ℝ)⁻¹) m, ← Real.rpow_mul (hev_nn r),
        inv_mul_cancel₀ hm_ne, Real.rpow_one]
    have hrhs : (∑ r : Fin m, (m : ℝ)⁻¹ * ev r) ^ m = (G.trace / (m : ℝ)) ^ m := by
      rw [← Finset.mul_sum, ← htr_eq, mul_comm, ← div_eq_mul_inv]
    linarith
  let S : ℝ := ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr_le : G.trace ≤ b * S := by
    simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply, S, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    calc ∑ k : Fin n, (∑ j : Fin n, X r j * if j = k then a j else 0) * X r k
        = ∑ k : Fin n, a k * (X r k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]; ring
          · intro j _ hjk; simp [hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
      _ ≤ ∑ k : Fin n, b * (X r k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (ha k).2 (sq_nonneg _)
  have htr_nn : 0 ≤ G.trace := by
    rw [htr_eq]
    exact Finset.sum_nonneg fun r _ => hev_nn r
  have hb_pos : 0 < b := lt_of_lt_of_le (ha ⟨0, lt_of_lt_of_le hm hmn⟩).1
    (ha ⟨0, lt_of_lt_of_le hm hmn⟩).2
  have hstep1 : (G.trace / (m : ℝ)) ^ m ≤ (b * S / (m : ℝ)) ^ m :=
    pow_le_pow_left₀ (div_nonneg htr_nn hm_pos.le) (div_le_div_of_nonneg_right htr_le hm_pos.le) m
  have hstep2 : (b * S / (m : ℝ)) ^ m = (b / θ) ^ m * (θ * S / (m : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    field_simp [hθ.ne', hm_ne]
  have hexp1 : θ * S / (m : ℝ) ≤ Real.exp (θ * S / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (θ * S / (m : ℝ))]
  have hexpm : (θ * S / (m : ℝ)) ^ m ≤ Real.exp (θ * S) := by
    calc (θ * S / (m : ℝ)) ^ m
        ≤ (Real.exp (θ * S / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg hθ.le hS_nn) hm_pos.le) hexp1 m
      _ = Real.exp ((m : ℝ) * (θ * S / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (θ * S) := by field_simp [hm_ne]
  calc G.det ≤ (G.trace / (m : ℝ)) ^ m := hamgm
    _ ≤ (b * S / (m : ℝ)) ^ m := hstep1
    _ = (b / θ) ^ m * (θ * S / (m : ℝ)) ^ m := hstep2
    _ ≤ (b / θ) ^ m * Real.exp (θ * S) :=
        mul_le_mul_of_nonneg_left hexpm (pow_nonneg (div_nonneg hb_pos.le hθ.le) m)

private lemma continuous_mvpoly_eval {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous fun x : σ → ℝ => MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private noncomputable def splitPoly (k : ℕ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial (MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : ℝ →+* MvPolynomial (Fin k) ℝ))
    (Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)))

private noncomputable def unsplitPoly (k : ℕ) :
    Polynomial (MvPolynomial (Fin k) ℝ) → MvPolynomial (Fin (k + 1)) ℝ :=
  fun q => Polynomial.eval₂
    ((MvPolynomial.rename Fin.succ :
      MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin (k + 1)) ℝ).toRingHom)
    (MvPolynomial.X 0) q

private lemma unsplitPoly_splitPoly (k : ℕ) (P : MvPolynomial (Fin (k + 1)) ℝ) :
    unsplitPoly k (splitPoly k P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [splitPoly, unsplitPoly]
  | add p q hp hq =>
    dsimp only [unsplitPoly] at hp hq ⊢
    simp only [map_add, Polynomial.eval₂_add, AlgHom.toRingHom_eq_coe] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    have hxi : splitPoly k (MvPolynomial.X i) =
        Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)) i := by
      simp [splitPoly]
    dsimp only [unsplitPoly] at hp ⊢
    simp only [map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    rw [hxi]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [MvPolynomial.rename_X]

private lemma eval_cons_eq_eval_splitPoly {k : ℕ} (t : ℝ) (y : Fin k → ℝ)
    (P : MvPolynomial (Fin (k + 1)) ℝ) :
    MvPolynomial.eval (Fin.cons t y) P =
      Polynomial.eval t ((splitPoly k P).map (MvPolynomial.eval y)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [splitPoly]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hxi : splitPoly k (MvPolynomial.X i) =
        Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)) i := by
      simp [splitPoly]
    rw [map_mul, MvPolynomial.eval_X, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, hxi]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma ae_eval_mvpoly_ne_zero_fin :
    ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℝ), P ≠ 0 →
      ∀ᵐ x : Fin N → ℝ ∂(Measure.pi fun _ => gaussianReal 0 1), MvPolynomial.eval x P ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro P hP
    have he_symm : ∀ r : ℝ, (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).symm r = MvPolynomial.C r := by
      intro r
      exact (AlgEquiv.symm_apply_eq _).mpr ((MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).commutes r).symm
    have hconst : P = MvPolynomial.C ((MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)) P) := by
      rw [← he_symm]
      exact ((MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).left_inv P).symm
    have hc : (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)) P ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hconst
      exact hP hconst
    filter_upwards with x
    rw [hconst, MvPolynomial.eval_C]
    exact hc
  | succ k ih =>
    intro P hP
    let Q := splitPoly k P
    have hQ : Q ≠ 0 := by
      intro h0
      have h1 := congrArg (unsplitPoly k) h0
      rw [unsplitPoly_splitPoly] at h1
      simp only [unsplitPoly, Polynomial.eval₂_zero] at h1
      exact hP h1
    have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hih := ih Q.leadingCoeff hlead
    let μ0 : Measure ℝ := gaussianReal 0 1
    let μk : Measure (Fin k → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let μ : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    have hcont_P : Continuous fun x : Fin (k + 1) → ℝ => MvPolynomial.eval x P :=
      continuous_mvpoly_eval P
    have hmeas_zero : MeasurableSet {x : Fin (k + 1) → ℝ | MvPolynomial.eval x P = 0} :=
      isClosed_eq hcont_P continuous_const |>.measurableSet
    rw [ae_iff]
    simp_rw [not_not]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmap : Measure.map e μ = μ0.prod μk := hmp.map_eq
    have hmeas_p : MeasurableSet {p : ℝ × (Fin k → ℝ) | MvPolynomial.eval (e.symm p) P = 0} :=
      e.symm.measurable hmeas_zero
    have heq_set : {x : Fin (k + 1) → ℝ | MvPolynomial.eval x P = 0} =
        e ⁻¹' {p : ℝ × (Fin k → ℝ) | MvPolynomial.eval (e.symm p) P = 0} := by
      ext x
      simp
    rw [heq_set, ← Measure.map_apply e.measurable hmeas_p, hmap]
    have hswap : μ0.prod μk = (μk.prod μ0).map Prod.swap :=
      (Measure.prod_swap (μ := μk) (ν := μ0)).symm
    rw [hswap, Measure.map_apply measurable_swap hmeas_p,
      Measure.prod_apply (measurable_swap hmeas_p)]
    refine (lintegral_congr_ae (f := _) (g := fun _ => 0) ?_).trans
      (by simp only [lintegral_const, zero_mul])
    filter_upwards [hih] with y hy
    let q : Polynomial ℝ := Q.map (MvPolynomial.eval y : MvPolynomial (Fin k) ℝ →+* ℝ)
    have hq_ne : q ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.leadingCoeff h0
      rw [Polynomial.leadingCoeff_zero] at hdeg
      have hlc : q.leadingCoeff = MvPolynomial.eval y Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
        exact hy
      rw [hlc] at hdeg
      exact hy hdeg
    have hslice : {t : ℝ | (y, t) ∈ Prod.swap ⁻¹'
        {p : ℝ × (Fin k → ℝ) | MvPolynomial.eval (e.symm p) P = 0}} =
        {t : ℝ | q.eval t = 0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.swap_prod_mk]
      have heval : MvPolynomial.eval (e.symm (t, y)) P = q.eval t := by
        have hcons : e.symm (t, y) = Fin.cons t y := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [e]
        rw [hcons]
        exact eval_cons_eq_eval_splitPoly t y P
      rw [heval]
    have hfin : {t : ℝ | q.eval t = 0}.Finite := (q.roots.toFinset.finite_toSet).subset
      fun t ht => Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ht))
    have hnull_pt : ∀ t : ℝ, μ0 {t} = 0 := by
      intro t
      dsimp only [μ0]
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (MeasurableSet.singleton t)]
      simp [Measure.restrict_singleton]
    have hfin_zero : ∀ s : Finset ℝ, μ0 (s : Set ℝ) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert t s _ ih =>
        rw [Finset.coe_insert, Set.insert_eq]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull_pt t, ih, add_zero])) zero_le
    have hnull : μ0 {t : ℝ | q.eval t = 0} = 0 := by
      rw [← hfin.coe_toFinset]
      exact hfin_zero hfin.toFinset
    change μ0 {t : ℝ | (y, t) ∈ Prod.swap ⁻¹'
        {p : ℝ × (Fin k → ℝ) | MvPolynomial.eval (e.symm p) P = 0}} = 0
    rw [hslice]
    exact hnull

private lemma measurable_mvpoly_eval {m n : ℕ} (P : Poly m n) :
    Measurable fun X : Sample m n => MvPolynomial.eval (Function.uncurry X) P := by
  have hcont_unc : Continuous (Function.uncurry : Sample m n → Fin m × Fin n → ℝ) :=
    continuous_pi fun idx => (continuous_apply idx.2).comp (continuous_apply idx.1)
  exact ((continuous_mvpoly_eval P).comp hcont_unc).measurable

private lemma measurable_estimate_entry {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    Measurable fun X : Sample m n =>
      OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i j := by
  let Pdet : Poly m n := (OMA.S_mo_404550.gram m a).det
  let Pnum : Poly m n :=
    ((OMA.S_mo_404550.polynomialSample m n)ᵀ * (OMA.S_mo_404550.gram m a).adjugate *
      OMA.S_mo_404550.polynomialSample m n) i j
  have heq : ∀ X : Sample m n,
      OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i j =
        (MvPolynomial.eval (Function.uncurry X) Pdet)⁻¹ *
          MvPolynomial.eval (Function.uncurry X) Pnum := by
    intro X
    let G := Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ
    have hinv : G⁻¹ = (G.det)⁻¹ • G.adjugate := by simp [Matrix.inv_def]
    have hPnum : MvPolynomial.eval (Function.uncurry X) Pnum =
        ((Matrix.of X)ᵀ * G.adjugate * Matrix.of X) i j := by
      have hadj :
          (OMA.S_mo_404550.gram m a).adjugate.map (MvPolynomial.eval (Function.uncurry X)) =
            G.adjugate := by
        dsimp only [G]
        rw [← eval_gram a X]
        exact (MvPolynomial.eval (Function.uncurry X)).map_adjugate (OMA.S_mo_404550.gram m a)
      simp only [Pnum, map_sum, map_mul, MvPolynomial.eval_X, Matrix.mul_apply,
        Matrix.transpose_apply, OMA.S_mo_404550.polynomialSample, Function.uncurry]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      congr 1
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M r₁ r₂) hadj
      simpa using h
    simp only [OMA.S_mo_404550.estimate, show Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ = G from rfl]
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      eval_gram_det a X, hPnum]
  simp_rw [heq]
  exact (measurable_mvpoly_eval Pdet).inv.mul (measurable_mvpoly_eval Pnum)

private def sampleEquiv (m n : ℕ) : Sample m n ≃ᵐ (Fin (m * n) → ℝ) where
  toFun X k := Function.uncurry X (finProdFinEquiv.symm k)
  invFun y r j := y (finProdFinEquiv (r, j))
  left_inv X := by ext r j; simp
  right_inv y := by ext k; dsimp; exact congrArg y (finProdFinEquiv.apply_symm_apply k)
  measurable_toFun := measurable_pi_lambda _ fun k =>
    (measurable_pi_apply (finProdFinEquiv.symm k).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm k).1)
  measurable_invFun := measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun j =>
    measurable_pi_apply (finProdFinEquiv (r, j))

private lemma measurePreserving_sampleEquiv (m n : ℕ) :
    MeasurePreserving (sampleEquiv m n) (OMA.S_mo_404550.matrixGaussian m n)
      (Measure.pi fun _ : Fin (m * n) => gaussianReal 0 1) := by
  refine ⟨(sampleEquiv m n).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sampleEquiv m n).measurable (MeasurableSet.univ_pi hs)]
  have hpre : sampleEquiv m n ⁻¹' Set.univ.pi s =
      Set.univ.pi fun r : Fin m => Set.univ.pi fun j : Fin n => s (finProdFinEquiv (r, j)) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi, sampleEquiv, Equiv.coe_fn_mk,
      MeasurableEquiv.coe_mk, Function.uncurry]
    constructor
    · intro h r j
      simpa using h (finProdFinEquiv (r, j))
    · intro h k
      have hk := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      convert hk using 2
      exact (finProdFinEquiv.apply_symm_apply k).symm
  rw [hpre]
  simp only [OMA.S_mo_404550.matrixGaussian]
  rw [Measure.pi_pi]
  have hrow : ∀ r : Fin m,
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (Set.univ.pi fun j : Fin n => s (finProdFinEquiv (r, j))) =
      ∏ j : Fin n, gaussianReal 0 1 (s (finProdFinEquiv (r, j))) := fun r =>
    Measure.pi_pi _ _
  simp_rw [hrow]
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp finProdFinEquiv (fun k => gaussianReal 0 1 (s k))

private lemma ae_gram_det_pos {m n : ℕ} (_hm : 0 < m) (hmn : m ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) :
    ∀ᵐ X : Sample m n ∂OMA.S_mo_404550.matrixGaussian m n,
      0 < (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det := by
  let P : Poly m n := (OMA.S_mo_404550.gram m a).det
  let X₀ : Sample m n := fun r j => if (r : ℕ) = (j : ℕ) then 1 else 0
  have hG₀ : Matrix.of X₀ * Matrix.diagonal a * (Matrix.of X₀)ᵀ =
      Matrix.diagonal (fun r : Fin m => a ⟨r.val, lt_of_lt_of_le r.isLt hmn⟩) := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, X₀]
    rw [Finset.sum_eq_single ⟨r₂.val, lt_of_lt_of_le r₂.isLt hmn⟩]
    · by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ⟨r₁.val, lt_of_lt_of_le r₁.isLt hmn⟩]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h => hr (Fin.ext h)
        simp [hr, hne]
    · intro k _ hk
      have hne : (r₂ : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Function.uncurry X₀)) h0
    rw [map_zero, eval_gram_det a X₀, hG₀, Matrix.det_diagonal] at hev
    have hprod_pos : 0 < ∏ r : Fin m, a ⟨r.val, lt_of_lt_of_le r.isLt hmn⟩ :=
      Finset.prod_pos fun r _ => ha _
    linarith
  let P' : MvPolynomial (Fin (m * n)) ℝ := MvPolynomial.rename finProdFinEquiv P
  have hP'_ne : P' ≠ 0 :=
    (MvPolynomial.rename_injective finProdFinEquiv finProdFinEquiv.injective).ne hP_ne
  have hae' := ae_eval_mvpoly_ne_zero_fin (m * n) P' hP'_ne
  have hmp := measurePreserving_sampleEquiv m n
  have hae : ∀ᵐ X : Sample m n ∂OMA.S_mo_404550.matrixGaussian m n,
      (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det ≠ 0 := by
    have hae_eval := hmp.quasiMeasurePreserving.ae hae'
    filter_upwards [hae_eval] with X hX
    have heq : MvPolynomial.eval (sampleEquiv m n X) P' =
        (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det := by
      rw [← eval_gram_det a X, MvPolynomial.eval_rename]
      refine congrArg (fun f => MvPolynomial.eval f P) ?_
      ext ⟨r, j⟩
      dsimp [sampleEquiv]
      rw [Equiv.symm_apply_apply]
      rfl
    rwa [← heq]
  filter_upwards [hae] with X hX
  exact lt_of_le_of_ne (gram_det_nonneg a (fun i => ha i) X) hX.symm

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) volume := by
  let N : ℕ := k + 2
  let M : ℝ := max 2 (2 * ((N.factorial : ℝ) / c ^ N))
  have hM_nn : 0 ≤ M := by positivity
  have hbound : ∀ x : ℝ, ‖x ^ k * Real.exp (-c * x ^ 2)‖ ≤ M * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hden_pos]
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
      have h2 : 1 + x ^ 2 ≤ 2 := by
        have hx2 : x ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) hx
        linarith
      have h3 : Real.exp (-c * x ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)
      calc |x| ^ k * Real.exp (-c * x ^ 2) * (1 + x ^ 2)
          ≤ 1 * 1 * 2 := by gcongr
        _ = 2 := by norm_num
        _ ≤ M := le_max_left _ _
    · have hx1 : 1 ≤ |x| := (lt_of_not_ge hx).le
      have h12 : 1 + x ^ 2 ≤ 2 * (x ^ 2) := by
        have : 1 ≤ x ^ 2 := by
          rw [← sq_abs]
          exact one_le_pow₀ hx1
        linarith
      have hxk : |x| ^ k ≤ (x ^ 2) ^ (k + 1) := by
        have hx2 : |x| ≤ x ^ 2 := by
          rw [← sq_abs]
          nlinarith [sq_nonneg |x|]
        calc |x| ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) hx2 k
          _ ≤ (x ^ 2) ^ (k + 1) := pow_le_pow_right₀ (by rw [← sq_abs]; exact one_le_pow₀ hx1)
              (Nat.le_succ k)
      have hexp : (c * x ^ 2) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * x ^ 2) :=
        Real.pow_div_factorial_le_exp (c * x ^ 2) (mul_nonneg hc.le (sq_nonneg _)) N
      have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
      have hmain : |x| ^ k * (1 + x ^ 2) ≤ (2 * ((N.factorial : ℝ) / c ^ N)) * Real.exp (c * x ^ 2) := by
        calc |x| ^ k * (1 + x ^ 2)
            ≤ (x ^ 2) ^ (k + 1) * (2 * x ^ 2) := mul_le_mul hxk h12 (by positivity) (by positivity)
          _ = 2 * (x ^ 2) ^ N := by simp only [N, pow_succ]; ring
          _ = (2 * ((N.factorial : ℝ) / c ^ N)) * ((c * x ^ 2) ^ N / (N.factorial : ℝ)) := by
              rw [mul_pow]
              field_simp [hc.ne', hfac_pos.ne']
          _ ≤ (2 * ((N.factorial : ℝ) / c ^ N)) * Real.exp (c * x ^ 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      calc |x| ^ k * Real.exp (-c * x ^ 2) * (1 + x ^ 2)
          = (|x| ^ k * (1 + x ^ 2)) * Real.exp (-c * x ^ 2) := by ring
        _ ≤ ((2 * ((N.factorial : ℝ) / c ^ N)) * Real.exp (c * x ^ 2)) * Real.exp (-c * x ^ 2) :=
            mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
        _ = 2 * ((N.factorial : ℝ) / c ^ N) := by
            rw [mul_assoc, ← Real.exp_add, show c * x ^ 2 + -c * x ^ 2 = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ M := le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) volume :=
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  exact (integrable_inv_one_add_sq.const_mul M).mono hmeas
    (Filter.Eventually.of_forall fun x => by
      have hinv : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
      calc ‖x ^ k * Real.exp (-c * x ^ 2)‖ ≤ M * (1 + x ^ 2)⁻¹ := hbound x
        _ = ‖M * (1 + x ^ 2)⁻¹‖ := by
            rw [Real.norm_of_nonneg (mul_nonneg hM_nn hinv)])

private lemma meanEntry_off_diag {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    OMA.S_mo_404550.meanEntry m a i j = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k => if k = i then -1 else 1
  let flipCol : Sample m n → Sample m n := fun X r k => if k = i then -X r k else X r k
  have hflip_meas : Measurable flipCol := by
    refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · have heq : (fun X : Sample m n => flipCol X r k) = fun X => -X r i := by
        ext X; simp [flipCol, hk]
      rw [heq]
      have hcont : Continuous fun X : Fin m → Fin n → ℝ => -X r i := by continuity
      exact hcont.measurable
    · have heq : (fun X : Sample m n => flipCol X r k) = fun X => X r k := by
        ext X; simp [flipCol, hk]
      rw [heq]
      have hcont : Continuous fun X : Fin m → Fin n → ℝ => X r k := by continuity
      exact hcont.measurable
  have hflip_mp : MeasurePreserving flipCol (OMA.S_mo_404550.matrixGaussian m n)
      (OMA.S_mo_404550.matrixGaussian m n) := by
    refine ⟨hflip_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hflip_meas (MeasurableSet.univ_pi hs)]
    have hpre : flipCol ⁻¹' Set.univ.pi s =
        Set.univ.pi fun r : Fin m =>
          (fun x : Fin n → ℝ => fun k => if k = i then -x k else x k) ⁻¹' s r := by
      ext X
      simp [flipCol]
    rw [hpre, OMA.S_mo_404550.matrixGaussian, Measure.pi_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    let rowMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x k => if k = i then -x k else x k
    have hrow_meas : Measurable rowMap := by
      refine measurable_pi_lambda _ fun k => ?_
      by_cases hk : k = i
      · have heq : (fun x : Fin n → ℝ => rowMap x k) = fun x => -x i := by
          ext x; simp [rowMap, hk]
        rw [heq]
        exact (continuous_apply i).neg.measurable
      · have heq : (fun x : Fin n → ℝ => rowMap x k) = fun x => x k := by
          ext x; simp [rowMap, hk]
        rw [heq]
        exact (continuous_apply k).measurable
    rw [← Measure.map_apply hrow_meas (hs r)]
    congr 1
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hrow_meas (MeasurableSet.univ_pi ht)]
    have hpre_row : rowMap ⁻¹' Set.univ.pi t =
        Set.univ.pi fun k : Fin n => if k = i then (-·) ⁻¹' t k else t k := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, rowMap]
      constructor <;> intro h k <;> split_ifs with hk <;> simpa [hk] using h k
    rw [hpre_row, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        intro x
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        congr 2
        ring
      have hgauss_neg_set : ∀ (u : Set ℝ), MeasurableSet u →
          gaussianReal 0 1 ((-·) ⁻¹' u) = gaussianReal 0 1 u := by
        intro u hu
        have hu_neg : MeasurableSet ((-·) ⁻¹' u) := measurable_neg hu
        have hpdf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x) volume := by
          have hc : (0 : ℝ) < 1 / 2 := by norm_num
          have h := (integrable_pow_mul_exp_neg_sq 0 hc).const_mul (Real.sqrt (2 * Real.pi))⁻¹
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hpdf_eq]
          simp
        have hf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (u.indicator (1 : ℝ → ℝ) x)) volume := by
          refine hpdf_int.mono ?_ ?_
          · exact hpdf_int.aestronglyMeasurable.mul
              ((measurable_const.indicator hu).aestronglyMeasurable)
          · filter_upwards with x
            rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ x)]
            by_cases hx : x ∈ u
            · simp [hx]
            · simp [hx, gaussianPDFReal_nonneg _ _ x]
        have hf_real : (gaussianReal 0 1 ((-·) ⁻¹' u)).toReal = (gaussianReal 0 1 u).toReal := by
          have h1 : (gaussianReal 0 1 u).toReal =
              ∫ x, u.indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1 := by
            rw [integral_indicator_one hu]
            rfl
          have h2 : (gaussianReal 0 1 ((-·) ⁻¹' u)).toReal =
              ∫ x, ((-·) ⁻¹' u).indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1 := by
            rw [integral_indicator_one hu_neg]
            rfl
          rw [h1, h2, integral_gaussianReal_eq_integral_smul one_ne_zero,
            integral_gaussianReal_eq_integral_smul one_ne_zero]
          simp only [smul_eq_mul]
          let f : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * u.indicator (1 : ℝ → ℝ) x
          have hf_neg_int : Integrable (fun x : ℝ => f ((-1 : ℝ) * x)) volume :=
            hf_int.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
          have hfn_eq : (fun x : ℝ => gaussianPDFReal 0 1 x *
              ((-·) ⁻¹' u).indicator (1 : ℝ → ℝ) x) = fun x => f ((-1 : ℝ) * x) := by
            ext x
            have hpdf_neg : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
              simp [hpdf_eq]
            rw [show (-1 : ℝ) * x = -x by ring]
            dsimp only [f]
            rw [hpdf_neg]
            by_cases hx : -x ∈ u <;> simp [hx]
          rw [hfn_eq]
          have hiv : ∀ R : ℝ, (∫ x in -R..R, f ((-1 : ℝ) * x)) = ∫ x in -R..R, f x := by
            intro R
            calc (∫ x in -R..R, f ((-1 : ℝ) * x))
                = (-1 : ℝ)⁻¹ * ∫ u in ((-1 : ℝ) * -R)..((-1 : ℝ) * R), f u := by
                    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
                      f (by norm_num : (-1 : ℝ) ≠ 0) (a := -R) (b := R)
              _ = -(∫ u in R..(-R), f u) := by norm_num
              _ = ∫ u in -R..R, f u := by rw [intervalIntegral.integral_symm, neg_neg]
          have ht1 := (intervalIntegral_tendsto_integral hf_neg_int tendsto_neg_atTop_atBot tendsto_id).congr hiv
          have ht2 := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
          exact tendsto_nhds_unique ht1 ht2
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hf_real
      exact hgauss_neg_set (t k) (ht k)
    · rfl
  have hflip_mat : ∀ X : Sample m n, Matrix.of (flipCol X) = Matrix.of X * D := by
    intro X
    ext r k
    simp only [flipCol, D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      split_ifs <;> ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hflip_est : ∀ X : Sample m n,
      OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of (flipCol X)) i j =
        -OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i j := by
    intro X
    have hD2 : D * Matrix.diagonal a * Dᵀ = Matrix.diagonal a := by
      ext k₁ k₂
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single k₂]
      · by_cases h12 : k₁ = k₂
        · subst h12
          rw [Finset.sum_eq_single k₁]
          · simp only [↓reduceIte]
            split_ifs <;> ring
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k₁) h
        · rw [Finset.sum_eq_single k₂]
          · simp [h12]
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k₂) h
      · intro l _ hl; simp [hl.symm]
      · intro h; exact absurd (Finset.mem_univ k₂) h
    simp only [OMA.S_mo_404550.estimate]
    rw [hflip_mat X, Matrix.transpose_mul]
    have hmid : (Matrix.of X * D) * Matrix.diagonal a * (Dᵀ * (Matrix.of X)ᵀ) =
        Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ := by
      calc (Matrix.of X * D) * Matrix.diagonal a * (Dᵀ * (Matrix.of X)ᵀ)
          = Matrix.of X * (D * Matrix.diagonal a * Dᵀ) * (Matrix.of X)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ := by rw [hD2]
    rw [hmid]
    have hmul : (Dᵀ * (Matrix.of X)ᵀ) * (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ)⁻¹ *
        (Matrix.of X * D) =
        Dᵀ * ((Matrix.of X)ᵀ * (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ)⁻¹ *
          Matrix.of X) * D := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [D, Matrix.diagonal_apply, ↓reduceIte, hij.symm, mul_one]
      conv_lhs => rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk
      simp only [D, Matrix.diagonal_apply, if_neg hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have heq_mean : OMA.S_mo_404550.meanEntry m a i j =
      -OMA.S_mo_404550.meanEntry m a i j := by
    calc OMA.S_mo_404550.meanEntry m a i j
        = ∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i j
            ∂(Measure.map flipCol (OMA.S_mo_404550.matrixGaussian m n)) := by
          rw [hflip_mp.map_eq]; rfl
      _ = ∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of (flipCol X)) i j
            ∂OMA.S_mo_404550.matrixGaussian m n := by
          refine integral_map hflip_meas.aemeasurable ?_
          rw [hflip_mp.map_eq]
          exact (measurable_estimate_entry a i j).aestronglyMeasurable
      _ = ∫ X, -OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i j
            ∂OMA.S_mo_404550.matrixGaussian m n := by
          simp_rw [hflip_est]
      _ = -OMA.S_mo_404550.meanEntry m a i j := by
          rw [integral_neg]; rfl
  linarith

private lemma integral_pow_gaussianReal_eq_normalPower :
    ∀ k : ℕ, (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) = OMA.S_mo_404550.normalPower k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hodd : Odd k
    · have hnp : OMA.S_mo_404550.normalPower k = 0 := by
        simp [OMA.S_mo_404550.normalPower, Nat.not_even_iff_odd.mpr hodd]
      rw [hnp]
      have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        intro x
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        congr 2
        ring
      have hint_vol : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) volume := by
        have hc : (0 : ℝ) < 1 / 2 := by norm_num
        have h := (integrable_pow_mul_exp_neg_sq k hc).const_mul (Real.sqrt (2 * Real.pi))⁻¹
        refine h.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hpdf_eq]
        ring
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp only [smul_eq_mul]
      have hint_sym : (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ k ∂volume) =
          -(∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ k ∂volume) := by
        have htend1 : Tendsto (fun R : ℝ => ∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ k)
            atTop (𝓝 (∫ x, gaussianPDFReal 0 1 x * x ^ k ∂volume)) :=
          intervalIntegral_tendsto_integral hint_vol tendsto_neg_atTop_atBot tendsto_id
        have hstep : ∀ R : ℝ, (∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ k) =
            -(∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ k) := by
          intro R
          have hneg : (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) =
              fun x => -(gaussianPDFReal 0 1 ((-1 : ℝ) * x) * ((-1 : ℝ) * x) ^ k) := by
            ext x
            have hpdf_neg : gaussianPDFReal 0 1 ((-1 : ℝ) * x) = gaussianPDFReal 0 1 x := by
              simp [hpdf_eq]
            rw [hpdf_neg, show (-1 : ℝ) * x = -x by ring, Odd.neg_pow hodd]
            ring
          calc (∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ k)
              = -(∫ x in -R..R, gaussianPDFReal 0 1 ((-1 : ℝ) * x) * ((-1 : ℝ) * x) ^ k) := by
                  conv_lhs => rw [hneg]
                  exact intervalIntegral.integral_neg
            _ = -((-1 : ℝ)⁻¹ * ∫ u in ((-1 : ℝ) * -R)..((-1 : ℝ) * R),
                  gaussianPDFReal 0 1 u * u ^ k) := by
                  congr 1
                  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
                    (fun u : ℝ => gaussianPDFReal 0 1 u * u ^ k) (by norm_num : (-1 : ℝ) ≠ 0)
                    (a := -R) (b := R)
            _ = ∫ u in R..(-R), gaussianPDFReal 0 1 u * u ^ k := by
                  norm_num
            _ = -(∫ u in -R..R, gaussianPDFReal 0 1 u * u ^ k) :=
                  intervalIntegral.integral_symm (-R) R
        have htend2 : Tendsto (fun R : ℝ => ∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ k)
            atTop (𝓝 (-(∫ x, gaussianPDFReal 0 1 x * x ^ k ∂volume))) := by
          have := htend1.neg
          refine this.congr fun R => (hstep R).symm
        exact tendsto_nhds_unique htend1 htend2
      linarith
    · have heven : Even k := Nat.not_odd_iff_even.mp hodd
      rcases k with _ | _ | k
      · simp [OMA.S_mo_404550.normalPower]
      · exact absurd (by simp : Odd 1) hodd
      · have heven_k : Even k := by
          rcases heven with ⟨m, hm⟩
          refine ⟨m - 1, ?_⟩
          omega
        have ihk := ih k (by omega)
        have hgauss_eq : ∀ g : ℝ → ℝ, Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume →
            (∫ x, g x ∂gaussianReal 0 1) = ∫ x, gaussianPDFReal 0 1 x * g x ∂volume := by
          intro g _
          rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
          rfl
        have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
          intro x
          simp [gaussianPDFReal_def]
        have hint1 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ (k + 2)) volume := by
          have hc : (0 : ℝ) < 1 / 2 := by norm_num
          have h := (integrable_pow_mul_exp_neg_sq (k + 2) hc).const_mul (Real.sqrt (2 * Real.pi))⁻¹
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hpdf_eq, show (-x ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * x ^ 2 by ring]
          ring
        have hint0 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) volume := by
          have hc : (0 : ℝ) < 1 / 2 := by norm_num
          have h := (integrable_pow_mul_exp_neg_sq k hc).const_mul (Real.sqrt (2 * Real.pi))⁻¹
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hpdf_eq, show (-x ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * x ^ 2 by ring]
          ring
        rw [hgauss_eq _ hint1]
        have ibp_eq : ∀ R : ℝ, 0 < R →
            (∫ x in -R..R, (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) -
              (∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ (k + 2)) =
              R ^ (k + 1) * gaussianPDFReal 0 1 R - (-R) ^ (k + 1) * gaussianPDFReal 0 1 (-R) := by
          intro R _
          let u : ℝ → ℝ := fun x => x ^ (k + 1)
          let u' : ℝ → ℝ := fun x => (k + 1 : ℝ) * x ^ k
          let v : ℝ → ℝ := fun x => -gaussianPDFReal 0 1 x
          let v' : ℝ → ℝ := fun x => x * gaussianPDFReal 0 1 x
          have hu : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt u (u' x) x := by
            intro x _
            simpa [u, u'] using hasDerivAt_pow (k + 1) x
          have hv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt v (v' x) x := by
            intro x _
            have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
              have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
                simpa using hasDerivAt_pow 2 x
              exact (hsq.neg.div_const (2 : ℝ)).congr_deriv (by ring)
            have h2 : HasDerivAt (fun t : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
                (-(Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-x))) x :=
              (h1.exp).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
            have heq_v : v = fun t : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
              ext t
              simp only [v, hpdf_eq]
              ring
            rw [heq_v]
            convert h2 using 1
            simp only [v', hpdf_eq]
            ring
          have hcont_u' : Continuous u' := by continuity
          have hcont_v' : Continuous v' := by
            have heq_v' : v' = fun t : ℝ => t * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) := by
              ext t; simp [v', hpdf_eq]
            rw [heq_v']
            continuity
          have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
            (hcont_u'.intervalIntegrable (-R) R) (hcont_v'.intervalIntegrable (-R) R)
          have hsum_eq : (∫ x in -R..R, u x * v' x) =
              ∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ (k + 2) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            simp only [u, v']
            ring
          have hsum_eq2 : (∫ x in -R..R, u' x * v x) =
              -(∫ x in -R..R, (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) := by
            have : (fun x : ℝ => u' x * v x) = fun x => -((k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) := by
              ext x; simp [u', v]
            rw [this, intervalIntegral.integral_neg]
          rw [hsum_eq, hsum_eq2] at hibp
          simp only [u, v] at hibp
          linarith
        have htend_lhs : Tendsto (fun R : ℝ =>
            (∫ x in -R..R, (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) -
              (∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ (k + 2)))
            atTop (𝓝 ((k + 1 : ℝ) * (∫ x, gaussianPDFReal 0 1 x * x ^ k ∂volume) -
              ∫ x, gaussianPDFReal 0 1 x * x ^ (k + 2) ∂volume)) := by
          have hint0' : Integrable (fun x : ℝ => (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) volume := by
            have heq : (fun x : ℝ => (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) =
                fun x => (k + 1 : ℝ) * (gaussianPDFReal 0 1 x * x ^ k) := by
              ext x; ring
            rw [heq]
            exact hint0.const_mul _
          have h1 := intervalIntegral_tendsto_integral hint0' tendsto_neg_atTop_atBot tendsto_id
          have h2 := intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
          have heq_int : (∫ x : ℝ, (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x ∂volume) =
              (k + 1 : ℝ) * ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ k ∂volume := by
            have heq : (fun x : ℝ => (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) =
                fun x => (k + 1 : ℝ) * (gaussianPDFReal 0 1 x * x ^ k) := by
              ext x; ring
            rw [heq, integral_const_mul]
          rw [heq_int] at h1
          exact h1.sub h2
        have htend_rhs : Tendsto (fun R : ℝ =>
            R ^ (k + 1) * gaussianPDFReal 0 1 R - (-R) ^ (k + 1) * gaussianPDFReal 0 1 (-R))
            atTop (𝓝 0) := by
          have hbd_ev : Tendsto (fun R : ℝ => R ^ (k + 1) * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
            have hbound_R : ∀ R : ℝ, 1 ≤ R →
                R ^ (k + 1) * Real.exp (-R ^ 2 / 2) ≤
                  ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ)) / R := by
              intro R hR
              have hexp := Real.pow_div_factorial_le_exp (R ^ 2 / 2) (by positivity) (k + 2)
              have hpow : R ^ (k + 1) ≤ (R ^ 2) ^ (k + 2) / R := by
                have hR_pos : 0 < R := by linarith
                rw [le_div_iff₀ hR_pos]
                calc R ^ (k + 1) * R = R ^ (k + 2) := by ring
                  _ ≤ (R ^ 2) ^ (k + 2) := by
                      have h1 : R ≤ R ^ 2 := by nlinarith
                      exact pow_le_pow_left₀ hR_pos.le h1 (k + 2)
              rw [show (-R ^ 2 / 2 : ℝ) = -(R ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
                div_le_iff₀ (Real.exp_pos _)]
              have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
              have hR_pos : 0 < R := by linarith
              calc R ^ (k + 1) ≤ (R ^ 2) ^ (k + 2) / R := hpow
                _ = ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) / R) *
                      ((R ^ 2 / 2) ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
                    rw [div_pow]
                    field_simp [hR_pos.ne', hfac_pos.ne']
                _ ≤ ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) / R) * Real.exp (R ^ 2 / 2) :=
                    mul_le_mul_of_nonneg_left hexp (by positivity)
            have hlim : Tendsto (fun R : ℝ =>
                ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ)) / R) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_id
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
            · filter_upwards [eventually_ge_atTop 1] with R hR
              exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
            · filter_upwards [eventually_ge_atTop 1] with R hR
              exact hbound_R R hR
          have hterm1 : Tendsto (fun R : ℝ => R ^ (k + 1) * gaussianPDFReal 0 1 R) atTop (𝓝 0) := by
            have heq : (fun R : ℝ => R ^ (k + 1) * gaussianPDFReal 0 1 R) =
                fun R => (Real.sqrt (2 * Real.pi))⁻¹ * (R ^ (k + 1) * Real.exp (-R ^ 2 / 2)) := by
              ext R; simp [hpdf_eq]; ring
            rw [heq]
            simpa using hbd_ev.const_mul _
          have hterm2 : Tendsto (fun R : ℝ => (-R) ^ (k + 1) * gaussianPDFReal 0 1 (-R))
              atTop (𝓝 0) := by
            have heq : (fun R : ℝ => (-R) ^ (k + 1) * gaussianPDFReal 0 1 (-R)) =
                fun R => ((-1 : ℝ) ^ (k + 1) * (Real.sqrt (2 * Real.pi))⁻¹) *
                  (R ^ (k + 1) * Real.exp (-R ^ 2 / 2)) := by
              ext R
              simp only [hpdf_eq, neg_sq]
              rw [show (-R) = (-1 : ℝ) * R by ring, mul_pow]
              ring
            rw [heq]
            simpa using hbd_ev.const_mul _
          simpa using hterm1.sub hterm2
        have hlim_eq : (k + 1 : ℝ) * (∫ x, gaussianPDFReal 0 1 x * x ^ k ∂volume) -
            (∫ x, gaussianPDFReal 0 1 x * x ^ (k + 2) ∂volume) = 0 := by
          have hev : ∀ᶠ R : ℝ in atTop,
              (∫ x in -R..R, (k + 1 : ℝ) * x ^ k * gaussianPDFReal 0 1 x) -
                (∫ x in -R..R, gaussianPDFReal 0 1 x * x ^ (k + 2)) =
              R ^ (k + 1) * gaussianPDFReal 0 1 R - (-R) ^ (k + 1) * gaussianPDFReal 0 1 (-R) := by
            filter_upwards [eventually_gt_atTop 0] with R hR
            exact ibp_eq R hR
          exact tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs
        have hrec : (∫ x, gaussianPDFReal 0 1 x * x ^ (k + 2) ∂volume) =
            (k + 1 : ℝ) * (∫ x, gaussianPDFReal 0 1 x * x ^ k ∂volume) := by linarith
        rw [hrec, ← hgauss_eq _ hint0, ihk]
        simp only [OMA.S_mo_404550.normalPower, heven, heven_k, ↓reduceIte]
        have hdf : ((k + 2 - 1).doubleFactorial : ℝ) =
            ((k + 1 : ℕ) : ℝ) * ((k - 1).doubleFactorial : ℝ) := by
          rcases k with _ | k
          · norm_num
          · simp only [Nat.add_sub_cancel]
            exact_mod_cast Nat.doubleFactorial_add_two k
        rw [hdf]
        push_cast
        ring

private lemma tilted_1d_moment (k L : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2) ∂gaussianReal 0 1) =
        (1 + 2 * (L : ℝ) * θ) ^ (-((1 + (k : ℝ)) / 2)) * OMA.S_mo_404550.normalPower k := by
  have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x
    simp [gaussianPDFReal_def]
  have hc_pos : 0 < 1 / 2 + θ * (L : ℝ) := by positivity
  have hint_vol : Integrable
      (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2))) volume := by
    have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2))) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
          (x ^ k * Real.exp (-(1 / 2 + θ * (L : ℝ)) * x ^ 2)) := by
      ext x
      rw [hpdf_eq]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (x ^ k * (Real.exp (-x ^ 2 / 2) * Real.exp (-θ * (L : ℝ) * x ^ 2))) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (x ^ k * Real.exp (-(1 / 2 + θ * (L : ℝ)) * x ^ 2)) := by
            rw [← Real.exp_add]
            congr 3
            ring
    rw [heq]
    exact (integrable_pow_mul_exp_neg_sq k hc_pos).const_mul _
  have hint_gauss :
      Integrable (fun x : ℝ => x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero)]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)]
    · refine hint_vol.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [toReal_gaussianPDF, mul_comm]
    · filter_upwards with x
      exact gaussianPDF_lt_top
  refine ⟨hint_gauss, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  let a1 : ℝ := 1 + 2 * (L : ℝ) * θ
  have ha1_pos : 0 < a1 := by positivity
  let s : ℝ := Real.sqrt a1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha1_pos
  have hs_sq : s ^ 2 = a1 := Real.sq_sqrt ha1_pos.le
  have heq_scale : ∀ x : ℝ,
      gaussianPDFReal 0 1 x * (x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2)) =
        (s⁻¹ ^ k) * (gaussianPDFReal 0 1 (s * x) * (s * x) ^ k) := by
    intro x
    rw [hpdf_eq x, hpdf_eq (s * x)]
    have hpi : (s * x) ^ 2 / 2 = x ^ 2 / 2 + θ * (L : ℝ) * x ^ 2 := by
      calc (s * x) ^ 2 / 2 = s ^ 2 * x ^ 2 / 2 := by ring
        _ = (1 + 2 * (L : ℝ) * θ) * x ^ 2 / 2 := by rw [hs_sq]
        _ = x ^ 2 / 2 + θ * (L : ℝ) * x ^ 2 := by ring
    have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-θ * (L : ℝ) * x ^ 2) =
        Real.exp (-(s * x) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    have hpow_id : s⁻¹ ^ k * (s * x) ^ k = x ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow, one_mul]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (x ^ k * Real.exp (-θ * (L : ℝ) * x ^ 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (-θ * (L : ℝ) * x ^ 2)) * x ^ k := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s * x) ^ 2 / 2) * (s⁻¹ ^ k * (s * x) ^ k) := by
          rw [hexp, hpow_id]
      _ = s⁻¹ ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s * x) ^ 2 / 2) * (s * x) ^ k) := by ring
  simp_rw [heq_scale, integral_const_mul]
  have hint_u : Integrable (fun u : ℝ => gaussianPDFReal 0 1 u * u ^ k) volume := by
    have hc : (0 : ℝ) < 1 / 2 := by norm_num
    have h := (integrable_pow_mul_exp_neg_sq k hc).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hpdf_eq, show (-u ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * u ^ 2 by ring]
    ring
  have hint_sx : Integrable (fun x : ℝ => gaussianPDFReal 0 1 (s * x) * (s * x) ^ k) volume :=
    hint_u.comp_mul_left' hs_pos.ne'
  have htend1 : Tendsto (fun R : ℝ => ∫ x in -R..R, gaussianPDFReal 0 1 (s * x) * (s * x) ^ k)
      atTop (𝓝 (∫ x, gaussianPDFReal 0 1 (s * x) * (s * x) ^ k ∂volume)) :=
    intervalIntegral_tendsto_integral hint_sx tendsto_neg_atTop_atBot tendsto_id
  have htend2 : Tendsto (fun R : ℝ => s⁻¹ * ∫ u in (s * -R)..(s * R), gaussianPDFReal 0 1 u * u ^ k)
      atTop (𝓝 (s⁻¹ * ∫ u, gaussianPDFReal 0 1 u * u ^ k ∂volume)) := by
    have h1 : Tendsto (fun R : ℝ => -(s * R)) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hs_pos)
    have h2 : Tendsto (fun R : ℝ => s * R) atTop atTop :=
      tendsto_id.const_mul_atTop hs_pos
    have ht := (intervalIntegral_tendsto_integral hint_u h1 h2).const_mul s⁻¹
    simpa only [mul_neg] using ht
  have heq_iv : ∀ R : ℝ, (∫ x in -R..R, gaussianPDFReal 0 1 (s * x) * (s * x) ^ k) =
      s⁻¹ * ∫ u in (s * -R)..(s * R), gaussianPDFReal 0 1 u * u ^ k := fun R => by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => gaussianPDFReal 0 1 u * u ^ k) hs_pos.ne' (a := -R) (b := R)
  simp_rw [heq_iv] at htend1
  have hscaled := tendsto_nhds_unique htend1 htend2
  rw [hscaled, show (∫ u : ℝ, gaussianPDFReal 0 1 u * u ^ k ∂volume) =
      ∫ u : ℝ, u ^ k ∂gaussianReal 0 1 from by rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl,
    integral_pow_gaussianReal_eq_normalPower k]
  have hrpow_eq : s⁻¹ ^ k * s⁻¹ = a1 ^ (-((1 + (k : ℝ)) / 2)) := by
    have hs_pow : s⁻¹ ^ k * s⁻¹ = s⁻¹ ^ (k + 1) := (pow_succ s⁻¹ k).symm
    rw [hs_pow, inv_pow, ← Real.rpow_natCast s (k + 1)]
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha1_pos.le, ← Real.rpow_neg ha1_pos.le]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hrpow_eq]

private lemma integrable_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  have hmf : AEStronglyMeasurable f (Measure.map Prod.fst (μ.prod ν)) := by
    simp [hf.aestronglyMeasurable]
  have hmg : AEStronglyMeasurable g (Measure.map Prod.snd (μ.prod ν)) := by
    simp [hg.aestronglyMeasurable]
  have hm : AEStronglyMeasurable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) :=
    (hmf.comp_measurable measurable_fst).mul (hmg.comp_measurable measurable_snd)
  refine (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall fun x => hg.const_mul (f x), ?_⟩
  have hnorm : (fun x => ∫ y, ‖f x * g y‖ ∂ν) = fun x => ‖f x‖ * ∫ y, ‖g y‖ ∂ν := by
    ext x
    simp_rw [norm_mul, integral_const_mul]
  rw [hnorm]
  exact hf.norm.mul_const _

private lemma integral_pi_prod_gaussian :
    ∀ (N : ℕ) (f : Fin N → ℝ → ℝ), (∀ k, Integrable (f k) (gaussianReal 0 1)) →
      Integrable (fun y : Fin N → ℝ => ∏ k : Fin N, f k (y k))
        (Measure.pi fun _ => gaussianReal 0 1) ∧
      (∫ y : Fin N → ℝ, (∏ k : Fin N, f k (y k)) ∂(Measure.pi fun _ => gaussianReal 0 1)) =
        ∏ k : Fin N, ∫ x, f k x ∂gaussianReal 0 1 := by
  intro N
  induction N with
  | zero =>
    intro f _
    refine ⟨integrable_const _, ?_⟩
    simp
  | succ k ih =>
    intro f hf
    let μ0 : Measure ℝ := gaussianReal 0 1
    let μk : Measure (Fin k → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let μ : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have ihk := ih (fun i : Fin k => f i.succ) (fun i => hf i.succ)
    let g1 : (Fin k → ℝ) → ℝ := fun y => ∏ i : Fin k, f i.succ (y i)
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * g1 p.2) (μ0.prod μk) :=
      integrable_mul_prod (hf 0) ihk.1
    have hprod_val : (∫ p : ℝ × (Fin k → ℝ), f 0 p.1 * g1 p.2 ∂(μ0.prod μk)) =
        (∫ x, f 0 x ∂μ0) * ∏ i : Fin k, ∫ x, f i.succ x ∂μ0 := by
      exact (integral_prod_mul (f 0) g1).trans (by dsimp [g1]; rw [ihk.2])
    have hcomp_eq : (fun y : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (y i)) =
        fun y => (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * g1 p.2) (e y) := by
      ext y
      rw [Fin.prod_univ_succ]
      rfl
    rw [hcomp_eq]
    refine ⟨?_, ?_⟩
    · refine (integrable_map_measure (μ := μ)
          (g := fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * g1 p.2)
          (by rw [hmp.map_eq]; exact hprod_int.aestronglyMeasurable) e.measurable.aemeasurable).mp ?_
      rw [hmp.map_eq]
      exact hprod_int
    · calc (∫ y, (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * g1 p.2) (e y) ∂μ)
          = ∫ p, f 0 p.1 * g1 p.2 ∂Measure.map e μ := by
              symm
              exact integral_map e.measurable.aemeasurable
                (by rw [hmp.map_eq]; exact hprod_int.aestronglyMeasurable)
        _ = (∫ x, f 0 x ∂μ0) * ∏ i : Fin k, ∫ x, f i.succ x ∂μ0 := by
              rw [hmp.map_eq, hprod_val]
        _ = ∏ i : Fin (k + 1), ∫ x, f i x ∂μ0 :=
              (Fin.prod_univ_succ (fun i : Fin (k + 1) => ∫ x, f i x ∂μ0)).symm

private lemma integral_tilted_homog {m n L : ℕ} {θ b : ℝ} (hθ : 0 < θ)
    (P : Poly m n) (hP : IsHomog P (2 * m * L)) :
    Integrable (fun X : Sample m n =>
        MvPolynomial.eval (Function.uncurry X) P *
          Real.exp (-θ * (L : ℝ) * ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2))
        (OMA.S_mo_404550.matrixGaussian m n) ∧
      ((θ / b) ^ m) ^ L *
        (∫ X : Sample m n, MvPolynomial.eval (Function.uncurry X) P *
          Real.exp (-θ * (L : ℝ) * ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2)
            ∂OMA.S_mo_404550.matrixGaussian m n) =
        OMA.S_mo_404550.tilted θ b L P := by
  have hmp := measurePreserving_sampleEquiv m n
  let μflat : Measure (Fin (m * n) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hS_eq : ∀ X : Sample m n,
      (∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2) =
        ∑ k : Fin (m * n), (sampleEquiv m n X k) ^ 2 := by
    intro X
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv (fun k => (sampleEquiv m n X k) ^ 2)]
    refine Finset.sum_congr rfl fun ⟨r, j⟩ _ => ?_
    dsimp [sampleEquiv]
    rw [Equiv.symm_apply_apply]
    rfl
  have hexp_prod : ∀ y : Fin (m * n) → ℝ,
      Real.exp (-θ * (L : ℝ) * ∑ k : Fin (m * n), (y k) ^ 2) =
        ∏ k : Fin (m * n), Real.exp (-θ * (L : ℝ) * (y k) ^ 2) := by
    intro y
    rw [Finset.mul_sum, Real.exp_sum]
  have hmono_int : ∀ (f : (Fin m × Fin n) →₀ ℕ),
      Integrable (fun y : Fin (m * n) → ℝ =>
        (∏ k : Fin (m * n), (y k) ^ (f (finProdFinEquiv.symm k)) *
          Real.exp (-θ * (L : ℝ) * (y k) ^ 2))) μflat ∧
      (∫ y : Fin (m * n) → ℝ,
        (∏ k : Fin (m * n), (y k) ^ (f (finProdFinEquiv.symm k)) *
          Real.exp (-θ * (L : ℝ) * (y k) ^ 2)) ∂μflat) =
        (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2)) *
          ∏ ij : Fin m × Fin n, OMA.S_mo_404550.normalPower (f ij) := by
    intro f
    have hcoord := fun k : Fin (m * n) =>
      tilted_1d_moment (f (finProdFinEquiv.symm k)) L θ hθ
    have hpi := integral_pi_prod_gaussian (m * n)
      (fun k x => x ^ (f (finProdFinEquiv.symm k)) * Real.exp (-θ * (L : ℝ) * x ^ 2))
      (fun k => (hcoord k).1)
    refine ⟨hpi.1, ?_⟩
    rw [hpi.2]
    simp_rw [fun k => (hcoord k).2, Finset.prod_mul_distrib]
    have ha1_pos : 0 < 1 + 2 * (L : ℝ) * θ := by positivity
    have hpow_prod :
        (∏ k : Fin (m * n), (1 + 2 * (L : ℝ) * θ) ^
          (-((1 + (f (finProdFinEquiv.symm k) : ℝ)) / 2))) =
        (1 + 2 * (L : ℝ) * θ) ^
          (-(((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2)) := by
      have hsum_exp :
          ∑ k : Fin (m * n), (-((1 + (f (finProdFinEquiv.symm k) : ℝ)) / 2)) =
            -(((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2) := by
        have hsum_f : (∑ k : Fin (m * n), (f (finProdFinEquiv.symm k) : ℝ)) =
            ((f.sum fun _ e => e : ℕ) : ℝ) := by
          have h1 : (∑ k : Fin (m * n), f (finProdFinEquiv.symm k)) = f.sum fun _ e => e := by
            rw [Equiv.sum_comp finProdFinEquiv.symm (fun ij => f ij)]
            change (∑ ij : Fin m × Fin n, f ij) = f.sum fun _ e => e
            exact (Finset.sum_subset (Finset.subset_univ f.support)
              (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm
          exact_mod_cast h1
        simp_rw [Finset.sum_neg_distrib]
        have hadd : (∑ k : Fin (m * n), (1 + (f (finProdFinEquiv.symm k) : ℝ)) / 2) =
            ((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2 := by
          simp_rw [add_div, Finset.sum_add_distrib]
          rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, ← Finset.sum_div, hsum_f]
        linarith
      rw [← Real.rpow_sum_of_pos ha1_pos, hsum_exp]
    have hnp_prod :
        (∏ k : Fin (m * n), OMA.S_mo_404550.normalPower (f (finProdFinEquiv.symm k))) =
          ∏ ij : Fin m × Fin n, OMA.S_mo_404550.normalPower (f ij) :=
      Equiv.prod_comp finProdFinEquiv.symm (fun ij => OMA.S_mo_404550.normalPower (f ij))
    rw [hpow_prod, hnp_prod]
  let G_flat : (Fin (m * n) → ℝ) → ℝ := fun y =>
    (∑ f ∈ P.support, P.coeff f * ∏ k : Fin (m * n),
      (y k) ^ (f (finProdFinEquiv.symm k)) * Real.exp (-θ * (L : ℝ) * (y k) ^ 2))
  have hG_eq : ∀ X : Sample m n,
      MvPolynomial.eval (Function.uncurry X) P *
          Real.exp (-θ * (L : ℝ) * ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2) =
        G_flat (sampleEquiv m n X) := by
    intro X
    rw [hS_eq, hexp_prod, MvPolynomial.eval_eq']
    simp only [G_flat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc]
    congr 1
    have hprod_eval :
        (∏ ij : Fin m × Fin n, (Function.uncurry X ij) ^ (f ij)) =
          ∏ k : Fin (m * n), (sampleEquiv m n X k) ^ (f (finProdFinEquiv.symm k)) := by
      refine (Equiv.prod_comp finProdFinEquiv.symm
        (fun ij => (Function.uncurry X ij) ^ (f ij))).symm.trans ?_
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [sampleEquiv]
    rw [hprod_eval, ← Finset.prod_mul_distrib]
  have hG_int : Integrable G_flat μflat :=
    integrable_finsetSum P.support fun f _ => (hmono_int f).1.const_mul (P.coeff f)
  have hG_mean : (∫ y : Fin (m * n) → ℝ, G_flat y ∂μflat) =
      (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((m * L : ℕ) : ℝ))) *
        OMA.S_mo_404550.normalMoment P := by
    simp only [G_flat]
    rw [integral_finsetSum P.support fun f _ => (hmono_int f).1.const_mul (P.coeff f)]
    simp_rw [integral_const_mul, fun f => (hmono_int f).2]
    have hfac : ∀ f ∈ P.support,
        (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2)) =
          (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((m * L : ℕ) : ℝ))) := by
      intro f hf
      have hfdeg : (f.sum fun _ e => e : ℕ) = 2 * m * L := hP f hf
      rw [hfdeg]
      congr 2
      push_cast
      ring
    calc ∑ f ∈ P.support, P.coeff f *
            ((1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((f.sum fun _ e => e : ℕ) : ℝ) / 2)) *
              ∏ ij : Fin m × Fin n, OMA.S_mo_404550.normalPower (f ij))
        = ∑ f ∈ P.support, (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((m * L : ℕ) : ℝ))) *
            (P.coeff f * ∏ ij : Fin m × Fin n, OMA.S_mo_404550.normalPower (f ij)) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [hfac f hf]
          ring
      _ = (1 + 2 * (L : ℝ) * θ) ^ (-(((m * n : ℕ) : ℝ) / 2 + ((m * L : ℕ) : ℝ))) *
            OMA.S_mo_404550.normalMoment P := by
          rw [← Finset.mul_sum]
          rfl
  simp_rw [hG_eq]
  refine ⟨?_, ?_⟩
  · refine (integrable_map_measure (μ := OMA.S_mo_404550.matrixGaussian m n) (g := G_flat)
        (by rw [hmp.map_eq]; exact hG_int.aestronglyMeasurable)
        (sampleEquiv m n).measurable.aemeasurable).mp ?_
    rw [hmp.map_eq]
    exact hG_int
  · have hint_eq : (∫ X, G_flat (sampleEquiv m n X) ∂OMA.S_mo_404550.matrixGaussian m n) =
        ∫ y, G_flat y ∂μflat := by
      calc (∫ X, G_flat (sampleEquiv m n X) ∂OMA.S_mo_404550.matrixGaussian m n)
          = ∫ y, G_flat y ∂Measure.map (sampleEquiv m n) (OMA.S_mo_404550.matrixGaussian m n) := by
              refine (integral_map (sampleEquiv m n).measurable.aemeasurable ?_).symm
              rw [hmp.map_eq]
              exact hG_int.aestronglyMeasurable
        _ = ∫ y, G_flat y ∂μflat := by rw [hmp.map_eq]
    rw [hint_eq, hG_mean]
    simp only [OMA.S_mo_404550.tilted]
    have ha1_pos : 0 < 1 + 2 * (L : ℝ) * θ := by positivity
    rw [Real.rpow_neg ha1_pos.le]
    by_cases hb0 : b = 0
    · subst hb0
      by_cases hmL : m * L = 0
      · rcases Nat.mul_eq_zero.mp hmL with rfl | rfl <;>
          · simp only [pow_zero, zero_div, one_pow, one_mul]
            ring
      · have hm0 : m ≠ 0 := left_ne_zero_of_mul hmL
        have hL0 : L ≠ 0 := right_ne_zero_of_mul hmL
        simp [hm0, hL0]
    · have hb_pow : ((θ / b) ^ m) ^ L = (((b / θ) ^ m) ^ L)⁻¹ := by
        rw [← inv_pow, ← inv_pow, inv_div]
      rw [hb_pow]
      ring

private lemma prove_main : ∀ (m n : ℕ) (_hm : 0 < m) (_hmn : m ≤ n) (a : Fin n → ℝ)
    (θ b : ℝ) (_ht : 0 < θ) (_ha : ∀ i, 0 < a i ∧ a i ≤ b),
    (∀ i j, i ≠ j → OMA.S_mo_404550.meanEntry m a i j = 0) ∧
    (∀ i K, OMA.S_mo_404550.partialEntry m a θ b i K ≤ OMA.S_mo_404550.meanEntry m a i i ∧
      OMA.S_mo_404550.meanEntry m a i i ≤
        OMA.S_mo_404550.partialEntry m a θ b i K + OMA.S_mo_404550.errorFactor m a θ b K / a i) ∧
    Tendsto (OMA.S_mo_404550.errorFactor m a θ b) atTop (𝓝 0) := by
  intro m n hm hmn a θ b hθ ha
  have ha_pos : ∀ i, 0 < a i := fun i => (ha i).1
  have hb_pos : 0 < b := lt_of_lt_of_le (ha ⟨0, lt_of_lt_of_le hm hmn⟩).1
    (ha ⟨0, lt_of_lt_of_le hm hmn⟩).2
  let μ : Measure (Sample m n) := OMA.S_mo_404550.matrixGaussian m n
  have : IsProbabilityMeasure μ := by
    simp only [μ, OMA.S_mo_404550.matrixGaussian]
    infer_instance
  let S : Sample m n → ℝ := fun X => ∑ r : Fin m, ∑ j : Fin n, (X r j) ^ 2
  let q : Sample m n → ℝ := fun X =>
    (θ / b) ^ m * Real.exp (-θ * S X) * (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det
  have hq_bounds : ∀ X : Sample m n, 0 ≤ q X ∧ q X ≤ 1 := by
    intro X
    have hdet_nn := gram_det_nonneg a ha_pos X
    have hdet_le := gram_det_le_tilted_bound hm hmn a θ b hθ ha X
    have hq_nn : 0 ≤ q X := by
      refine mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hθ.le hb_pos.le) m)
        (Real.exp_pos _).le) hdet_nn
    have hq_le : q X ≤ 1 := by
      have h1 : Real.exp (-θ * S X) * (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det ≤
          (b / θ) ^ m := by
        rw [show -θ * S X = -(θ * S X) by ring, Real.exp_neg, mul_comm (Real.exp (θ * S X))⁻¹,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hdet_le
      have hmul1 : (θ / b) * (b / θ) = 1 := by field_simp [hθ.ne', hb_pos.ne']
      calc q X = (θ / b) ^ m * (Real.exp (-θ * S X) *
            (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det) := by ring
        _ ≤ (θ / b) ^ m * (b / θ) ^ m :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (div_nonneg hθ.le hb_pos.le) m)
        _ = 1 := by rw [← mul_pow, hmul1, one_pow]
    exact ⟨hq_nn, hq_le⟩
  have hdet_pos_ae := ae_gram_det_pos hm hmn a ha_pos
  have hq_pos_ae : ∀ᵐ X ∂μ, 0 < q X := by
    filter_upwards [hdet_pos_ae] with X hX
    exact mul_pos (mul_pos (pow_pos (div_pos hθ hb_pos) m) (Real.exp_pos _)) hX
  have hq_pow_eq : ∀ (l : ℕ) (X : Sample m n),
      (q X) ^ l = ((θ / b) ^ m) ^ l *
        (MvPolynomial.eval (Function.uncurry X) ((OMA.S_mo_404550.gram m a).det ^ l) *
          Real.exp (-θ * (l : ℝ) * S X)) := by
    intro l X
    simp only [q, mul_pow, map_pow, eval_gram_det]
    have hexp : (Real.exp (-θ * S X)) ^ l = Real.exp (-θ * (l : ℝ) * S X) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  have htilted_det : ∀ l : ℕ,
      OMA.S_mo_404550.tilted θ b l ((OMA.S_mo_404550.gram m a).det ^ l) =
        ∫ X, (q X) ^ l ∂μ := by
    intro l
    have hhom : IsHomog ((OMA.S_mo_404550.gram m a).det ^ l) (2 * m * l) :=
      isHomog_pow (isHomog_gram_det m a) l
    have ht := (integral_tilted_homog (b := b) hθ _ hhom).2
    rw [← ht]
    simp_rw [hq_pow_eq l]
    dsimp only [S, μ]
    simp_rw [integral_const_mul]
  have hq_meas : Measurable q := by
    have hS_meas : Measurable S :=
      Finset.measurable_sum Finset.univ fun r _ =>
        Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp (measurable_pi_apply r)).pow_const 2
    have hdet_meas : Measurable fun X : Sample m n =>
        (Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ).det := by
      simp_rw [← eval_gram_det]
      exact measurable_mvpoly_eval _
    exact (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul hS_meas))).mul hdet_meas
  have hq_pow_int : ∀ l : ℕ, Integrable (fun X => (q X) ^ l) μ := fun l =>
    Integrable.of_bound (hq_meas.pow_const l).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (pow_nonneg (hq_bounds X).1 l)]
        exact pow_le_one₀ (hq_bounds X).1 (hq_bounds X).2)
  have herr_eq : ∀ K : ℕ,
      OMA.S_mo_404550.errorFactor m a θ b K = ∫ X, (1 - q X) ^ (K + 1) ∂μ := by
    intro K
    simp only [OMA.S_mo_404550.errorFactor]
    simp_rw [htilted_det]
    have hconst_int : ∀ l : ℕ,
        Integrable (fun X => (-1 : ℝ) ^ l * ((K + 1).choose l : ℝ) * (q X) ^ l) μ := fun l =>
      (hq_pow_int l).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum (Finset.range (K + 2)) fun l _ => hconst_int l]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    have hbin := add_pow (-q X) (1 : ℝ) (K + 1)
    rw [add_comm (-q X) 1, ← sub_eq_add_neg] at hbin
    dsimp only
    rw [hbin]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_pow, mul_one, show (-q X) = (-1 : ℝ) * q X by ring, mul_pow]
    ring
  refine ⟨meanEntry_off_diag a, ?_, ?_⟩
  · intro i K
    have hest_meas : Measurable fun X : Sample m n =>
        OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i :=
      measurable_estimate_entry a i i
    have hest_bounds_ae : ∀ᵐ X ∂μ,
        0 ≤ OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i ∧
        OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i ≤ (a i)⁻¹ := by
      filter_upwards [hdet_pos_ae] with X hX
      exact estimate_diag_bounds a ha_pos X hX.ne' i
    have hest_int : Integrable (fun X : Sample m n =>
        OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i) μ := by
      refine Integrable.of_bound hest_meas.aestronglyMeasurable (a i)⁻¹ ?_
      filter_upwards [hest_bounds_ae] with X hX
      rw [Real.norm_of_nonneg hX.1]
      exact hX.2
    have htilted_cof : ∀ l : ℕ,
        OMA.S_mo_404550.tilted θ b (l + 1)
          (OMA.S_mo_404550.cofactorEntry m a i * (OMA.S_mo_404550.gram m a).det ^ l) =
          ∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
            (q X) ^ (l + 1) ∂μ := by
      intro l
      have hhom : IsHomog
          (OMA.S_mo_404550.cofactorEntry m a i * (OMA.S_mo_404550.gram m a).det ^ l)
          (2 * m * (l + 1)) := by
        rw [Nat.mul_succ, add_comm]
        exact isHomog_mul (isHomog_cofactorEntry m hm a i) (isHomog_pow (isHomog_gram_det m a) l)
      have ht := (integral_tilted_homog (b := b) hθ _ hhom).2
      rw [← ht]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hdet_pos_ae] with X hX
      let G := Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ
      have hdet_ne : G.det ≠ 0 := hX.ne'
      have hest_cof :
          OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i =
            (G.det)⁻¹ * MvPolynomial.eval (Function.uncurry X)
              (OMA.S_mo_404550.cofactorEntry m a i) := by
        rw [eval_cofactorEntry a i X]
        have hinv : G⁻¹ = (G.det)⁻¹ • G.adjugate := by simp [Matrix.inv_def]
        simp only [OMA.S_mo_404550.estimate, show Matrix.of X * Matrix.diagonal a * (Matrix.of X)ᵀ = G from rfl,
          hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hest_cof, map_mul, map_pow, eval_gram_det]
      dsimp only [S] at *
      have hexp1 : Real.exp (-θ * ((l + 1 : ℕ) : ℝ) * S X) =
          Real.exp (-θ * S X) * (Real.exp (-θ * S X)) ^ l := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have hq_succ : (q X) ^ (l + 1) =
          (θ / b) ^ m * Real.exp (-θ * S X) * G.det *
            (((θ / b) ^ m) ^ l * (Real.exp (-θ * S X)) ^ l * (G.det) ^ l) := by
        rw [pow_succ']
        simp only [q, mul_pow]
        ring
      rw [hq_succ, hexp1]
      have hcancel : (G.det)⁻¹ * G.det = 1 := inv_mul_cancel₀ hdet_ne
      calc ((θ / b) ^ m) ^ (l + 1) *
            (MvPolynomial.eval (Function.uncurry X) (OMA.S_mo_404550.cofactorEntry m a i) *
              G.det ^ l * (Real.exp (-θ * S X) * Real.exp (-θ * S X) ^ l))
          = ((G.det)⁻¹ * G.det) *
              (((θ / b) ^ m) ^ (l + 1) *
                MvPolynomial.eval (Function.uncurry X) (OMA.S_mo_404550.cofactorEntry m a i) *
                  G.det ^ l * Real.exp (-θ * S X) * Real.exp (-θ * S X) ^ l) := by
              rw [hcancel, one_mul]; ring
        _ = (G.det)⁻¹ * MvPolynomial.eval (Function.uncurry X) (OMA.S_mo_404550.cofactorEntry m a i) *
              ((θ / b) ^ m * Real.exp (-θ * S X) * G.det *
                (((θ / b) ^ m) ^ l * Real.exp (-θ * S X) ^ l * G.det ^ l)) := by
              ring
    have hterm_int : ∀ l : ℕ,
        Integrable (fun X => (-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) *
          (OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
            (q X) ^ (l + 1))) μ := by
      intro l
      refine Integrable.of_bound
        ((hest_meas.mul (hq_meas.pow_const (l + 1))).const_mul _).aestronglyMeasurable
        (|(-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ)| * (a i)⁻¹) ?_
      filter_upwards [hest_bounds_ae] with X hX
      rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hX.1,
        Real.norm_of_nonneg (pow_nonneg (hq_bounds X).1 (l + 1))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i * q X ^ (l + 1)
          ≤ (a i)⁻¹ * 1 := mul_le_mul hX.2 (pow_le_one₀ (hq_bounds X).1 (hq_bounds X).2)
              (pow_nonneg (hq_bounds X).1 _) (inv_pos.mpr (ha_pos i)).le
        _ = (a i)⁻¹ := mul_one _
    have hpart_eq : OMA.S_mo_404550.partialEntry m a θ b i K =
        ∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
          (1 - (1 - q X) ^ (K + 1)) ∂μ := by
      simp only [OMA.S_mo_404550.partialEntry]
      simp_rw [htilted_cof, ← integral_const_mul]
      rw [← integral_finsetSum (Finset.range (K + 1)) fun l _ => hterm_int l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      have hsum_bin :
          (∑ l ∈ Finset.range (K + 1),
            (-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) * (q X) ^ (l + 1)) =
            1 - (1 - q X) ^ (K + 1) := by
        have hbin := add_pow (-q X) (1 : ℝ) (K + 1)
        rw [add_comm (-q X) 1, ← sub_eq_add_neg, Finset.sum_range_succ'] at hbin
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one] at hbin
        have hneg_sum :
            (∑ l ∈ Finset.range (K + 1), (-1 : ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) * (q X) ^ (l + 1)) =
              -(∑ l ∈ Finset.range (K + 1), (-q X) ^ (l + 1) * ((K + 1).choose (l + 1) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show (-q X) = (-1 : ℝ) * q X by ring, mul_pow, pow_succ]
          ring
        linarith
      dsimp only
      rw [← hsum_bin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hdiff_int : Integrable (fun X =>
        OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
          (1 - q X) ^ (K + 1)) μ := by
      refine Integrable.of_bound
        ((hest_meas.mul ((measurable_const.sub hq_meas).pow_const (K + 1))).aestronglyMeasurable)
        (a i)⁻¹ ?_
      filter_upwards [hest_bounds_ae] with X hX
      have h1q_nn : 0 ≤ 1 - q X := sub_nonneg.mpr (hq_bounds X).2
      have h1q_le : 1 - q X ≤ 1 := by linarith [(hq_bounds X).1]
      rw [Real.norm_of_nonneg (mul_nonneg hX.1 (pow_nonneg h1q_nn _))]
      calc OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i * (1 - q X) ^ (K + 1)
          ≤ (a i)⁻¹ * 1 := mul_le_mul hX.2 (pow_le_one₀ h1q_nn h1q_le)
              (pow_nonneg h1q_nn _) (inv_pos.mpr (ha_pos i)).le
        _ = (a i)⁻¹ := mul_one _
    have hpart_int : Integrable (fun X =>
        OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
          (1 - (1 - q X) ^ (K + 1))) μ := by
      have hid : (fun X => OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
            (1 - (1 - q X) ^ (K + 1))) =
          fun X => OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i -
            OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i * (1 - q X) ^ (K + 1) := by
        ext X; ring
      rw [hid]
      exact hest_int.sub hdiff_int
    have hdiff_eq : OMA.S_mo_404550.meanEntry m a i i - OMA.S_mo_404550.partialEntry m a θ b i K =
        ∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i *
          (1 - q X) ^ (K + 1) ∂μ := by
      change (∫ X, OMA.S_mo_404550.estimate (Matrix.diagonal a) (Matrix.of X) i i ∂μ) -
        OMA.S_mo_404550.partialEntry m a θ b i K = _
      rw [hpart_eq, ← integral_sub hest_int hpart_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    have hdiff_nn : 0 ≤ OMA.S_mo_404550.meanEntry m a i i - OMA.S_mo_404550.partialEntry m a θ b i K := by
      rw [hdiff_eq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hest_bounds_ae] with X hX
      exact mul_nonneg hX.1 (pow_nonneg (sub_nonneg.mpr (hq_bounds X).2) _)
    have h1q_pow_int : Integrable (fun X => (1 - q X) ^ (K + 1)) μ := by
      refine Integrable.of_bound
        ((measurable_const.sub hq_meas).pow_const (K + 1)).aestronglyMeasurable 1 ?_
      filter_upwards with X
      have h1 : 0 ≤ 1 - q X := sub_nonneg.mpr (hq_bounds X).2
      have h2 : 1 - q X ≤ 1 := by linarith [(hq_bounds X).1]
      rw [Real.norm_of_nonneg (pow_nonneg h1 _)]
      exact pow_le_one₀ h1 h2
    have hdiff_le : OMA.S_mo_404550.meanEntry m a i i - OMA.S_mo_404550.partialEntry m a θ b i K ≤
        OMA.S_mo_404550.errorFactor m a θ b K / a i := by
      rw [hdiff_eq, herr_eq K, div_eq_inv_mul, ← integral_const_mul]
      refine integral_mono_ae hdiff_int (h1q_pow_int.const_mul (a i)⁻¹) ?_
      filter_upwards [hest_bounds_ae] with X hX
      exact mul_le_mul_of_nonneg_right hX.2 (pow_nonneg (sub_nonneg.mpr (hq_bounds X).2) _)
    exact ⟨by linarith, by linarith⟩
  · have herr_fun : OMA.S_mo_404550.errorFactor m a θ b =
        fun K => ∫ X, (1 - q X) ^ (K + 1) ∂μ := funext herr_eq
    rw [herr_fun]
    rw [show (0 : ℝ) = ∫ _ : Sample m n, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro K
      exact ((measurable_const.sub hq_meas).pow_const (K + 1)).aestronglyMeasurable
    · intro K
      refine Filter.Eventually.of_forall fun X => ?_
      have h1q_nn : 0 ≤ 1 - q X := sub_nonneg.mpr (hq_bounds X).2
      have h1q_le : 1 - q X ≤ 1 := by linarith [(hq_bounds X).1]
      rw [Real.norm_of_nonneg (pow_nonneg h1q_nn _)]
      exact pow_le_one₀ h1q_nn h1q_le
    · filter_upwards [hq_pos_ae] with X hX
      have h1q_nn : 0 ≤ 1 - q X := sub_nonneg.mpr (hq_bounds X).2
      have h1q_lt : 1 - q X < 1 := by linarith
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one h1q_nn h1q_lt).comp
        (tendsto_add_atTop_nat 1)

end OMA.P_mo_404550

/-- Proves that off-diagonal expectations vanish by column reflection symmetry, establishes the
two-sided tilted binomial bounds for diagonal entries using positive-semidefiniteness and AM-GM,
and proves `errorFactor → 0` via dominated convergence. -/
theorem OMA.solution : type_of% @OMA.S_mo_404550.main :=
  OMA.P_mo_404550.prove_main
