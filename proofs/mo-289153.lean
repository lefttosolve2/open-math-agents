import OMAStatements.S_mo_289153
import Mathlib

/-!
Every square complex matrix is similar to its transpose.

Proof: view `ℂ^n` as a `ℂ[X]`-module through `M`; by the structure theorem it is a finite
direct sum of cyclic modules `ℂ[X] ⧸ (q)`. Each cyclic module carries the nondegenerate form
`(a, b) ↦ coeff_{deg q - 1} (a * b mod q)`, for which multiplication by `X` is self-adjoint.
Summing gives a nondegenerate bilinear form `B` on `ℂ^n` with `B (M x) y = B x (M y)`; its Gram
matrix `P` is invertible and satisfies `P M = Mᵀ P`.
-/

open Polynomial Matrix


private theorem cyc_monic {K : Type} [Field K] (q : K[X]) (hq : q.Monic) :
    ∃ φ : AdjoinRoot q →ₗ[K] K, ∀ a : AdjoinRoot q, a ≠ 0 → ∃ b, φ (a * b) ≠ 0 := by
  refine ⟨(lcoeff K (q.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hq), ?_⟩
  intro a ha
  set r := AdjoinRoot.modByMonicHom hq a with hr
  have har : AdjoinRoot.mk q r = a := AdjoinRoot.mk_leftInverse hq a
  have hr0 : r ≠ 0 := by
    rintro h; apply ha; rw [← har, h, map_zero]
  have hq1 : q ≠ 1 := by
    rintro rfl; apply ha
    rw [← har, AdjoinRoot.mk_eq_zero]; exact one_dvd _
  have hdeg : r.natDegree < q.natDegree := by
    have := AdjoinRoot.modByMonicHom_mk hq r
    rw [har] at this
    rw [← hr] at this
    rw [this]
    exact natDegree_modByMonic_lt _ hq hq1
  refine ⟨AdjoinRoot.mk q (X ^ (q.natDegree - 1 - r.natDegree)), ?_⟩
  rw [← har, ← map_mul]
  simp only [LinearMap.coe_comp, Function.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  have hlt : (r * X ^ (q.natDegree - 1 - r.natDegree)).degree < q.degree := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree hr0, degree_eq_natDegree hq.ne_zero]
    norm_cast
    omega
  rw [(modByMonic_eq_self_iff hq).2 hlt]
  obtain ⟨m, hm⟩ : ∃ m, m = q.natDegree - 1 - r.natDegree := ⟨_, rfl⟩
  rw [← hm, show q.natDegree - 1 = r.natDegree + m by omega, coeff_mul_X_pow]
  exact leadingCoeff_ne_zero.2 hr0

private theorem cyc {K : Type} [Field K] (q : K[X]) (hq : q ≠ 0) :
    ∃ B : (K[X] ⧸ K[X] ∙ q) →ₗ[K] (K[X] ⧸ K[X] ∙ q) →ₗ[K] K,
      (∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)) ∧ ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0 := by
  have e : (K[X] ∙ q) = Ideal.span {q * C q.leadingCoeff⁻¹} :=
    (Ideal.span_singleton_mul_right_unit (isUnit_C.2 (by simpa using hq)) _).symm
  rw [e]
  obtain ⟨φ, hφ⟩ := cyc_monic _ (monic_mul_leadingCoeff_inv hq)
  refine ⟨(LinearMap.mul K _).compr₂ φ, ?_, ?_⟩
  · intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rename_i a b
    show φ (AdjoinRoot.mk _ (X * a) * AdjoinRoot.mk _ b) = φ (AdjoinRoot.mk _ a * AdjoinRoot.mk _ (X * b))
    rw [← map_mul, ← map_mul, mul_assoc, mul_left_comm]
  · intro x hx
    obtain ⟨b, hb⟩ := hφ x hx
    exact ⟨b, hb⟩

private theorem dsum {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Module K[X] (A i)]
    (h : ∀ i, ∃ B : A i →ₗ[K] A i →ₗ[K] K,
      (∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)) ∧ ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) :
    ∃ B : (DirectSum ι A) →ₗ[K] (DirectSum ι A) →ₗ[K] K,
      (∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)) ∧ ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0 := by
  choose B hB1 hB2 using h
  refine ⟨LinearMap.mk₂ K (fun x y => ∑ i, B i (x i) (y i)) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro x x' y; simp [Finset.sum_add_distrib]
  · intro c x y; simp [Finset.mul_sum, DirectSum.smul_apply]
  · intro x y y'; simp [Finset.sum_add_distrib]
  · intro c x y; simp [Finset.mul_sum, DirectSum.smul_apply]
  · intro x y
    simp only [LinearMap.mk₂_apply, DirectSum.smul_apply, hB1]
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (DFinsupp.ext (fun i => by simpa using hc i))
    obtain ⟨y, hy⟩ := hB2 i (x i) hi
    refine ⟨DirectSum.of A i y, ?_⟩
    simp only [LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single i]
    · simpa using hy
    · intro j _ hj
      rw [DirectSum.of_apply, dif_neg (Ne.symm hj), map_zero]
    · simp

private theorem key {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    ∃ B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K,
      (∀ x y, B (M *ᵥ x) y = B x (M *ᵥ y)) ∧ ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0 := by
  classical
  set f := Matrix.toLin' M
  have ht : Module.IsTorsion K[X] (Module.AEval' f) :=
    Module.AEval.isTorsion_of_finiteDimensional K (Fin n → K) f
  obtain ⟨ι, _, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  obtain ⟨BW, h1, h2⟩ := dsum (K := K) (fun i => K[X] ⧸ K[X] ∙ p i ^ e i)
    (fun i => cyc _ (pow_ne_zero _ (hp i).ne_zero))
  let g : (Fin n → K) →ₗ[K] DirectSum ι (fun i => K[X] ⧸ K[X] ∙ p i ^ e i) :=
    (eqv.restrictScalars K).toLinearMap ∘ₗ (Module.AEval'.of f).toLinearMap
  have hg : ∀ x, g (M *ᵥ x) = (X : K[X]) • g x := by
    intro x
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.restrictScalars_apply]
    rw [← map_smul, Module.AEval'.X_smul_of]
    rfl
  refine ⟨BW.compl₁₂ g g, ?_, ?_⟩
  · intro x y
    simp only [LinearMap.compl₁₂_apply, hg, h1]
  · intro x hx
    have hgx : g x ≠ 0 := by
      intro h0
      apply hx
      simpa [g] using h0
    obtain ⟨w, hw⟩ := h2 _ hgx
    refine ⟨(Module.AEval'.of f).symm (eqv.symm w), ?_⟩
    simp only [LinearMap.compl₁₂_apply]
    convert hw
    simp [g]

theorem OMA.solution : type_of% @OMA.S_mo_289153.main := by
  intro n M
  obtain ⟨B, h1, h2⟩ := key M
  set P := LinearMap.toMatrix₂' ℂ B
  have hB : ∀ x y, B x y = x ⬝ᵥ (P *ᵥ y) := by
    intro x y
    rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  have hdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvP⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    obtain ⟨y, hy⟩ := h2 v hv
    apply hy
    rw [hB, Matrix.dotProduct_mulVec, hvP, zero_dotProduct]
  have hPM : P * M = M.transpose * P := by
    ext i j
    have := h1 (Pi.single i 1) (Pi.single j 1)
    rw [hB, hB] at this
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply] at this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply] at this
    simp only [Matrix.transpose_apply]
    exact this.symm
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).2 hu, ?_⟩
  rw [hPM, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
