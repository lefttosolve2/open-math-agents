import OMAStatements.S_mo_495775
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# A counterexample in the standard complex special orthogonal group

On two tensor factors the group contains a nontrivial unipotent one-parameter
subgroup. Its projective orbits rule out a monomial basis, and conjugation by
one of its elements forces every normalized subgroup of decomposable operators
to preserve a common plane. On three factors both lifts preserve the standard
symmetric bilinear form.
-/

namespace OMA.S_mo_495775.Counterexample

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

noncomputable def K : Mat2 := !![0, 1; -1, 0]
noncomputable def B : Mat2 := !![1, Complex.I; Complex.I, -1]
noncomputable def N : Mat4 := Matrix.kronecker K B
noncomputable def U : Mat4 := 1 + N
noncomputable def Uneg : Mat4 := 1 - N

end OMA.S_mo_495775.Counterexample

namespace OMA.S_mo_495775.Counterexample

open Matrix
open scoped Matrix Kronecker

/-- The group preserving the standard complex symmetric bilinear form. -/
def orthogonal (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (SL ι) where
  carrier := {g | g.val.transpose * g.val = 1}
  one_mem' := by change (1 : Matrix ι ι ℂ)ᵀ * 1 = 1; simp
  mul_mem' {a b} ha hb := by
    change a.val.transpose * a.val = 1 at ha
    change b.val.transpose * b.val = 1 at hb
    change (a.val * b.val).transpose * (a.val * b.val) = 1
    rw [transpose_mul, mul_assoc, ← mul_assoc a.val.transpose, ha, one_mul, hb]
  inv_mem' {a} ha := by
    have h : a.transpose * a = 1 := Subtype.ext ha
    have e : a⁻¹ = a.transpose := calc
      a⁻¹ = (a.transpose * a) * a⁻¹ := by rw [h, one_mul]
      _ = a.transpose := by simp [mul_assoc]
    have e' : (a⁻¹).val = a.val.transpose := congrArg Subtype.val e
    change (a⁻¹).val.transpose * (a⁻¹).val = 1
    rw [e', transpose_transpose, ← e']
    exact congrArg Subtype.val (mul_inv_cancel a)

lemma N_square : N * N = 0 := by
  have hB : B * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  change (K ⊗ₖ B) * (K ⊗ₖ B) = 0
  rw [← Matrix.mul_kronecker_mul, hB, Matrix.kronecker_zero]

lemma N_skew : N.transpose = -N := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [N, Matrix.kronecker, K, B, Matrix.transpose_apply]

lemma N_nonzero : N ≠ 0 := by
  intro h
  have e := congrArg (fun M : Mat4 => M (0, 0) (1, 0)) h
  simp [N, Matrix.kronecker, K, B] at e

/-- The one-parameter subgroup obtained by exponentiating a square-zero matrix. -/
noncomputable def unip (t : ℂ) : Mat4 := 1 + t • N

lemma unip_add (s t : ℂ) : unip s * unip t = unip (s + t) := by
  simp [unip, add_mul, mul_add, N_square, add_smul,
    add_assoc, add_comm, add_left_comm]

lemma unip_transpose (t : ℂ) : (unip t).transpose = unip (-t) := by
  simp [unip, transpose_add, transpose_smul, N_skew]

lemma unip_orthogonal (t : ℂ) : (unip t).transpose * unip t = 1 := by
  rw [unip_transpose, unip_add, neg_add_cancel]
  simp [unip]

lemma unip_det (t : ℂ) : (unip t).det = 1 := by
  have hh := congrArg Matrix.det (unip_orthogonal (t/2))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
  have he : t / 2 + t / 2 = t := by ring
  rwa [← Matrix.det_mul, unip_add, he] at hh

noncomputable def unipSL (t : ℂ) : SL (Pair 2) := ⟨unip t, unip_det t⟩

lemma unip_mem (t : ℂ) : unipSL t ∈ orthogonal (Pair 2) := unip_orthogonal t

lemma one_val : (unipSL 1).val = U := by simp [unipSL, unip, U]

lemma inv_one_val : ((unipSL 1)⁻¹).val = Uneg := by
  have h : unipSL 1 * unipSL (-1) = 1 := by
    apply Subtype.ext
    change unip 1 * unip (-1) = 1
    rw [unip_add, add_neg_cancel]
    simp [unip]
  have hinv : (unipSL 1)⁻¹ = unipSL (-1) := calc
    (unipSL 1)⁻¹ = (unipSL 1)⁻¹ * (unipSL 1 * unipSL (-1)) := by rw [h, mul_one]
    _ = unipSL (-1) := by simp
  rw [hinv]
  simp [unipSL, unip, Uneg, sub_eq_add_neg]

end OMA.S_mo_495775.Counterexample

namespace OMA.S_mo_495775.Counterexample

open Matrix

/-- Every nonfixed projective orbit of the unipotent one-parameter subgroup is infinite. -/
lemma not_monomial : ¬ ActsMonomially (orthogonal (Pair 2)) := by
  classical
  rintro ⟨b, hb⟩
  have hzero : N.mulVecLin = 0 := by
    apply b.ext
    intro i
    change N.mulVec (b i) = 0
    by_contra hn
    have hs : ∀ t : ℂ, ∃ j : Pair 2, ∃ c : ℂ,
        b i + t • N.mulVec (b i) = c • b j := by
      intro t
      obtain ⟨σ, hσ⟩ := hb (unipSL t) (unip_mem t)
      obtain ⟨c, _, hc⟩ := hσ i
      refine ⟨σ i, c, ?_⟩
      simpa only [unipSL, unip, add_mulVec, one_mulVec, smul_mulVec] using hc
    choose j c hj using hs
    obtain ⟨t, s, hts, hjs⟩ := Finite.exists_ne_map_eq_of_infinite j
    have hr (k : ℂ) : N.mulVec (b i) = c k • N.mulVec (b (j k)) := by
      have e := congrArg N.mulVec (hj k)
      simpa [mulVec_add, mulVec_smul, mulVec_mulVec, N_square] using e
    have hns : N.mulVec (b (j s)) ≠ 0 := by
      intro h
      exact hn (by simpa [h] using hr s)
    have hcs : c t = c s := smul_left_injective ℂ hns <| calc
      c t • N.mulVec (b (j s)) = N.mulVec (b i) := by rw [← hjs]; exact (hr t).symm
      _ = c s • N.mulVec (b (j s)) := hr s
    have e : b i + t • N.mulVec (b i) = b i + s • N.mulVec (b i) := by
      rw [hj t, hj s, hjs, hcs]
    exact hts (smul_left_injective ℂ hn (add_left_cancel e))
  apply N_nonzero
  apply Matrix.mulVec_injective
  funext x
  have hx := DFunLike.congr_fun hzero x
  simpa [Matrix.mulVecLin_apply] using hx

end OMA.S_mo_495775.Counterexample

namespace OMA.S_mo_495775.Counterexample

open Matrix Complex

private noncomputable def pureVec (x y : Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  x p.1 * y p.2

private lemma kronecker_mulVec_pure (A D : Mat2) (x y : Fin 2 → ℂ) :
    (Matrix.kronecker A D).mulVec (pureVec x y) = pureVec (A.mulVec x) (D.mulVec y) := by
  funext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker, pureVec]
  ring

private noncomputable def isotropicVec : Fin 2 → ℂ := ![1, I]
private noncomputable def firstVec : Fin 2 → ℂ := ![1, 0]

private lemma B_mulVec_isotropic : B.mulVec isotropicVec = 0 := by
  funext i
  fin_cases i <;> simp [B, isotropicVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma Uneg_fixes_pure (x : Fin 2 → ℂ) :
    Uneg.mulVec (pureVec x isotropicVec) = pureVec x isotropicVec := by
  rw [Uneg, Matrix.sub_mulVec, Matrix.one_mulVec, N, kronecker_mulVec_pure, B_mulVec_isotropic]
  funext p
  simp [pureVec]

private noncomputable def minor (x : Fin 2 × Fin 2 → ℂ) : ℂ :=
  x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)

private lemma minor_pureVec (x y : Fin 2 → ℂ) : minor (pureVec x y) = 0 := by
  dsimp [minor, pureVec]
  ring

private lemma minor_transvection (v : Fin 2 → ℂ) :
    minor (U.mulVec (pureVec firstVec v)) = I * (v 1 - I * v 0) ^ 2 := by
  rw [U, Matrix.add_mulVec, Matrix.one_mulVec, N, kronecker_mulVec_pure]
  simp [minor, pureVec, firstVec, K, B, dotProduct, Fin.sum_univ_two]
  linear_combination (2 * v 0 * v 1 - I * (v 0) ^ 2) * Complex.I_sq

/-- A decomposable matrix whose conjugate by the transvection is decomposable
has a second factor preserving the isotropic line spanned by `(1, I)`. -/
private lemma second_factor_preserves_line (A D P Q : Mat2) (hA : A.det = 1)
    (h : U * Matrix.kronecker A D * Uneg = Matrix.kronecker P Q) :
    (D.mulVec isotropicVec) 1 = I * (D.mulVec isotropicVec) 0 := by
  let x := A⁻¹.mulVec firstVec
  have hx : A.mulVec x = firstVec := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (hA ▸ isUnit_one),
      Matrix.one_mulVec]
  have hy := congrArg (fun M : Mat4 => M.mulVec (pureVec x isotropicVec)) h
  simp only [← Matrix.mulVec_mulVec, Uneg_fixes_pure, kronecker_mulVec_pure, hx] at hy
  have hm := congrArg minor hy
  rw [minor_transvection, minor_pureVec] at hm
  have hs := (mul_eq_zero.mp hm).resolve_left Complex.I_ne_zero
  exact sub_eq_zero.mp (by simpa using hs)

/-- The vectors whose two slices belong to the isotropic line spanned by `(1, I)`. -/
noncomputable def W : Submodule ℂ (Fin 2 × Fin 2 → ℂ) where
  carrier := {x | ∀ i : Fin 2, x (i, 1) = I * x (i, 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change x (i, 1) + y (i, 1) = I * (x (i, 0) + y (i, 0))
    rw [hx i, hy i, mul_add]
  smul_mem' := by
    intro c x hx i
    change c * x (i, 1) = I * (c * x (i, 0))
    rw [hx i]
    ring

theorem W_ne_bot : W ≠ ⊥ := by
  intro heq
  have hm : pureVec firstVec isotropicVec ∈ W := by
    intro i
    simp [pureVec, isotropicVec, mul_comm]
  rw [heq, Submodule.mem_bot] at hm
  have hz := congrFun hm (0, 0)
  simp [pureVec, firstVec, isotropicVec] at hz

theorem W_ne_top : W ≠ ⊤ := by
  intro heq
  have hm : pureVec firstVec firstVec ∈ W := by rw [heq]; exact Submodule.mem_top
  have hz := hm 0
  exact Complex.I_ne_zero (by simpa [pureVec, firstVec] using hz.symm)

theorem preserves_W (A D P Q : Mat2) (hA : A.det = 1)
    (h : U * Matrix.kronecker A D * Uneg = Matrix.kronecker P Q)
    (x : Fin 2 × Fin 2 → ℂ) (hx : x ∈ W) : (Matrix.kronecker A D).mulVec x ∈ W := by
  have hD := second_factor_preserves_line A D P Q hA h
  let a : Fin 2 → ℂ := fun i => x (i, 0)
  have hx' : x = pureVec a isotropicVec := by
    funext ⟨i, j⟩
    fin_cases j
    · simp [pureVec, a, isotropicVec]
    · simpa [pureVec, a, isotropicVec, mul_comm] using hx i
  rw [hx', kronecker_mulVec_pure]
  intro i
  change (A.mulVec a) i * (D.mulVec isotropicVec) 1 =
    I * ((A.mulVec a) i * (D.mulVec isotropicVec) 0)
  rw [hD]
  ring

end OMA.S_mo_495775.Counterexample

namespace OMA.S_mo_495775.Counterexample

open Matrix
open scoped Matrix Kronecker

private lemma kronecker_orthogonal {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1) :
    (A ⊗ₖ B).transpose * (A ⊗ₖ B) = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

lemma adjacent_le (n : ℕ) : adjacentGroup (orthogonal (Pair n)) ≤ orthogonal (Triple n) := by
  apply (Subgroup.closure_le _).mpr
  rintro x (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact kronecker_orthogonal hg (show (1 : Matrix (Fin n) (Fin n) ℂ).transpose * 1 = 1 by simp)
  · let e := Equiv.prodAssoc (Fin n) (Fin n) (Fin n)
    let M := (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ g.val
    have hM : M.transpose * M = 1 := kronecker_orthogonal (by simp) hg
    change (M.submatrix e e).transpose * M.submatrix e e = 1
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hM, Matrix.submatrix_one_equiv]

private lemma orthogonal_closed (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsClosed (orthogonal ι : Set (SL ι)) := by
  change IsClosed {g : SL ι | g.val.transpose * g.val = 1}
  have hc : Continuous (fun g : SL ι => g.val) := continuous_subtype_val
  exact isClosed_eq (hc.matrix_transpose.mul hc) continuous_const

private lemma orthogonal_proper : ∃ g : SL (Triple 2), g ∉ orthogonal (Triple 2) := by
  let p : Triple 2 := ((0, 0), 0)
  let q : Triple 2 := ((0, 0), 1)
  have hpq : p ≠ q := by decide
  refine ⟨Matrix.SpecialLinearGroup.transvection hpq (1 : ℂ), ?_⟩
  intro hg
  change ((1 : Matrix (Triple 2) (Triple 2) ℂ) + Matrix.single p q 1).transpose *
    (1 + Matrix.single p q 1) = 1 at hg
  have e := congrArg (fun M : Matrix (Triple 2) (Triple 2) ℂ => M p q) hg
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.single, p, q] at e

lemma not_dense : ¬ Dense (adjacentGroup (orthogonal (Pair 2)) : Set (SL (Triple 2))) := by
  intro hd
  obtain ⟨g, hg⟩ := orthogonal_proper
  have h : Dense (orthogonal (Triple 2) : Set (SL (Triple 2))) := hd.mono (adjacent_le 2)
  have hmem := h g
  rw [(orthogonal_closed _).closure_eq] at hmem
  exact hg hmem

end OMA.S_mo_495775.Counterexample

namespace OMA.S_mo_495775.Counterexample

lemma no_normalized_irreducible :
    ¬ ∃ H : Subgroup (SL (Pair 2)),
      (∀ h ∈ H, ∃ A B : SL (Fin 2), h = tensorSL A B) ∧
        ActsIrreducibly H ∧ orthogonal (Pair 2) ≤ Subgroup.normalizer (H : Set _) := by
  rintro ⟨H, hsep, hirr, hnorm⟩
  have hinv : ∀ h ∈ H, ∀ x ∈ W, h.val.mulVec x ∈ W := by
    intro h hh x hx
    let g := unipSL 1
    have hconj : g * h * g⁻¹ ∈ H :=
      ((Subgroup.mem_normalizer_iff.mp (hnorm (unip_mem 1))) h).mp hh
    obtain ⟨A, D, had⟩ := hsep h hh
    obtain ⟨P, Q, hpq⟩ := hsep _ hconj
    have eq : U * Matrix.kronecker A.val D.val * Uneg = Matrix.kronecker P.val Q.val := by
      rw [had] at hpq
      have he := congrArg Subtype.val hpq
      change (unipSL 1).val * Matrix.kronecker A.val D.val * ((unipSL 1)⁻¹).val =
        Matrix.kronecker P.val Q.val at he
      simpa only [one_val, inv_one_val] using he
    rw [had]
    exact preserves_W A.val D.val P.val Q.val A.property eq x hx
  exact (hirr W hinv).elim W_ne_bot W_ne_top

end OMA.S_mo_495775.Counterexample

open OMA.S_mo_495775 OMA.S_mo_495775.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495775.main) := by
  intro h
  exact (h 2 (by decide) (orthogonal (Pair 2)) not_monomial).elim no_normalized_irreducible not_dense
