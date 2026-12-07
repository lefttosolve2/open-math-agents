import OMAStatements.S_mo_204339
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow Question 204339

The maximal proper submodule `N(λ)` of a Verma module `M(λ)` need not be stable under the linear
contraction map `φ̃_t : M(λ) → M(λ)` induced by the Cartan-decomposition scaling `φ_t ∈ GL(g)`.

We construct an explicit counterexample for the real simple Lie algebra `g = su(2, 1)` of dimension
`8`, with Cartan involution `θ(A) = J A J = -Aᴴ` (`J = diag(1, -1, 1)`), Cartan decomposition
`g = k ⊕ p` where `k ≅ s(u(2) ⊕ u(1))` and `dim_ℝ p = 4`, and equal-rank compact diagonal Cartan
subalgebra `h ⊆ k`. Under `g_ℂ ≅ sl_3(ℂ)` with the standard upper-triangular positive root system
and ordered negative root vectors `Y_0 = E_{1,0} ∈ p_ℂ`, `Y_1 = E_{2,1} ∈ p_ℂ` (both noncompact),
and `Y_2 = E_{2,0} = [Y_1, Y_0] ∈ k_ℂ` (compact), take the dominant integral weight `λ = ω_2`, for
which `M(ω_2) / N(ω_2) ≅ ℂ³` is the finite-dimensional dual standard representation with highest
weight vector `e_2`.

Since `Y_0 v_{ω_2}` is a singular vector in `N(ω_2)`, its descendant
`w = Y_1 Y_0 v_{ω_2} = (Y_0 Y_1 + Y_2) v_{ω_2}` lies in `N(ω_2)`. For `t = 2 ≠ 0`, the induced PBW
map `φ̃_2` multiplies `Y_0 Y_1 v_{ω_2}` by `2² = 4` (two noncompact roots) and fixes `Y_2 v_{ω_2}`
(one compact root), giving `φ̃_2(w) = 4 Y_0 Y_1 v_{ω_2} + Y_2 v_{ω_2} = 4 w - 3 Y_2 v_{ω_2}`, which
projects to `3 e_0 ≠ 0` in `M(ω_2) / N(ω_2)` and hence does not lie in `N(ω_2)`.
-/

namespace Mathoverflow204339

open Complex Matrix OMA.S_mo_204339
open scoped TensorProduct

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-! ### Section 1: The real simple Lie algebra `su(2, 1)` and its explicit `ℝ`-basis -/

noncomputable def jForm : Mat3 := Matrix.diagonal ![1, -1, 1]

lemma jForm_conjTranspose : jForm.conjTranspose = jForm := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [jForm, Matrix.conjTranspose_apply]

lemma jForm_mul_self : jForm * jForm = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [jForm]

/-- The real subspace `su(2, 1) = {A ∈ sl_3(ℂ) : Aᴴ J + J A = 0}` with `J = diag(1, -1, 1)`. -/
noncomputable def su21Sub : Submodule ℝ Mat3 where
  carrier := {A | A.trace = 0 ∧ A.conjTranspose * jForm + jForm * A = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hAt, hAJ⟩ ⟨hBt, hBJ⟩
    refine ⟨by simp [hAt, hBt], ?_⟩
    rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm, hAJ, hBJ, add_zero]
  smul_mem' := by
    rintro (r : ℝ) A ⟨hAt, hAJ⟩
    refine ⟨by simp [hAt], ?_⟩
    have hr : star (r : ℂ) = (r : ℂ) := by simp
    change ((r : ℂ) • A).conjTranspose * jForm + jForm * ((r : ℂ) • A) = 0
    rw [conjTranspose_smul, hr, smul_mul_assoc, mul_smul_comm, ← smul_add, hAJ, smul_zero]

lemma su21_comm_mem {A B : Mat3} (hAm : A ∈ su21Sub) (hBm : B ∈ su21Sub) :
    A * B - B * A ∈ su21Sub := by
  have hA : A.conjTranspose * jForm = -(jForm * A) := eq_neg_of_add_eq_zero_left hAm.2
  have hB : B.conjTranspose * jForm = -(jForm * B) := eq_neg_of_add_eq_zero_left hBm.2
  refine ⟨by simp [Matrix.trace_mul_comm A B], ?_⟩
  simp only [conjTranspose_sub, conjTranspose_mul, sub_mul, mul_sub,
    Matrix.mul_assoc, hA, hB, mul_neg, neg_sub_neg]
  have h1 : B.conjTranspose * (jForm * A) = -(jForm * (B * A)) := by
    rw [← Matrix.mul_assoc, hB, neg_mul, Matrix.mul_assoc]
  have h2 : A.conjTranspose * (jForm * B) = -(jForm * (A * B)) := by
    rw [← Matrix.mul_assoc, hA, neg_mul, Matrix.mul_assoc]
  rw [h1, h2]
  abel

noncomputable abbrev G := su21Sub

noncomputable instance : LieRing G where
  bracket x y := ⟨x.1 * y.1 - y.1 * x.1, su21_comm_mem x.2 y.2⟩
  add_lie x y z := Subtype.ext <| by simp only [Submodule.coe_add, add_mul, mul_add]; abel
  lie_add x y z := Subtype.ext <| by simp only [Submodule.coe_add, add_mul, mul_add]; abel
  lie_self x := Subtype.ext <| sub_self _
  leibniz_lie x y z := Subtype.ext <| by
    change x.1 * (y.1 * z.1 - z.1 * y.1) - (y.1 * z.1 - z.1 * y.1) * x.1 =
      (x.1 * y.1 - y.1 * x.1) * z.1 - z.1 * (x.1 * y.1 - y.1 * x.1) +
        (y.1 * (x.1 * z.1 - z.1 * x.1) - (x.1 * z.1 - z.1 * x.1) * y.1)
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    abel

noncomputable instance : LieAlgebra ℝ G where
  lie_smul r x y := Subtype.ext <| by
    change x.1 * ((r : ℂ) • y.1) - ((r : ℂ) • y.1) * x.1 = (r : ℂ) • (x.1 * y.1 - y.1 * x.1)
    simp [smul_sub]

/-- Explicit 8-element `ℝ`-basis of `su(2, 1)`: `0, 1` span `h`, `0..3` span `k`, `4..7` `p`. -/
noncomputable def bMat : Fin 8 → Mat3
  | 0 => Matrix.diagonal ![I, -I, 0]
  | 1 => Matrix.diagonal ![I, I, -2 * I]
  | 2 => Matrix.single 0 2 1 - Matrix.single 2 0 1
  | 3 => I • (Matrix.single 0 2 1 + Matrix.single 2 0 1)
  | 4 => Matrix.single 0 1 1 + Matrix.single 1 0 1
  | 5 => I • (Matrix.single 0 1 1 - Matrix.single 1 0 1)
  | 6 => Matrix.single 1 2 1 + Matrix.single 2 1 1
  | 7 => I • (Matrix.single 1 2 1 - Matrix.single 2 1 1)

lemma bMat_mem (i : Fin 8) : bMat i ∈ su21Sub := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;>
      (simp [bMat, Matrix.trace, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq]; try ring)
  · ext r s
    have hs2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofReal 2
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      (simp [bMat, jForm, Fin.isValue, Fin.reduceEq]; try (rw [hs2]); try ring)

noncomputable def bVec (i : Fin 8) : G := ⟨bMat i, bMat_mem i⟩

noncomputable def coordFun (x : G) : Fin 8 → ℝ
  | 0 => ((x.1 0 0).im - (x.1 1 1).im) / 2
  | 1 => -(x.1 2 2).im / 2
  | 2 => (x.1 0 2).re
  | 3 => (x.1 0 2).im
  | 4 => (x.1 0 1).re
  | 5 => (x.1 0 1).im
  | 6 => (x.1 1 2).re
  | 7 => (x.1 1 2).im

lemma su21_entry_rel (x : G) (r s : Fin 3) :
    (starRingEnd ℂ) (x.1 s r) * jForm s s + jForm r r * x.1 r s = 0 := by
  have h := congr_fun (congr_fun x.2.2 r) s
  simpa [jForm, Matrix.conjTranspose_apply] using h

lemma sum_coord_bVec (x : G) : ∑ i : Fin 8, coordFun x i • bVec i = x := by
  apply Subtype.ext
  have htr : x.1 0 0 + x.1 1 1 + x.1 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using x.2.1
  have htr_im : (x.1 0 0).im + (x.1 1 1).im + (x.1 2 2).im = 0 := by
    have := congr_arg Complex.im htr
    simpa using this
  have h00 := congr_arg Complex.re (su21_entry_rel x 0 0)
  have h11 := congr_arg Complex.re (su21_entry_rel x 1 1)
  have h22 := congr_arg Complex.re (su21_entry_rel x 2 2)
  have h20r := congr_arg Complex.re (su21_entry_rel x 2 0)
  have h20i := congr_arg Complex.im (su21_entry_rel x 2 0)
  have h10r := congr_arg Complex.re (su21_entry_rel x 1 0)
  have h10i := congr_arg Complex.im (su21_entry_rel x 1 0)
  have h21r := congr_arg Complex.re (su21_entry_rel x 2 1)
  have h21i := congr_arg Complex.im (su21_entry_rel x 2 1)
  simp only [jForm, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, one_mul, mul_neg, neg_mul, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.zero_re,
    Complex.zero_im] at h00 h11 h22 h20r h20i h10r h10i h21r h21i
  ext r s
  change (∑ i : Fin 8, (coordFun x i : ℂ) • bMat i) r s = x.1 r s
  simp only [Fin.sum_univ_eight, Matrix.add_apply, Matrix.smul_apply, coordFun, bMat]
  apply Complex.ext <;>
    (fin_cases r <;> fin_cases s <;>
      simp [Complex.mul_re, Complex.mul_im] <;> linarith)

lemma coord_sum (c : Fin 8 → ℝ) (j : Fin 8) :
    coordFun (∑ i : Fin 8, c i • bVec i) j = c j := by
  have hval : (∑ i : Fin 8, c i • bVec i).1 = ∑ i : Fin 8, (c i : ℂ) • bMat i := by
    ext r s
    change (∑ i : Fin 8, c i • bMat i) r s = _
    simp [Fin.sum_univ_eight]
  fin_cases j <;>
    (dsimp only [coordFun]; rw [hval]; simp [Fin.sum_univ_eight, bMat]; try ring)

noncomputable def gEquiv : G ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := coordFun
  invFun c := ∑ i : Fin 8, c i • bVec i
  left_inv := sum_coord_bVec
  right_inv c := funext (coord_sum c)
  map_add' x y := by
    ext j
    fin_cases j <;> simp [coordFun] <;> ring
  map_smul' r x := by
    ext j
    fin_cases j <;>
      (change coordFun ⟨(r : ℂ) • x.1, _⟩ _ = r * coordFun x _
       simp [coordFun]
       try ring)

noncomputable def gBasis : Module.Basis (Fin 8) ℝ G := Module.Basis.ofEquivFun gEquiv

lemma gBasis_apply (i : Fin 8) : gBasis i = bVec i := by
  simp [gBasis, gEquiv, Pi.single_apply]

lemma gBasis_repr (x : G) (i : Fin 8) : gBasis.repr x i = coordFun x i := rfl

instance : Module.Finite ℝ G := Module.Finite.of_basis gBasis

instance : Nontrivial G := ⟨⟨bVec 0, 0, fun h => by
  have := congr_arg (fun z => coordFun z 0) h
  have h0 : coordFun (bVec 0) 0 = 1 := by simp [coordFun, bVec, bMat]
  have h1 : coordFun 0 0 = 0 := by simp [coordFun]
  linarith⟩⟩

lemma lie_val (x y : G) : (⁅x, y⁆ : G).1 = x.1 * y.1 - y.1 * x.1 := rfl

lemma bVec_lie_check (i j : Fin 8) (z : G)
    (h : ∀ r s : Fin 3, (bMat i * bMat j - bMat j * bMat i) r s = z.1 r s) :
    ⁅bVec i, bVec j⁆ = z :=
  Subtype.ext (Matrix.ext h)

lemma lie_b0 (i : Fin 8) :
    ⁅bVec 0, bVec i⁆ =
      match i with
      | 0 => 0
      | 1 => 0
      | 2 => bVec 3
      | 3 => -bVec 2
      | 4 => (2 : ℝ) • bVec 5
      | 5 => (-2 : ℝ) • bVec 4
      | 6 => -bVec 7
      | 7 => bVec 6 := by
  fin_cases i <;>
    refine bVec_lie_check 0 _ _ (fun r s => by
      fin_cases r <;> fin_cases s <;>
        (simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]; try ring))

lemma lie_b1 (i : Fin 8) :
    ⁅bVec 1, bVec i⁆ =
      match i with
      | 0 => 0
      | 1 => 0
      | 2 => (3 : ℝ) • bVec 3
      | 3 => (-3 : ℝ) • bVec 2
      | 4 => 0
      | 5 => 0
      | 6 => (3 : ℝ) • bVec 7
      | 7 => (-3 : ℝ) • bVec 6 := by
  fin_cases i <;>
    refine bVec_lie_check 1 _ _ (fun r s => by
      fin_cases r <;> fin_cases s <;>
        (simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]
         try (ring_nf; try simp [Complex.I_sq]; try ring)))

/-! ### Section 2: Simplicity and semisimplicity of `su(2, 1)` -/

lemma ideal_eq_top_of_b4 (I : LieIdeal ℝ G) (h4 : bVec 4 ∈ I) : I = ⊤ := by
  have hmem : ∀ x : G, ∀ y ∈ I, ⁅x, y⁆ ∈ I := fun x _ hy => I.lie_mem hy
  have h5 : bVec 5 ∈ I := by
    have : ⁅bVec 0, bVec 4⁆ = (2 : ℝ) • bVec 5 := lie_b0 4
    simpa [this] using I.smul_mem (1 / 2 : ℝ) (hmem (bVec 0) _ h4)
  have h0 : bVec 0 ∈ I := by
    have : ⁅bVec 4, bVec 5⁆ = (-2 : ℝ) • bVec 0 :=
      bVec_lie_check 4 5 _ fun r s => by
        fin_cases r <;> fin_cases s <;>
          (simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
    have hm := I.smul_mem (-1 / 2 : ℝ) (hmem (bVec 4) _ h5)
    rw [this, smul_smul] at hm
    norm_num at hm
    exact hm
  have h2 : bVec 2 ∈ I := by
    have : ⁅bVec 6, bVec 4⁆ = -bVec 2 :=
      bVec_lie_check 6 4 _ fun r s => by
        fin_cases r <;> fin_cases s <;>
          simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]
    simpa [this] using I.neg_mem (hmem (bVec 6) _ h4)
  have h3 : bVec 3 ∈ I := by simpa [lie_b0 2] using hmem (bVec 0) _ h2
  have h6 : bVec 6 ∈ I := by
    have : ⁅bVec 4, bVec 2⁆ = bVec 6 :=
      bVec_lie_check 4 2 _ fun r s => by
        fin_cases r <;> fin_cases s <;>
          simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]
    simpa [this] using hmem (bVec 4) _ h2
  have h7 : bVec 7 ∈ I := by
    have : ⁅bVec 0, bVec 6⁆ = -bVec 7 := lie_b0 6
    simpa [this] using I.neg_mem (hmem (bVec 0) _ h6)
  have h1 : bVec 1 ∈ I := by
    have : ⁅bVec 6, bVec 7⁆ = bVec 0 - bVec 1 :=
      bVec_lie_check 6 7 _ fun r s => by
        fin_cases r <;> fin_cases s <;>
          (simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
    have h01 : bVec 0 - bVec 1 ∈ I := by simpa [this] using hmem (bVec 6) _ h7
    simpa using I.sub_mem h0 h01
  rw [eq_top_iff]
  intro x _
  rw [← sum_coord_bVec x]
  refine I.sum_mem fun i _ => I.smul_mem _ ?_
  fin_cases i <;> assumption

lemma isSimple_G : LieAlgebra.IsSimple ℝ G where
  non_abelian h := by
    have h0 : ⁅bVec 0, bVec 2⁆ = 0 := @LieModule.IsTrivial.trivial G G _ _ h (bVec 0) (bVec 2)
    rw [lie_b0 2] at h0
    have := congr_arg (fun z => coordFun z 3) h0
    have ha : coordFun (bVec 3) 3 = 1 := by simp [coordFun, bVec, bMat]
    have hb : coordFun 0 3 = 0 := by simp [coordFun]
    linarith
  eq_bot_or_eq_top I := by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · refine Or.inr (ideal_eq_top_of_b4 I ?_)
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall
        apply hbot
        rw [eq_bot_iff]
        intro x hx
        by_contra hne
        exact hall ⟨x, hx, hne⟩
      have hmem : ∀ z : G, ∀ y ∈ I, ⁅z, y⁆ ∈ I := fun z _ hy => I.lie_mem hy
      set c := coordFun x
      have hxsum : x = ∑ i : Fin 8, c i • bVec i := (sum_coord_bVec x).symm
      have ad0 : ∀ d : Fin 8 → ℝ,
          ⁅bVec 0, ∑ i : Fin 8, d i • bVec i⁆ =
            (-d 3) • bVec 2 + d 2 • bVec 3 + (-2 * d 5) • bVec 4 + (2 * d 4) • bVec 5 +
              d 7 • bVec 6 + (-d 6) • bVec 7 := by
        intro d
        simp only [Fin.sum_univ_eight, lie_add, lie_smul, lie_b0, smul_zero, smul_neg,
          smul_smul, add_zero, zero_add]
        module
      have ad1 : ∀ d : Fin 8 → ℝ,
          ⁅bVec 1, ∑ i : Fin 8, d i • bVec i⁆ =
            (-3 * d 3) • bVec 2 + (3 * d 2) • bVec 3 +
              (-3 * d 7) • bVec 6 + (3 * d 6) • bVec 7 := by
        intro d
        simp only [Fin.sum_univ_eight, lie_add, lie_smul, lie_b1, smul_zero,
          smul_smul, add_zero, zero_add]
        module
      have plane45 : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 → a • bVec 4 + b • bVec 5 ∈ I → bVec 4 ∈ I := by
        intro a b hab hv
        have hw : (-b) • bVec 4 + a • bVec 5 ∈ I := by
          have := I.smul_mem (1 / 2 : ℝ) (hmem (bVec 0) _ hv)
          have heq : (1 / 2 : ℝ) • ⁅bVec 0, a • bVec 4 + b • bVec 5⁆ =
              (-b) • bVec 4 + a • bVec 5 := by
            simp only [lie_add, lie_smul, lie_b0, smul_smul, smul_add]
            module
          rwa [heq] at this
        have hcomb := I.smul_mem (a ^ 2 + b ^ 2)⁻¹
          (I.add_mem (I.smul_mem a hv) (I.smul_mem (-b) hw))
        have heq : (a ^ 2 + b ^ 2)⁻¹ •
            (a • (a • bVec 4 + b • bVec 5) + (-b) • ((-b) • bVec 4 + a • bVec 5)) = bVec 4 := by
          have : a • (a • bVec 4 + b • bVec 5) + (-b) • ((-b) • bVec 4 + a • bVec 5) =
              (a ^ 2 + b ^ 2) • bVec 4 := by module
          rw [this, smul_smul, inv_mul_cancel₀ hab, one_smul]
        rwa [heq] at hcomb
      have plane23 : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 → a • bVec 2 + b • bVec 3 ∈ I → bVec 4 ∈ I := by
        intro a b hab hv
        have hw : (-b) • bVec 2 + a • bVec 3 ∈ I := by
          have := hmem (bVec 0) _ hv
          have heq : ⁅bVec 0, a • bVec 2 + b • bVec 3⁆ = (-b) • bVec 2 + a • bVec 3 := by
            simp only [lie_add, lie_smul, lie_b0, smul_neg]; module
          rwa [heq] at this
        have h2 : bVec 2 ∈ I := by
          have hcomb := I.smul_mem (a ^ 2 + b ^ 2)⁻¹
            (I.add_mem (I.smul_mem a hv) (I.smul_mem (-b) hw))
          have heq : (a ^ 2 + b ^ 2)⁻¹ •
              (a • (a • bVec 2 + b • bVec 3) + (-b) • ((-b) • bVec 2 + a • bVec 3)) = bVec 2 := by
            have : a • (a • bVec 2 + b • bVec 3) + (-b) • ((-b) • bVec 2 + a • bVec 3) =
                (a ^ 2 + b ^ 2) • bVec 2 := by module
            rw [this, smul_smul, inv_mul_cancel₀ hab, one_smul]
          rwa [heq] at hcomb
        have : ⁅bVec 6, bVec 2⁆ = -bVec 4 := by
          apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
            (change (bMat 6 * bMat 2 - bMat 2 * bMat 6) _ _ = _
             simp [bVec, bMat, Matrix.mul_apply, Matrix.single_apply])
        simpa [this] using I.neg_mem (hmem (bVec 6) _ h2)
      by_cases h45 : c 4 ≠ 0 ∨ c 5 ≠ 0
      · have hpos : 0 < c 4 ^ 2 + c 5 ^ 2 := by
          rcases h45 with h | h <;>
            nlinarith [sq_pos_of_ne_zero h, sq_nonneg (c 4), sq_nonneg (c 5)]
        have hy1 : ⁅bVec 1, x⁆ ∈ I := hmem (bVec 1) _ hxI
        have hy2 : ⁅bVec 1, ⁅bVec 1, x⁆⁆ ∈ I := hmem (bVec 1) _ hy1
        have hz : ⁅bVec 1, ⁅bVec 1, x⁆⁆ + (9 : ℝ) • x ∈ I :=
          I.add_mem hy2 (I.smul_mem 9 hxI)
        have hzeq : ⁅bVec 1, ⁅bVec 1, x⁆⁆ + (9 : ℝ) • x =
            (9 * c 0) • bVec 0 + (9 * c 1) • bVec 1 +
              (9 * c 4) • bVec 4 + (9 * c 5) • bVec 5 := by
          conv_lhs => rw [hxsum, ad1 c]
          simp only [Fin.sum_univ_eight, lie_add, lie_smul, lie_b1, smul_smul]
          module
        rw [hzeq] at hz
        have hu := I.smul_mem (-1 / 36 : ℝ) (hmem (bVec 0) _ (hmem (bVec 0) _ hz))
        have hueq : (-1 / 36 : ℝ) • ⁅bVec 0, ⁅bVec 0,
            (9 * c 0) • bVec 0 + (9 * c 1) • bVec 1 +
              (9 * c 4) • bVec 4 + (9 * c 5) • bVec 5⁆⁆ =
            c 4 • bVec 4 + c 5 • bVec 5 := by
          simp only [lie_add, lie_smul, lie_b0 0, lie_b0 1, lie_b0 4, lie_b0 5,
            smul_zero, smul_smul, smul_add, add_zero, zero_add]
          module
        rw [hueq] at hu
        exact plane45 (c 4) (c 5) (ne_of_gt hpos) hu
      · have hc4 : c 4 = 0 := not_or.mp h45 |>.1 |> not_not.mp
        have hc5 : c 5 = 0 := not_or.mp h45 |>.2 |> not_not.mp
        by_cases h23 : c 2 ≠ 0 ∨ c 3 ≠ 0
        · have hpos : 0 < c 2 ^ 2 + c 3 ^ 2 := by
            rcases h23 with h | h <;>
              nlinarith [sq_pos_of_ne_zero h, sq_nonneg (c 2), sq_nonneg (c 3)]
          have hy := hmem (bVec 1) _ hxI
          have hz := I.add_mem (hmem (bVec 0) _ hy) (I.smul_mem (1 / 3 : ℝ) (hmem (bVec 1) _ hy))
          have hzeq : ⁅bVec 0, ⁅bVec 1, x⁆⁆ + (1 / 3 : ℝ) • ⁅bVec 1, ⁅bVec 1, x⁆⁆ =
              (-6 * c 2) • bVec 2 + (-6 * c 3) • bVec 3 := by
            have hy1 : ⁅bVec 1, x⁆ = (-3 * c 3) • bVec 2 + (3 * c 2) • bVec 3 +
                (-3 * c 7) • bVec 6 + (3 * c 6) • bVec 7 := by rw [hxsum, ad1 c]
            rw [hy1]
            simp only [lie_add, lie_smul, lie_b0 2, lie_b0 3, lie_b0 6, lie_b0 7,
              lie_b1 2, lie_b1 3, lie_b1 6, lie_b1 7, smul_neg, smul_smul, smul_add]
            module
          rw [hzeq] at hz
          have hu := I.smul_mem (-1 / 6 : ℝ) hz
          have hueq : (-1 / 6 : ℝ) • ((-6 * c 2) • bVec 2 + (-6 * c 3) • bVec 3) =
              c 2 • bVec 2 + c 3 • bVec 3 := by module
          rw [hueq] at hu
          exact plane23 (c 2) (c 3) (ne_of_gt hpos) hu
        · have hc2 : c 2 = 0 := not_or.mp h23 |>.1 |> not_not.mp
          have hc3 : c 3 = 0 := not_or.mp h23 |>.2 |> not_not.mp
          by_cases h67 : c 6 ≠ 0 ∨ c 7 ≠ 0
          · have hpos : 0 < c 6 ^ 2 + c 7 ^ 2 := by
              rcases h67 with h | h <;>
                nlinarith [sq_pos_of_ne_zero h, sq_nonneg (c 6), sq_nonneg (c 7)]
            have hu := hmem (bVec 4) _ (hmem (bVec 1) _ hxI)
            have h46 : ⁅bVec 4, bVec 6⁆ = bVec 2 := bVec_lie_check 4 6 _ fun r s => by
              fin_cases r <;> fin_cases s <;>
                simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]
            have h47 : ⁅bVec 4, bVec 7⁆ = bVec 3 := bVec_lie_check 4 7 _ fun r s => by
              fin_cases r <;> fin_cases s <;>
                simp [bVec, bMat, Matrix.mul_apply, Fin.sum_univ_three]
            have hueq : ⁅bVec 4, ⁅bVec 1, x⁆⁆ =
                (-3 * c 7) • bVec 2 + (3 * c 6) • bVec 3 := by
              rw [hxsum, ad1 c, hc2, hc3]
              simp only [mul_zero, zero_smul, add_zero, zero_add, lie_add, lie_smul,
                h46, h47]
            rw [hueq] at hu
            exact plane23 (-3 * c 7) (3 * c 6) (by nlinarith) hu
          · have hc6 : c 6 = 0 := not_or.mp h67 |>.1 |> not_not.mp
            have hc7 : c 7 = 0 := not_or.mp h67 |>.2 |> not_not.mp
            have hx01 : x = c 0 • bVec 0 + c 1 • bVec 1 := by
              rw [hxsum]
              simp [Fin.sum_univ_eight, hc2, hc3, hc4, hc5, hc6, hc7]
            by_cases hc0 : c 0 ≠ 0
            · have hv : ⁅bVec 4, x⁆ ∈ I := hmem (bVec 4) _ hxI
              have hveq : ⁅bVec 4, x⁆ = (-2 * c 0) • bVec 5 := by
                rw [hx01, lie_add, lie_smul, lie_smul, ← lie_skew (bVec 4) (bVec 0),
                  ← lie_skew (bVec 4) (bVec 1), lie_b0 4, lie_b1 4]
                module
              rw [hveq] at hv
              have h5 : bVec 5 ∈ I := by
                have hm := I.smul_mem (-2 * c 0)⁻¹ hv
                rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc0), one_smul] at hm
                exact hm
              have h05 : ⁅bVec 0, bVec 5⁆ = (-2 : ℝ) • bVec 4 := lie_b0 5
              have hm := I.smul_mem (-1 / 2 : ℝ) (hmem (bVec 0) _ h5)
              rw [h05, smul_smul] at hm; norm_num at hm; exact hm
            · push Not at hc0
              have hc1 : c 1 ≠ 0 := fun hc1 => hx0 (by simp [hx01, hc0, hc1])
              have hv : ⁅bVec 2, x⁆ ∈ I := hmem (bVec 2) _ hxI
              have hveq : ⁅bVec 2, x⁆ = (-3 * c 1) • bVec 3 := by
                rw [hx01, hc0, zero_smul, zero_add, lie_smul, ← lie_skew (bVec 2) (bVec 1),
                  lie_b1 2]
                module
              rw [hveq] at hv
              have h3 : bVec 3 ∈ I := by
                have hm := I.smul_mem (-3 * c 1)⁻¹ hv
                rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc1), one_smul] at hm
                exact hm
              exact plane23 0 1 (by norm_num) (by simpa using h3)

instance : LieAlgebra.IsSemisimple ℝ G := by
  have hatoms : {I : LieIdeal ℝ G | IsAtom I} = {⊤} := by
    ext I
    change IsAtom I ↔ I = ⊤
    constructor
    · intro hI
      exact (isSimple_G.eq_bot_or_eq_top I).resolve_left hI.1
    · rintro rfl
      refine ⟨top_ne_bot, fun J hJ => (isSimple_G.eq_bot_or_eq_top J).resolve_right hJ.ne⟩
  refine ⟨by rw [hatoms, sSup_singleton], by rw [hatoms]; exact sSupIndep_singleton ⊤,
    fun I hI hab => ?_⟩
  rw [show I = ⊤ from Set.mem_singleton_iff.mp (hatoms ▸ hI)] at hab
  refine isSimple_G.non_abelian ⟨fun x y => ?_⟩
  have := @LieModule.IsTrivial.trivial (⊤ : LieIdeal ℝ G) (⊤ : LieIdeal ℝ G) _ _ hab
    ⟨x, trivial⟩ ⟨y, trivial⟩
  exact congr_arg Subtype.val this

/-! ### Section 3: Cartan decomposition `su(2, 1) = k ⊕ p` and contraction `φ_2` -/

noncomputable def thetaFun (x : G) : G :=
  ⟨jForm * x.1 * jForm, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, jForm_mul_self, Matrix.one_mul]
      exact x.2.1
    · have hA : x.1.conjTranspose * jForm = -(jForm * x.1) := eq_neg_of_add_eq_zero_left x.2.2
      have h1 : (jForm * x.1 * jForm).conjTranspose * jForm = -(jForm * (jForm * x.1 * jForm)) := by
        rw [conjTranspose_mul, conjTranspose_mul, jForm_conjTranspose]
        calc jForm * (x.1.conjTranspose * jForm) * jForm
            = jForm * -(jForm * x.1) * jForm := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc x.1.conjTranspose jForm jForm,
                show x.1.conjTranspose * jForm = -(jForm * x.1) from hA]
          _ = -(jForm * (jForm * x.1 * jForm)) := by
              simp only [mul_neg, neg_mul, Matrix.mul_assoc]
      rw [h1, neg_add_cancel]⟩

noncomputable def thetaEquiv : G ≃ₗ⁅ℝ⁆ G where
  toFun := thetaFun
  invFun := thetaFun
  left_inv x := Subtype.ext <| by
    simp only [thetaFun]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jForm_mul_self, Matrix.one_mul, Matrix.mul_assoc,
      jForm_mul_self, Matrix.mul_one]
  right_inv x := Subtype.ext <| by
    simp only [thetaFun]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jForm_mul_self, Matrix.one_mul, Matrix.mul_assoc,
      jForm_mul_self, Matrix.mul_one]
  map_add' x y := Subtype.ext <| by simp [thetaFun, mul_add, add_mul]
  map_smul' r x := Subtype.ext <| by
    change jForm * ((r : ℂ) • x.1) * jForm = (r : ℂ) • (jForm * x.1 * jForm)
    simp
  map_lie' {x y} := Subtype.ext <| by
    simp only [thetaFun, lie_val, mul_sub, sub_mul, Matrix.mul_assoc]
    have h1 : jForm * (x.1 * (jForm * (jForm * (y.1 * jForm)))) =
        jForm * (x.1 * (y.1 * jForm)) := by
      rw [← Matrix.mul_assoc jForm jForm, jForm_mul_self, Matrix.one_mul]
    have h2 : jForm * (y.1 * (jForm * (jForm * (x.1 * jForm)))) =
        jForm * (y.1 * (x.1 * jForm)) := by
      rw [← Matrix.mul_assoc jForm jForm, jForm_mul_self, Matrix.one_mul]
    rw [h1, h2]

noncomputable def kSub : LieSubalgebra ℝ G where
  carrier := {x | thetaEquiv x = x}
  zero_mem' := map_zero thetaEquiv
  add_mem' {x y} hx hy := by
    change thetaEquiv (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' r x hx := by
    change thetaEquiv (r • x) = r • x
    rw [map_smul, hx]
  lie_mem' {x y} hx hy := by
    change thetaEquiv ⁅x, y⁆ = ⁅x, y⁆
    rw [thetaEquiv.map_lie, hx, hy]

noncomputable def pSub : Submodule ℝ G where
  carrier := {x | thetaEquiv x = -x}
  zero_mem' := by change thetaEquiv 0 = -0; simp
  add_mem' {x y} hx hy := by
    change thetaEquiv (x + y) = -(x + y)
    rw [map_add, hx, hy]; abel
  smul_mem' r x hx := by
    change thetaEquiv (r • x) = -(r • x)
    rw [map_smul, hx, smul_neg]

lemma theta_bVec (i : Fin 8) :
    thetaEquiv (bVec i) = if i.1 < 4 then bVec i else -bVec i := by
  apply Subtype.ext; ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    (change (jForm * bMat _ * jForm) _ _ = _
     simp [bVec, bMat, jForm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply])

lemma isCompl_kp : IsCompl kSub.toSubmodule pSub := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨hxk, hxp⟩
    change thetaEquiv x = x at hxk
    change thetaEquiv x = -x at hxp
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hxk.symm.trans hxp)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [eq_top_iff]
    intro x _
    have hinv : ∀ z : G, thetaEquiv (thetaEquiv z) = z := thetaEquiv.left_inv
    have hk : (1 / 2 : ℝ) • (x + thetaEquiv x) ∈ kSub.toSubmodule := by
      change thetaEquiv ((1 / 2 : ℝ) • (x + thetaEquiv x)) = _
      rw [map_smul, map_add, hinv, add_comm]
    have hp : (1 / 2 : ℝ) • (x - thetaEquiv x) ∈ pSub := by
      change thetaEquiv ((1 / 2 : ℝ) • (x - thetaEquiv x)) = _
      rw [map_smul, map_sub, hinv]; module
    have hsum : (1 / 2 : ℝ) • (x + thetaEquiv x) + (1 / 2 : ℝ) • (x - thetaEquiv x) = x := by
      module
    rw [← hsum]
    exact Submodule.add_mem_sup hk hp

/-- Exact formula for the Killing form of `su(2, 1)`: `B(z, θ z) = -6 ∑_{r, s} ‖z_{r, s}‖²`. -/
lemma neg_killingForm_theta (z : G) :
    -killingForm ℝ G z (thetaEquiv z) =
      6 * ∑ r : Fin 3, ∑ s : Fin 3, Complex.normSq (z.1 r s) := by
  have htheta : (thetaEquiv z).1 = -z.1.conjTranspose := by
    have hA : jForm * z.1 = -(z.1.conjTranspose * jForm) :=
      eq_neg_of_add_eq_zero_right z.2.2
    change jForm * z.1 * jForm = -z.1.conjTranspose
    rw [hA, neg_mul, Matrix.mul_assoc, jForm_mul_self, Matrix.mul_one]
  have htr : z.1 0 0 + z.1 1 1 + z.1 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using z.2.1
  have htr_im : (z.1 0 0).im + (z.1 1 1).im + (z.1 2 2).im = 0 := by
    simpa using congr_arg Complex.im htr
  have h00 := congr_arg Complex.re (su21_entry_rel z 0 0)
  have h11 := congr_arg Complex.re (su21_entry_rel z 1 1)
  have h22 := congr_arg Complex.re (su21_entry_rel z 2 2)
  have h20r := congr_arg Complex.re (su21_entry_rel z 2 0)
  have h20i := congr_arg Complex.im (su21_entry_rel z 2 0)
  have h10r := congr_arg Complex.re (su21_entry_rel z 1 0)
  have h10i := congr_arg Complex.im (su21_entry_rel z 1 0)
  have h21r := congr_arg Complex.re (su21_entry_rel z 2 1)
  have h21i := congr_arg Complex.im (su21_entry_rel z 2 1)
  simp only [jForm, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, one_mul, mul_neg, neg_mul, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.zero_re,
    Complex.zero_im] at h00 h11 h22 h20r h20i h10r h10i h21r h21i
  have hr00 : (z.1 0 0).re = 0 := by linarith
  have hr11 : (z.1 1 1).re = 0 := by linarith
  have hr22 : (z.1 2 2).re = 0 := by linarith
  have hi00 : (z.1 0 0).im = -(z.1 1 1).im - (z.1 2 2).im := by linarith
  have hr20 : (z.1 2 0).re = -(z.1 0 2).re := by linarith
  have hi20 : (z.1 2 0).im = (z.1 0 2).im := by linarith
  have hr10 : (z.1 1 0).re = (z.1 0 1).re := by linarith
  have hi10 : (z.1 1 0).im = -(z.1 0 1).im := by linarith
  have hr21 : (z.1 2 1).re = (z.1 1 2).re := by linarith
  have hi21 : (z.1 2 1).im = -(z.1 1 2).im := by linarith
  change -LinearMap.trace ℝ G
    (LieAlgebra.ad ℝ G z ∘ₗ LieAlgebra.ad ℝ G (thetaEquiv z)) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ gBasis, Matrix.trace]
  simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, gBasis_apply, gBasis_repr,
    LinearMap.comp_apply, LieAlgebra.ad_apply, Fin.sum_univ_eight, coordFun, lie_val, htheta,
    bVec, bMat, Fin.sum_univ_three, Complex.normSq_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.isValue, Fin.reduceEq,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.single_apply, and_self, and_false, false_and, if_true, if_false, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add, sub_zero, zero_sub, neg_zero, hr00, hr11, hr22, hi00, hr20, hi20, hr10,
    hi10, hr21, hi21]
  ring

lemma isCartanDecomp_kp : IsCartanDecomposition kSub pSub := by
  refine ⟨isCompl_kp, thetaEquiv, fun x hx => hx, fun y hy => hy, fun z hz => ?_⟩
  rw [neg_killingForm_theta]
  have hne : ∃ r s : Fin 3, z.1 r s ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (Subtype.ext (Matrix.ext hall))
  obtain ⟨r, s, hrs⟩ := hne
  have hpos : 0 < Complex.normSq (z.1 r s) := Complex.normSq_pos.mpr hrs
  refine mul_pos (by norm_num) (lt_of_lt_of_le hpos ?_)
  have h1 : Complex.normSq (z.1 r s) ≤ ∑ b : Fin 3, Complex.normSq (z.1 r b) :=
    Finset.single_le_sum (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
  exact h1.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ r))

noncomputable def phi2 : G ≃ₗ[ℝ] G where
  toFun x := (3 / 2 : ℝ) • x - (1 / 2 : ℝ) • thetaEquiv x
  invFun x := (3 / 4 : ℝ) • x + (1 / 4 : ℝ) • thetaEquiv x
  left_inv x := by
    have hinv : thetaEquiv (thetaEquiv x) = x := thetaEquiv.left_inv x
    simp only [map_sub, map_smul, hinv]
    module
  right_inv x := by
    have hinv : thetaEquiv (thetaEquiv x) = x := thetaEquiv.left_inv x
    simp only [map_add, map_smul, hinv]
    module
  map_add' x y := by simp only [map_add]; module
  map_smul' r x := by simp only [map_smul, RingHom.id_apply]; module

lemma isContraction_phi2 : IsContractionMap kSub pSub 2 phi2 := by
  intro x hx y hy
  change (3 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • thetaEquiv (x + y) = x + (2 : ℝ) • y
  have hxk : thetaEquiv x = x := hx
  have hyp : thetaEquiv y = -y := hy
  rw [map_add, hxk, hyp]
  module

/-! ### Section 4: Equal-rank compact Cartan subalgebra `h ⊆ k ⊆ su(2, 1)` -/

lemma bVec0_mem_k : bVec 0 ∈ kSub := by
  change thetaEquiv (bVec 0) = bVec 0
  simp [theta_bVec]

lemma bVec1_mem_k : bVec 1 ∈ kSub := by
  change thetaEquiv (bVec 1) = bVec 1
  simp [theta_bVec]

noncomputable def h0k : kSub := ⟨bVec 0, bVec0_mem_k⟩
noncomputable def h1k : kSub := ⟨bVec 1, bVec1_mem_k⟩

def MatIsDiag (A : Mat3) : Prop := ∀ r s : Fin 3, r ≠ s → A r s = 0

lemma matIsDiag_eq {A : Mat3} (h : MatIsDiag A) : A = Matrix.diagonal (Matrix.diag A) := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [Matrix.diagonal_apply_ne _ hrs, h r s hrs]

noncomputable def hInG : LieSubalgebra ℝ G where
  carrier := {x | MatIsDiag x.1}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {x y} hx hy r s hrs := by
    change x.1 r s + y.1 r s = 0; rw [hx r s hrs, hy r s hrs, add_zero]
  smul_mem' c x hx r s hrs := by
    change ((c : ℂ) • x.1) r s = 0; simp [hx r s hrs]
  lie_mem' {x y} hx hy := by
    have hcomm : x.1 * y.1 = y.1 * x.1 := by
      conv_lhs => rw [matIsDiag_eq hx, matIsDiag_eq hy]
      conv_rhs => rw [matIsDiag_eq hy, matIsDiag_eq hx]
      simp [mul_comm]
    change MatIsDiag (x.1 * y.1 - y.1 * x.1)
    rw [hcomm, sub_self]
    exact fun _ _ _ => rfl

noncomputable def hSub : LieSubalgebra ℝ kSub where
  carrier := {x | MatIsDiag x.1.1}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hx hy := hInG.add_mem hx hy
  smul_mem' r _ hx := hInG.smul_mem r hx
  lie_mem' hx hy := hInG.lie_mem hx hy

lemma hSub_map_eq : hSub.map kSub.incl = hInG := by
  ext x
  simp only [LieSubalgebra.mem_map]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact hy
  · have hxk : x ∈ kSub := by
      change thetaEquiv x = x
      apply Subtype.ext
      change jForm * x.1 * jForm = x.1
      conv_lhs => rw [matIsDiag_eq hx]
      conv_rhs => rw [matIsDiag_eq hx]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [jForm]
    exact ⟨⟨x, hxk⟩, hx, rfl⟩

lemma isDiag_iff_coords (x : G) :
    MatIsDiag x.1 ↔ ∀ i : Fin 8, 2 ≤ i.1 → coordFun x i = 0 := by
  constructor
  · intro hx i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · simp [coordFun, hx 0 2 (by omega)]
    · simp [coordFun, hx 0 2 (by omega)]
    · simp [coordFun, hx 0 1 (by omega)]
    · simp [coordFun, hx 0 1 (by omega)]
    · simp [coordFun, hx 1 2 (by omega)]
    · simp [coordFun, hx 1 2 (by omega)]
  · intro hc
    rw [← sum_coord_bVec x]
    intro r s hrs
    change (∑ i : Fin 8, (coordFun x i : ℂ) • bMat i) r s = 0
    have h2 := hc 2 (by omega); have h3 := hc 3 (by omega)
    have h4 := hc 4 (by omega); have h5 := hc 5 (by omega)
    have h6 := hc 6 (by omega); have h7 := hc 7 (by omega)
    simp only [Fin.sum_univ_eight, h2, h3, h4, h5, h6, h7]
    fin_cases r <;> fin_cases s <;> first | exact (hrs rfl).elim | simp [bMat]

lemma self_normalizing_hInG (x : G) (hnorm : ∀ y ∈ hInG, ⁅y, x⁆ ∈ hInG) : x ∈ hInG := by
  have hb0 : bVec 0 ∈ hInG := by
    intro r s hrs; fin_cases r <;> fin_cases s <;> first | exact (hrs rfl).elim | simp [bVec, bMat]
  have hl : MatIsDiag (⁅bVec 0, x⁆ : G).1 := hnorm (bVec 0) hb0
  have heq : ⁅bVec 0, x⁆ =
      (-coordFun x 3) • bVec 2 + coordFun x 2 • bVec 3 +
        (-2 * coordFun x 5) • bVec 4 + (2 * coordFun x 4) • bVec 5 +
        coordFun x 7 • bVec 6 + (-coordFun x 6) • bVec 7 := by
    conv_lhs => rw [← sum_coord_bVec x]
    simp only [Fin.sum_univ_eight, lie_add, lie_smul, lie_b0, smul_zero, smul_neg, smul_smul]
    module
  have hcd := (isDiag_iff_coords ⁅bVec 0, x⁆).mp hl
  have hsum : ⁅bVec 0, x⁆ = ∑ i : Fin 8,
      (![0, 0, -coordFun x 3, coordFun x 2, -2 * coordFun x 5, 2 * coordFun x 4,
        coordFun x 7, -coordFun x 6] : Fin 8 → ℝ) i • bVec i := by
    rw [heq]; simp [Fin.sum_univ_eight]
  refine (isDiag_iff_coords x).mpr fun i hi => ?_
  have key : ∀ j : Fin 8, 2 ≤ j.1 →
      (![0, 0, -coordFun x 3, coordFun x 2, -2 * coordFun x 5, 2 * coordFun x 4,
        coordFun x 7, -coordFun x 6] : Fin 8 → ℝ) j = 0 := by
    intro j hj
    have := hcd j hj
    rwa [hsum, coord_sum] at this
  have k2 : -coordFun x 3 = 0 := key 2 (by omega)
  have k3 : coordFun x 2 = 0 := key 3 (by omega)
  have k4 : -2 * coordFun x 5 = 0 := key 4 (by omega)
  have k5 : 2 * coordFun x 4 = 0 := key 5 (by omega)
  have k6 : coordFun x 7 = 0 := key 6 (by omega)
  have k7 : -coordFun x 6 = 0 := key 7 (by omega)
  fin_cases i
  · simp at hi
  · simp at hi
  · exact k3
  · change coordFun x 3 = 0; linarith
  · change coordFun x 4 = 0; linarith
  · change coordFun x 5 = 0; linarith
  · change coordFun x 6 = 0; linarith
  · exact k6

instance : IsLieAbelian hInG := ⟨fun x y => Subtype.ext <| Subtype.ext <| by
  have hx : MatIsDiag x.1.1 := x.2
  have hy : MatIsDiag y.1.1 := y.2
  change x.1.1 * y.1.1 - y.1.1 * x.1.1 = 0
  rw [matIsDiag_eq hx, matIsDiag_eq hy]
  simp [mul_comm]⟩

instance : IsLieAbelian hSub := ⟨fun x y => Subtype.ext <| Subtype.ext <| Subtype.ext <| by
  have hx : MatIsDiag x.1.1.1 := x.2
  have hy : MatIsDiag y.1.1.1 := y.2
  change x.1.1.1 * y.1.1.1 - y.1.1.1 * x.1.1.1 = 0
  rw [matIsDiag_eq hx, matIsDiag_eq hy]
  simp [mul_comm]⟩

lemma hInG_isCartan : hInG.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => self_normalizing_hInG x fun y hy => ?_)
      hInG.le_normalizer
    have h : ⁅x, y⁆ ∈ hInG := (hInG.mem_normalizer_iff x).mp hx y hy
    rwa [← lie_skew, neg_mem_iff]

lemma hSub_isCartan : hSub.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) hSub.le_normalizer
    refine self_normalizing_hInG x.1 fun y hy => ?_
    have hy' : y ∈ hSub.map kSub.incl := hSub_map_eq.symm ▸ hy
    rw [LieSubalgebra.mem_map] at hy'
    rcases hy' with ⟨z, hz, rfl⟩
    have h : ⁅x, z⁆ ∈ hSub := (hSub.mem_normalizer_iff x).mp hx z hz
    have h2 : ⁅x.1, z.1⁆ ∈ hInG := h
    rwa [← lie_skew, neg_mem_iff]

lemma hSub_map_isCartan : (hSub.map kSub.incl).IsCartanSubalgebra := by
  rw [hSub_map_eq]; exact hInG_isCartan

lemma h0k_mem : h0k ∈ hSub := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;> first | exact (hrs rfl).elim | simp [h0k, bVec, bMat]

lemma h1k_mem : h1k ∈ hSub := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;> first | exact (hrs rfl).elim | simp [h1k, bVec, bMat]

noncomputable def z0 : hSub := ⟨h0k, h0k_mem⟩
noncomputable def z1 : hSub := ⟨h1k, h1k_mem⟩

lemma hSub_span (z : hSub) :
    z = coordFun z.1.1 0 • z0 + coordFun z.1.1 1 • z1 := by
  apply Subtype.ext; apply Subtype.ext
  have hc := (isDiag_iff_coords z.1.1).mp z.2
  have h := (sum_coord_bVec z.1.1).symm
  have h2 := hc 2 (by omega); have h3 := hc 3 (by omega)
  have h4 := hc 4 (by omega); have h5 := hc 5 (by omega)
  have h6 := hc 6 (by omega); have h7 := hc 7 (by omega)
  simpa [Fin.sum_univ_eight, h2, h3, h4, h5, h6, h7, z0, z1, h0k, h1k] using h

lemma hSub_dual_ext {α β : hSub →ₗ[ℝ] ℂ} (h0 : α z0 = β z0) (h1 : α z1 = β z1) : α = β := by
  ext z
  rw [hSub_span z, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

/-! ### Section 5: Complexification `ℂ ⊗[ℝ] su(2, 1) ≃ sl_3(ℂ)` and root system -/

noncomputable def toMatR : (ℂ ⊗[ℝ] G) →ₗ[ℝ] Mat3 :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun x => c • x.1
          map_add' := fun x y => smul_add c x.1 y.1
          map_smul' := fun r x => by
            ext a b
            change c * ((r : ℂ) * x.1 a b) = (r : ℂ) * (c * x.1 a b)
            ring }
      map_add' := fun c1 c2 => LinearMap.ext fun x => add_smul c1 c2 x.1
      map_smul' := fun r c => LinearMap.ext fun x => by
        ext a b
        change ((r : ℂ) * c) * x.1 a b = (r : ℂ) * (c * x.1 a b)
        ring }

noncomputable def toMat : (ℂ ⊗[ℝ] G) →ₗ[ℂ] Mat3 where
  toFun := toMatR
  map_add' := map_add toMatR
  map_smul' c u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      change (c * a) • x.1 = c • (a • x.1)
      rw [mul_smul]
    | add u v hu hv => simp [map_add, smul_add, hu, hv]

lemma toMat_tmul (c : ℂ) (x : G) : toMat (c ⊗ₜ[ℝ] x) = c • x.1 := rfl

lemma toMat_lie (u v : ℂ ⊗[ℝ] G) : toMat ⁅u, v⁆ = toMat u * toMat v - toMat v * toMat u := by
  induction u using TensorProduct.induction_on with
  | zero => rw [zero_lie, map_zero, zero_mul, mul_zero, sub_self]
  | tmul c x =>
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [lie_zero (c ⊗ₜ[ℝ] x), map_zero, mul_zero, zero_mul, sub_self]
    | tmul d y =>
      change (c * d) • (x.1 * y.1 - y.1 * x.1) =
        (c • x.1) * (d • y.1) - (d • y.1) * (c • x.1)
      ext a b
      simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
    | add v1 v2 h1 h2 =>
      rw [lie_add (c ⊗ₜ[ℝ] x) v1 v2, map_add, map_add, h1, h2, mul_add, add_mul]; abel
  | add u1 u2 h1 h2 =>
    rw [add_lie u1 u2 v, map_add, map_add, h1, h2, add_mul, mul_add]; abel

lemma toMat_trace (u : ℂ ⊗[ℝ] G) : (toMat u).trace = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp [toMat_tmul, x.2.1]
  | add u v hu hv => simp [map_add, hu, hv]

noncomputable def fromMat (M : Mat3) : ℂ ⊗[ℝ] G :=
  ((-I / 2) * (M 0 0 - M 1 1)) ⊗ₜ[ℝ] bVec 0 +
    ((I / 2) * M 2 2) ⊗ₜ[ℝ] bVec 1 +
    ((1 / 2 : ℂ) * (M 0 2 - M 2 0)) ⊗ₜ[ℝ] bVec 2 +
    ((-I / 2) * (M 0 2 + M 2 0)) ⊗ₜ[ℝ] bVec 3 +
    ((1 / 2 : ℂ) * (M 0 1 + M 1 0)) ⊗ₜ[ℝ] bVec 4 +
    ((-I / 2) * (M 0 1 - M 1 0)) ⊗ₜ[ℝ] bVec 5 +
    ((1 / 2 : ℂ) * (M 1 2 + M 2 1)) ⊗ₜ[ℝ] bVec 6 +
    ((-I / 2) * (M 1 2 - M 2 1)) ⊗ₜ[ℝ] bVec 7

lemma toMat_fromMat {M : Mat3} (htr : M.trace = 0) : toMat (fromMat M) = M := by
  have hsum : M 0 0 + M 1 1 + M 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using htr
  have hM00 : M 0 0 = -M 1 1 - M 2 2 := by linear_combination hsum
  ext r s
  simp only [fromMat, map_add, toMat_tmul, Matrix.add_apply, Matrix.smul_apply, bVec, bMat]
  fin_cases r <;> fin_cases s <;>
    (simp [hM00]; ring_nf; simp [Complex.I_sq]; try ring)

lemma fromMat_add (M1 M2 : Mat3) : fromMat (M1 + M2) = fromMat M1 + fromMat M2 := by
  dsimp only [fromMat]
  simp only [Matrix.add_apply]
  have hs : ∀ (a1 a2 b1 b2 : ℂ), a1 + a2 - (b1 + b2) = (a1 - b1) + (a2 - b2) := by
    intros; ring
  have ha : ∀ (a1 a2 b1 b2 : ℂ), a1 + a2 + (b1 + b2) = (a1 + b1) + (a2 + b2) := by
    intros; ring
  simp only [hs, ha, mul_add, TensorProduct.add_tmul]
  abel

lemma fromMat_bMat (c : ℂ) (i : Fin 8) : fromMat (c • bMat i) = c ⊗ₜ[ℝ] bVec i := by
  fin_cases i <;>
    (dsimp only [fromMat, bMat]
     simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
       Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.isValue, Fin.reduceEq,
       not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       Matrix.single_apply, and_self, and_false, false_and, if_true, if_false, smul_eq_mul]
     norm_num [TensorProduct.zero_tmul, neg_div]
     try (ring_nf; norm_num [Complex.I_sq, TensorProduct.zero_tmul])
     try rfl)

lemma fromMat_toMat (u : ℂ ⊗[ℝ] G) : fromMat (toMat u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [fromMat]
  | tmul c x =>
    have hval : toMat (c ⊗ₜ[ℝ] x) = ∑ i : Fin 8, (c * (coordFun x i : ℂ)) • bMat i := by
      rw [toMat_tmul]
      conv_lhs => rw [← sum_coord_bVec x]
      ext r s
      set d := coordFun x
      have hs : (∑ i : Fin 8, d i • bVec i).1 r s = ∑ i : Fin 8, (d i : ℂ) * bMat i r s := by
        change (∑ i : Fin 8, d i • bMat i) r s = _
        simp [Fin.sum_univ_eight]
      change c * (∑ i : Fin 8, d i • bVec i).1 r s = _
      rw [hs]; simp [Fin.sum_univ_eight]; ring
    rw [hval]
    conv_rhs => rw [← sum_coord_bVec x]
    simp only [Fin.sum_univ_eight, fromMat_add, fromMat_bMat, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1; all_goals simp [Algebra.smul_def, mul_comm]
  | add u v hu hv => rw [map_add, fromMat_add, hu, hv]

lemma toMat_injective : Function.Injective toMat := fun u v h => by
  rw [← fromMat_toMat u, h, fromMat_toMat v]

/-- Root functional `z ↦ z_{rr} - z_{ss}` on `hSub`. -/
noncomputable def rootFun (r s : Fin 3) : hSub →ₗ[ℝ] ℂ where
  toFun z := z.1.1.1 r r - z.1.1.1 s s
  map_add' _ _ := by simp; ring
  map_smul' a z := by
    change (a : ℂ) * z.1.1.1 r r - (a : ℂ) * z.1.1.1 s s =
      (a : ℂ) * (z.1.1.1 r r - z.1.1.1 s s)
    ring

lemma rootFun_neg (r s : Fin 3) : -rootFun r s = rootFun s r := by
  ext z; simp [rootFun]

lemma mem_rootSpace_iff (α : hSub →ₗ[ℝ] ℂ) (u : ℂ ⊗[ℝ] G) :
    u ∈ rootSpace kSub hSub α ↔
      ∀ z : hSub, ∀ r s : Fin 3, (rootFun r s z - α z) * toMat u r s = 0 := by
  simp only [rootSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LieAlgebra.ad_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine forall_congr' fun z => ?_
  rw [← toMat_injective.eq_iff, toMat_lie, map_smul, toMat_tmul, one_smul, ← Matrix.ext_iff]
  have hdiag : (kSub.incl z.1).1 |> MatIsDiag := z.2
  rw [matIsDiag_eq hdiag]
  refine forall₂_congr fun r s => ?_
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply,
    Matrix.smul_apply, smul_eq_mul, LieSubalgebra.coe_incl, rootFun, LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor <;> intro h <;> linear_combination h

noncomputable def eVec (r s : Fin 3) : ℂ ⊗[ℝ] G := fromMat (Matrix.single r s 1)

lemma toMat_eVec {r s : Fin 3} (hrs : r ≠ s) : toMat (eVec r s) = Matrix.single r s 1 :=
  toMat_fromMat (by
    fin_cases r <;> fin_cases s <;>
      first | exact (hrs rfl).elim | simp [Matrix.trace])

lemma eVec_ne_zero {r s : Fin 3} (hrs : r ≠ s) : eVec r s ≠ 0 := fun h => by
  have := congr_fun (congr_fun (congr_arg toMat h) r) s
  rw [toMat_eVec hrs] at this
  simp at this

lemma eVec_mem_rootSpace {r s : Fin 3} (hrs : r ≠ s) :
    eVec r s ∈ rootSpace kSub hSub (rootFun r s) := by
  rw [mem_rootSpace_iff, toMat_eVec hrs]
  intro z a b
  by_cases h : r = a ∧ s = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [show ¬(r = a ∧ s = b) from h]

lemma rootFun_ne_zero {r s : Fin 3} (hrs : r ≠ s) : rootFun r s ≠ 0 := fun h => by
  have h0 := congr_arg (fun f => (f z0 * (-I)).re) h
  fin_cases r <;> fin_cases s <;>
    first
    | exact (hrs rfl).elim
    | (simp [rootFun, z0, h0k, bVec, bMat] at h0; try norm_num at h0)

lemma rootFun_inj {r1 s1 r2 s2 : Fin 3} (h1 : r1 ≠ s1) (h2 : r2 ≠ s2)
    (heq : rootFun r1 s1 = rootFun r2 s2) : r1 = r2 ∧ s1 = s2 := by
  have ha := congr_arg (fun f => (f z0 * (-I)).re) heq
  have hb := congr_arg (fun f => (f z1 * (-I)).re) heq
  have val0 : ∀ a b : Fin 3, ((rootFun a b) z0 * (-I)).re =
      (![1, -1, 0] : Fin 3 → ℝ) a - (![1, -1, 0] : Fin 3 → ℝ) b := fun a b => by
    fin_cases a <;> fin_cases b <;> (simp [rootFun, z0, h0k, bVec, bMat]; try norm_num)
  have val1 : ∀ a b : Fin 3, ((rootFun a b) z1 * (-I)).re =
      (![1, 1, -2] : Fin 3 → ℝ) a - (![1, 1, -2] : Fin 3 → ℝ) b := fun a b => by
    fin_cases a <;> fin_cases b <;> (simp [rootFun, z1, h1k, bVec, bMat]; try norm_num)
  rw [val0, val0] at ha
  rw [val1, val1] at hb
  fin_cases r1 <;> fin_cases s1 <;> (try exact (h1 rfl).elim) <;>
    fin_cases r2 <;> fin_cases s2 <;>
    first | exact (h2 rfl).elim | exact ⟨rfl, rfl⟩ |
      (exfalso; change _ at ha hb; dsimp at ha hb; linarith)

lemma roots_eq :
    roots kSub hSub = {α | ∃ r s : Fin 3, r ≠ s ∧ α = rootFun r s} := by
  ext α
  simp only [roots, Set.mem_ofPred]
  constructor
  · rintro ⟨hα0, hne⟩
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ rootSpace kSub hSub α, u ≠ 0 := by
      by_contra hall
      apply hne
      rw [eq_bot_iff]
      intro u hu
      by_contra h
      exact hall ⟨u, hu, h⟩
    have hM : toMat u ≠ 0 := fun h => hu0 (toMat_injective (by simpa using h))
    obtain ⟨r, s, hrs0⟩ : ∃ r s : Fin 3, toMat u r s ≠ 0 := by
      by_contra hall; push Not at hall; exact hM (Matrix.ext hall)
    have hαeq : α = rootFun r s := by
      ext z
      have := (mul_eq_zero.mp ((mem_rootSpace_iff α u).mp hu z r s)).resolve_right hrs0
      exact (sub_eq_zero.mp this).symm
    refine ⟨r, s, fun h => hα0 ?_, hαeq⟩
    subst h; rw [hαeq]; ext z; simp [rootFun]
  · rintro ⟨r, s, hrs, rfl⟩
    refine ⟨rootFun_ne_zero hrs, fun hbot => eVec_ne_zero hrs ?_⟩
    exact Submodule.mem_bot ℂ |>.mp (hbot ▸ eVec_mem_rootSpace hrs)

lemma rootSpace_eq_span {r s : Fin 3} (hrs : r ≠ s) (u : ℂ ⊗[ℝ] G)
    (hu : u ∈ rootSpace kSub hSub (rootFun r s)) :
    u = toMat u r s • eVec r s := by
  apply toMat_injective
  rw [map_smul, toMat_eVec hrs]
  ext a b
  by_cases hab : r = a ∧ s = b
  · rcases hab with ⟨rfl, rfl⟩; simp
  · have hzero : toMat u a b = 0 := by
      by_contra hne
      have heq : rootFun a b = rootFun r s := by
        ext z
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp ((mem_rootSpace_iff _ u).mp hu z a b)).resolve_right hne)
      by_cases hab' : a = b
      · subst hab'
        refine rootFun_ne_zero hrs (heq.symm.trans ?_)
        ext z; simp [rootFun]
      · obtain ⟨rfl, rfl⟩ := rootFun_inj hab' hrs heq
        exact hab ⟨rfl, rfl⟩
    rw [Matrix.smul_apply, Matrix.single_apply, if_neg hab, smul_zero, hzero]

def posSet : Set (hSub →ₗ[ℝ] ℂ) := {α | ∃ r s : Fin 3, r < s ∧ α = rootFun r s}

lemma isPosRoots_posSet : IsPositiveRootSystem kSub hSub posSet := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨r, s, hrs, rfl⟩
    rw [roots_eq]; exact ⟨r, s, ne_of_lt hrs, rfl⟩
  · intro α hα
    rw [roots_eq] at hα
    rcases hα with ⟨r, s, hrs, rfl⟩
    rw [rootFun_neg]
    constructor
    · rintro ⟨a, b, hab, heq⟩ ⟨c, d, hcd, heq'⟩
      obtain ⟨rfl, rfl⟩ := rootFun_inj hrs (ne_of_lt hab) heq
      obtain ⟨rfl, rfl⟩ := rootFun_inj hrs.symm (ne_of_lt hcd) heq'
      exact lt_asymm hab hcd
    · intro hnot
      rcases lt_or_gt_of_ne hrs with h | h
      · exact ⟨r, s, h, rfl⟩
      · exact (hnot ⟨s, r, h, rfl⟩).elim
  · rintro _ ⟨r1, s1, h1, rfl⟩ _ ⟨r2, s2, h2, rfl⟩ hsum
    rw [roots_eq] at hsum
    rcases hsum with ⟨r3, s3, h3, heq⟩
    have h12 : (r1 = 0 ∧ s1 = 1 ∧ r2 = 1 ∧ s2 = 2 ∧ r3 = 0 ∧ s3 = 2) ∨
        (r1 = 1 ∧ s1 = 2 ∧ r2 = 0 ∧ s2 = 1 ∧ r3 = 0 ∧ s3 = 2) := by
      have ha : ((rootFun r3 s3) z0 * (-I)).re =
          ((rootFun r1 s1) z0 * (-I)).re + ((rootFun r2 s2) z0 * (-I)).re := by
        have h := congr_arg (fun f => (f z0 * (-I)).re) heq
        simp only [LinearMap.add_apply, add_mul, Complex.add_re] at h
        exact h.symm
      have hb : ((rootFun r3 s3) z1 * (-I)).re =
          ((rootFun r1 s1) z1 * (-I)).re + ((rootFun r2 s2) z1 * (-I)).re := by
        have h := congr_arg (fun f => (f z1 * (-I)).re) heq
        simp only [LinearMap.add_apply, add_mul, Complex.add_re] at h
        exact h.symm
      have val0 : ∀ a b : Fin 3, ((rootFun a b) z0 * (-I)).re =
          (![1, -1, 0] : Fin 3 → ℝ) a - (![1, -1, 0] : Fin 3 → ℝ) b := fun a b => by
        fin_cases a <;> fin_cases b <;> (simp [rootFun, z0, h0k, bVec, bMat]; try norm_num)
      have val1 : ∀ a b : Fin 3, ((rootFun a b) z1 * (-I)).re =
          (![1, 1, -2] : Fin 3 → ℝ) a - (![1, 1, -2] : Fin 3 → ℝ) b := fun a b => by
        fin_cases a <;> fin_cases b <;> (simp [rootFun, z1, h1k, bVec, bMat]; try norm_num)
      rw [val0, val0, val0] at ha
      rw [val1, val1, val1] at hb
      fin_cases r1 <;> fin_cases s1 <;>
        (try (exfalso; exact (by omega : False))) <;>
        fin_cases r2 <;> fin_cases s2 <;>
        (try (exfalso; exact (by omega : False))) <;>
        fin_cases r3 <;> fin_cases s3 <;>
        first
        | exact (h3 rfl).elim
        | omega
        | (exfalso; dsimp at ha hb; linarith)
    rcases h12 with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;>
      exact ⟨0, 2, by omega, heq⟩

noncomputable def negBeta : Fin 3 → hSub →ₗ[ℝ] ℂ :=
  ![rootFun 1 0, rootFun 2 1, rootFun 2 0]

noncomputable def negY : Fin 3 → ℂ ⊗[ℝ] G :=
  ![eVec 1 0, eVec 2 1, eVec 2 0]

lemma isOrderedNegBasis_negY : IsOrderedNegRootBasis kSub hSub posSet negBeta negY := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso
         have := rootFun_inj (by omega) (by omega) hij
         simp at this)
  · ext α
    simp only [Set.mem_range, negRoots, roots_eq, posSet, Set.mem_ofPred]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨⟨1, 0, by omega, rfl⟩, 0, 1, by omega, rootFun_neg 1 0⟩
      · exact ⟨⟨2, 1, by omega, rfl⟩, 1, 2, by omega, rootFun_neg 2 1⟩
      · exact ⟨⟨2, 0, by omega, rfl⟩, 0, 2, by omega, rootFun_neg 2 0⟩
    · rintro ⟨⟨r, s, hrs, rfl⟩, a, b, hab, heq⟩
      rw [rootFun_neg] at heq
      obtain ⟨rfl, rfl⟩ := rootFun_inj hrs.symm (ne_of_lt hab) heq
      rcases (show (s = 0 ∧ r = 1) ∨ (s = 1 ∧ r = 2) ∨ (s = 0 ∧ r = 2) by omega) with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  · intro i
    have hne : ∀ {p q : Fin 3}, p.1 ≠ q.1 → p ≠ q := Fin.ne_of_val_ne
    fin_cases i
    · exact ⟨eVec_mem_rootSpace (hne (by norm_num)), eVec_ne_zero (hne (by norm_num))⟩
    · exact ⟨eVec_mem_rootSpace (hne (by norm_num)), eVec_ne_zero (hne (by norm_num))⟩
    · exact ⟨eVec_mem_rootSpace (hne (by norm_num)), eVec_ne_zero (hne (by norm_num))⟩

lemma phi2_baseChange_negY :
    (phi2.toLinearMap.baseChange ℂ) (negY 0) = (2 : ℂ) • negY 0 ∧
    (phi2.toLinearMap.baseChange ℂ) (negY 1) = (2 : ℂ) • negY 1 ∧
    (phi2.toLinearMap.baseChange ℂ) (negY 2) = negY 2 := by
  have hphi_b : ∀ i : Fin 8,
      phi2 (bVec i) = if i.1 < 4 then bVec i else (2 : ℝ) • bVec i := by
    intro i
    change (3 / 2 : ℝ) • bVec i - (1 / 2 : ℝ) • thetaEquiv (bVec i) = _
    rw [theta_bVec]
    split_ifs <;> module
  have htmul : ∀ (c : ℂ) (i : Fin 8),
      (phi2.toLinearMap.baseChange ℂ) (c ⊗ₜ[ℝ] bVec i) =
        if i.1 < 4 then c ⊗ₜ[ℝ] bVec i else (2 : ℂ) • (c ⊗ₜ[ℝ] bVec i) := by
    intro c i
    rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, hphi_b]
    split_ifs
    · rfl
    · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp [Algebra.smul_def]
  have he10 : negY 0 = (1 / 2 : ℂ) ⊗ₜ[ℝ] bVec 4 + (I / 2) ⊗ₜ[ℝ] bVec 5 := by
    dsimp only [negY, eVec, fromMat]
    simp only [Matrix.cons_val_zero, Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, if_true, if_false]
    norm_num [TensorProduct.zero_tmul, neg_div]
  have he21 : negY 1 = (1 / 2 : ℂ) ⊗ₜ[ℝ] bVec 6 + (I / 2) ⊗ₜ[ℝ] bVec 7 := by
    dsimp only [negY, eVec, fromMat]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.single_apply, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, if_true, if_false]
    norm_num [TensorProduct.zero_tmul, neg_div]
  have he20 : negY 2 = (-1 / 2 : ℂ) ⊗ₜ[ℝ] bVec 2 + (-I / 2) ⊗ₜ[ℝ] bVec 3 := by
    dsimp only [negY, eVec, fromMat]
    simp only [Matrix.cons_val, Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, if_true, if_false]
    norm_num [TensorProduct.zero_tmul, neg_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [he10, map_add, htmul, htmul, smul_add]; simp
  · rw [he21, map_add, htmul, htmul, smul_add]; simp
  · rw [he20, map_add, htmul, htmul]; simp

/-! ### Section 6: The weight `λ = ω_2`, dual-standard quotient `ℂ^3`, and PBW model `P` -/

/-- Dominant integral weight `λ = ω_2` (`z ↦ -z_{22}`, so `λ(H_1) = 0, λ(H_2) = 1`). -/
noncomputable def lamW2 : hSub →ₗ[ℝ] ℂ where
  toFun z := -z.1.1.1 2 2
  map_add' _ _ := by simp; ring
  map_smul' r z := by
    change -((r : ℂ) * z.1.1.1 2 2) = (r : ℂ) * (-z.1.1.1 2 2)
    ring

noncomputable abbrev UG := EnvelopingComplex G
noncomputable abbrev MMod := VermaModule kSub hSub posSet lamW2
noncomputable abbrev NSub := maximalSubmodule kSub hSub posSet lamW2
noncomputable abbrev vHW : MMod := highestWeightVector kSub hSub posSet lamW2

noncomputable local instance instEndLieRing {V : Type*} [AddCommGroup V] [Module ℂ V] :
    LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing

noncomputable local instance instEndLieAlgebra {V : Type*} [AddCommGroup V] [Module ℂ V] :
    LieAlgebra ℂ (Module.End ℂ V) := LieAlgebra.ofAssociativeAlgebra

noncomputable local instance instUGLieRing : LieRing UG := LieRing.ofAssociativeRing

noncomputable local instance instUGLieAlgebra : LieAlgebra ℂ UG := LieAlgebra.ofAssociativeAlgebra

/-- Dual-standard 3-dimensional representation `u ↦ -(toMat u)ᵀ` of `ℂ ⊗[ℝ] su(2, 1)`. -/
noncomputable def dualLieHom : (ℂ ⊗[ℝ] G) →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ) where
  toFun u := -(Matrix.toLin' (toMat u).transpose)
  map_add' u v := by ext w r; simp [map_add, Matrix.transpose_add]; ring
  map_smul' c u := by ext w r; simp [map_smul]
  map_lie' {u v} := by
    rw [Ring.lie_def]; apply LinearMap.ext; intro w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      Matrix.toLin'_apply, map_neg, neg_neg]
    rw [toMat_lie, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

lemma dualLieHom_apply (u : ℂ ⊗[ℝ] G) (w : Fin 3 → ℂ) :
    dualLieHom u w = -(toMat u).transpose.mulVec w := rfl

noncomputable def dualAlgHom : UG →ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ) :=
  UniversalEnvelopingAlgebra.lift ℂ dualLieHom

noncomputable def u0Vec : Fin 3 → ℂ := Pi.single 2 1

noncomputable def evalDual : UG →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun u := dualAlgHom u u0Vec
  map_add' u v := by simp
  map_smul' c u := by simp

lemma vermaIdeal_le_ker_evalDual :
    (vermaIdeal kSub hSub posSet lamW2).restrictScalars ℂ ≤ LinearMap.ker evalDual := by
  intro u hu
  change dualAlgHom u u0Vec = 0
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, ha, hb])
    (fun w a _ ha => by change dualAlgHom (w * a) u0Vec = 0; simp [map_mul, ha]) hu
  rintro _ (⟨z, rfl⟩ | ⟨α, ⟨r, s, hrs, rfl⟩, x, hx, rfl⟩)
  · simp only [map_sub, dualAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
      AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.sub_apply, sub_eq_zero,
      dualLieHom_apply, toMat_tmul, one_smul]
    ext a
    have hdiag : MatIsDiag z.1.1.1 := z.2
    have h20 := hdiag 2 0 (by omega)
    have h21 := hdiag 2 1 (by omega)
    fin_cases a <;>
      simp [u0Vec, lamW2, LieSubalgebra.coe_incl, h20, h21]
  · rw [rootSpace_eq_span (ne_of_lt hrs) x hx, map_smul, map_smul, LinearMap.smul_apply,
      dualAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
    suffices dualLieHom (eVec r s) u0Vec = 0 by simp [this]
    ext a
    rw [dualLieHom_apply, toMat_eVec (ne_of_lt hrs)]
    rcases (show (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 1 ∧ s = 2) by omega) with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      fin_cases a <;>
      simp [u0Vec]

/-- The `ℂ`-linear quotient map `π : M(ω_2) → ℂ^3`, intertwining the `U(g_ℂ)`-action. -/
noncomputable def piMap : MMod →ₗ[ℂ] (Fin 3 → ℂ) :=
  Submodule.liftQ ((vermaIdeal kSub hSub posSet lamW2).restrictScalars ℂ) evalDual
    vermaIdeal_le_ker_evalDual

lemma piMap_smul (u : UG) (m : MMod) : piMap (u • m) = dualAlgHom u (piMap m) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change dualAlgHom (u * a) u0Vec = dualAlgHom u (dualAlgHom a u0Vec)
  simp [map_mul]

lemma piMap_vHW : piMap vHW = u0Vec := by
  change dualAlgHom 1 u0Vec = u0Vec; simp

lemma piMap_surjective : Function.Surjective piMap := by
  intro w
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] G)
  refine ⟨w 2 • vHW + (-w 1) • (ι (negY 1) • vHW) + (-w 0) • (ι (negY 2) • vHW), ?_⟩
  simp only [map_add, LinearMap.map_smul, piMap_smul, piMap_vHW, dualAlgHom,
    UniversalEnvelopingAlgebra.lift_ι_apply, dualLieHom_apply, ι]
  have hn1 : toMat (negY 1) = Matrix.single 2 1 1 := toMat_eVec (by omega)
  have hn2 : toMat (negY 2) = Matrix.single 2 0 1 := toMat_eVec (by omega)
  rw [hn1, hn2]
  ext a
  fin_cases a <;> simp [u0Vec]

/-- The `U(g_ℂ)`-submodule `ker π` of `M(ω_2)`. -/
noncomputable def kerPi : Submodule UG MMod where
  carrier := {m | piMap m = 0}
  zero_mem' := map_zero piMap
  add_mem' {a b} ha hb := by change piMap (a + b) = 0; rw [map_add, ha, hb, add_zero]
  smul_mem' u a ha := by change piMap (u • a) = 0; rw [piMap_smul, ha, map_zero]

lemma dual_simple (W : Submodule ℂ (Fin 3 → ℂ))
    (hinv : ∀ u : ℂ ⊗[ℝ] G, ∀ w ∈ W, dualLieHom u w ∈ W)
    {w : Fin 3 → ℂ} (hw : w ∈ W) (hw0 : w ≠ 0) : u0Vec ∈ W := by
  have he : ∀ (r s : Fin 3), r ≠ s → ∀ v ∈ W, (-v r) • Pi.single s (1 : ℂ) ∈ W := by
    intro r s hrs v hv
    have hm := hinv (eVec r s) v hv
    have heq : dualLieHom (eVec r s) v = (-v r) • Pi.single s (1 : ℂ) := by
      rw [dualLieHom_apply, toMat_eVec hrs]
      ext a
      fin_cases r <;> fin_cases s <;>
        (try exact (hrs rfl).elim) <;>
        fin_cases a <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rwa [heq] at hm
  have hscale : ∀ (c : ℂ) (s : Fin 3), c ≠ 0 → (-c) • Pi.single s (1 : ℂ) ∈ W →
      Pi.single s (1 : ℂ) ∈ W := fun c s hc hm => by
    have h1 := W.smul_mem (-c)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc), one_smul] at h1
  by_cases h0 : w 0 ≠ 0
  · exact hscale (w 0) 2 h0 (he 0 2 (by omega) w hw)
  · push Not at h0
    by_cases h1 : w 1 ≠ 0
    · exact hscale (w 1) 2 h1 (he 1 2 (by omega) w hw)
    · push Not at h1
      have h2 : w 2 ≠ 0 := fun h2 => hw0 (by ext a; fin_cases a <;> assumption)
      have hp1 : Pi.single 1 (1 : ℂ) ∈ W := hscale (w 2) 1 h2 (he 2 1 (by omega) w hw)
      exact hscale 1 2 one_ne_zero (by simpa using he 1 2 (by omega) _ hp1)

/-! ### Section 7: Explicit PBW polynomial model `P = (ℕ × ℕ × ℕ) →₀ ℂ` and `φ̃_2` -/

abbrev Exp3 := ℕ × ℕ × ℕ
abbrev PMod := Exp3 →₀ ℂ

noncomputable def mono (e : Exp3) : PMod := Finsupp.single e 1

noncomputable def linOnP (f : Exp3 → PMod) : Module.End ℂ PMod :=
  Finsupp.lsum ℂ (fun e => LinearMap.toSpanSingleton ℂ PMod (f e))

lemma linOnP_mono (f : Exp3 → PMod) (e : Exp3) : linOnP f (mono e) = f e := by
  simp [linOnP, mono]

lemma endP_ext {T S : Module.End ℂ PMod} (h : ∀ e : Exp3, T (mono e) = S (mono e)) : T = S :=
  Finsupp.lhom_ext' fun e => LinearMap.ext_ring (h e)

/-- Explicit left `sl_3(ℂ)`-action operators on the PBW basis `f_1^a f_2^b f_3^c v_{ω_2}`. -/
noncomputable def slOp : Fin 8 → Module.End ℂ PMod
  | 0 => linOnP fun ⟨a, b, c⟩ => (-2 * (a : ℂ) + (b : ℂ) - (c : ℂ)) • mono (a, b, c)
  | 1 => linOnP fun ⟨a, b, c⟩ => (1 + (a : ℂ) - 2 * (b : ℂ) - (c : ℂ)) • mono (a, b, c)
  | 2 => linOnP fun ⟨a, b, c⟩ =>
      ((a : ℂ) * (1 - (a : ℂ) + (b : ℂ) - (c : ℂ))) • mono (a - 1, b, c) -
        (c : ℂ) • mono (a, b + 1, c - 1)
  | 3 => linOnP fun ⟨a, b, c⟩ =>
      ((b : ℂ) * (2 - (b : ℂ))) • mono (a, b - 1, c) + (c : ℂ) • mono (a + 1, b, c - 1)
  | 4 => linOnP fun ⟨a, b, c⟩ =>
      ((a : ℂ) * (b : ℂ) * ((b : ℂ) - 2)) • mono (a - 1, b - 1, c) +
        ((c : ℂ) * (2 - (a : ℂ) - (b : ℂ) - (c : ℂ))) • mono (a, b, c - 1)
  | 5 => linOnP fun ⟨a, b, c⟩ => mono (a + 1, b, c)
  | 6 => linOnP fun ⟨a, b, c⟩ => mono (a, b + 1, c) + (a : ℂ) • mono (a - 1, b, c + 1)
  | 7 => linOnP fun ⟨a, b, c⟩ => mono (a, b, c + 1)

noncomputable def slMat : Fin 8 → Mat3
  | 0 => Matrix.single 0 0 1 - Matrix.single 1 1 1
  | 1 => Matrix.single 1 1 1 - Matrix.single 2 2 1
  | 2 => Matrix.single 0 1 1
  | 3 => Matrix.single 1 2 1
  | 4 => Matrix.single 0 2 1
  | 5 => Matrix.single 1 0 1
  | 6 => Matrix.single 2 1 1
  | 7 => Matrix.single 2 0 1

noncomputable def matToOp (M : Mat3) : Module.End ℂ PMod :=
  M 0 0 • slOp 0 + (M 0 0 + M 1 1) • slOp 1 + M 0 1 • slOp 2 + M 1 2 • slOp 3 +
    M 0 2 • slOp 4 + M 1 0 • slOp 5 + M 2 1 • slOp 6 + M 2 0 • slOp 7

lemma slMat_decomp {M : Mat3} (htr : M.trace = 0) :
    M = M 0 0 • slMat 0 + (M 0 0 + M 1 1) • slMat 1 + M 0 1 • slMat 2 + M 1 2 • slMat 3 +
      M 0 2 • slMat 4 + M 1 0 • slMat 5 + M 2 1 • slMat 6 + M 2 0 • slMat 7 := by
  have h : M 0 0 + M 1 1 + M 2 2 = 0 := by simpa [Matrix.trace, Fin.sum_univ_three] using htr
  ext r s
  fin_cases r <;> fin_cases s <;> (simp [slMat]; try linear_combination h)

lemma slOp_comm_pair {i j : Fin 8} {T : Module.End ℂ PMod}
    (h : ∀ a b c : ℕ,
      slOp i (slOp j (mono (a, b, c))) - slOp j (slOp i (mono (a, b, c))) = T (mono (a, b, c))) :
    slOp i * slOp j - slOp j * slOp i = T :=
  endP_ext fun ⟨a, b, c⟩ => h a b c

noncomputable def slCommTarget (a b : Fin 8) : Module.End ℂ PMod :=
  match a.1, b.1 with
  | 0, 1 => 0
  | 0, 2 => (2 : ℂ) • slOp 2
  | 0, 3 => -slOp 3
  | 0, 4 => slOp 4
  | 0, 5 => (-2 : ℂ) • slOp 5
  | 0, 6 => slOp 6
  | 0, 7 => -slOp 7
  | 1, 2 => -slOp 2
  | 1, 3 => (2 : ℂ) • slOp 3
  | 1, 4 => slOp 4
  | 1, 5 => slOp 5
  | 1, 6 => (-2 : ℂ) • slOp 6
  | 1, 7 => -slOp 7
  | 2, 3 => slOp 4
  | 2, 4 => 0
  | 2, 5 => slOp 0
  | 2, 6 => 0
  | 2, 7 => -slOp 6
  | 3, 4 => 0
  | 3, 5 => 0
  | 3, 6 => slOp 1
  | 3, 7 => slOp 5
  | 4, 5 => -slOp 3
  | 4, 6 => slOp 2
  | 4, 7 => slOp 0 + slOp 1
  | 5, 6 => -slOp 7
  | _, _ => 0

lemma slMat_comm_entry (a b : Fin 8) (p q : Fin 3) :
    (slMat a * slMat b - slMat b * slMat a) p q =
      (slMat a p 0 * slMat b 0 q + slMat a p 1 * slMat b 1 q + slMat a p 2 * slMat b 2 q) -
        (slMat b p 0 * slMat a 0 q + slMat b p 1 * slMat a 1 q + slMat b p 2 * slMat a 2 q) := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma slMat_comm_01 (a b : Fin 8) (h : a.1 < 2) (hab : a.1 < b.1) :
    matToOp (slMat a * slMat b - slMat b * slMat a) = slCommTarget a b := by
  fin_cases a <;> (dsimp at h; try omega) <;>
    fin_cases b <;> (dsimp at hab; try omega) <;>
    (dsimp only [matToOp, slCommTarget]; simp only [slMat_comm_entry]; simp [slMat]; try module)

private lemma slMat_comm_23 (a b : Fin 8) (h1 : 2 ≤ a.1) (h2 : a.1 < 4) (hab : a.1 < b.1) :
    matToOp (slMat a * slMat b - slMat b * slMat a) = slCommTarget a b := by
  fin_cases a <;> (dsimp at h1 h2; try omega) <;>
    fin_cases b <;> (dsimp at hab; try omega) <;>
    (dsimp only [matToOp, slCommTarget]; simp only [slMat_comm_entry]; simp [slMat]; try module)

private lemma slMat_comm_47 (a b : Fin 8) (h : 4 ≤ a.1) (hab : a.1 < b.1) :
    matToOp (slMat a * slMat b - slMat b * slMat a) = slCommTarget a b := by
  fin_cases a <;> (dsimp at h; try omega) <;>
    fin_cases b <;> (dsimp at hab; try omega) <;>
    (dsimp only [matToOp, slCommTarget]; simp only [slMat_comm_entry]; simp [slMat]; try module)

lemma slMat_comm_table (a b : Fin 8) (hab : a < b) :
    matToOp (slMat a * slMat b - slMat b * slMat a) = slCommTarget a b := by
  by_cases h2 : a.1 < 2
  · exact slMat_comm_01 a b h2 hab
  · by_cases h4 : a.1 < 4
    · exact slMat_comm_23 a b (Nat.le_of_not_lt h2) h4 hab
    · exact slMat_comm_47 a b (Nat.le_of_not_lt h4) hab

private lemma slOp_comm_0 (j : Fin 8) (h : 0 < j.1) :
    slOp ⟨0, by omega⟩ * slOp j - slOp j * slOp ⟨0, by omega⟩ =
      slCommTarget ⟨0, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     cases a <;> cases b <;> cases c <;>
     (simp only [slOp, linOnP_mono, map_add, map_sub, map_smul, LinearMap.zero_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, Nat.add_sub_cancel, Nat.cast_zero,
        Nat.cast_add, Nat.cast_one, smul_add, smul_sub, smul_smul]; module))

private lemma slOp_comm_1 (j : Fin 8) (h : 1 < j.1) :
    slOp ⟨1, by omega⟩ * slOp j - slOp j * slOp ⟨1, by omega⟩ =
      slCommTarget ⟨1, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     cases a <;> cases b <;> cases c <;>
     (simp only [slOp, linOnP_mono, map_add, map_sub, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        smul_add, smul_sub, smul_smul]; module))

private lemma slOp_comm_2a (j : Fin 8) (h : 2 < j.1) (h2 : j.1 < 5) :
    slOp ⟨2, by omega⟩ * slOp j - slOp j * slOp ⟨2, by omega⟩ =
      slCommTarget ⟨2, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h h2; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
     (simp only [slOp, linOnP_mono, map_add, map_sub, map_smul, LinearMap.zero_apply,
        Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_one, smul_add, smul_sub,
        smul_smul]; module))

private lemma slOp_comm_2b (j : Fin 8) (h : 5 ≤ j.1) :
    slOp ⟨2, by omega⟩ * slOp j - slOp j * slOp ⟨2, by omega⟩ =
      slCommTarget ⟨2, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
     (simp only [slOp, linOnP_mono, map_add, map_sub, map_smul, LinearMap.zero_apply,
        LinearMap.neg_apply, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        smul_add, smul_sub, smul_smul]; module))

private lemma slOp_comm_3 (j : Fin 8) (h : 3 < j.1) :
    slOp ⟨3, by omega⟩ * slOp j - slOp j * slOp ⟨3, by omega⟩ =
      slCommTarget ⟨3, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
     (simp only [slOp, linOnP_mono, map_add, map_smul, LinearMap.zero_apply,
        Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_one, smul_add, smul_smul]
      module))

private lemma slOp_comm_4 (j : Fin 8) (h : 4 < j.1) :
    slOp ⟨4, by omega⟩ * slOp j - slOp j * slOp ⟨4, by omega⟩ =
      slCommTarget ⟨4, by omega⟩ j := by
  fin_cases j <;> first | (exfalso; dsimp at h; omega) |
    (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
     rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
     (simp only [slOp, linOnP_mono, map_add, map_smul, LinearMap.add_apply,
        LinearMap.neg_apply, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        smul_add, smul_smul]; module))

private lemma slOp_comm_567 (i j : Fin 8) (hi : 5 ≤ i.1) (hij : i.1 < j.1) :
    slOp i * slOp j - slOp j * slOp i = slCommTarget i j := by
  fin_cases i <;> first | (exfalso; dsimp at hi; omega) |
    (fin_cases j <;> first | (exfalso; dsimp at hij; omega) |
      (dsimp only [slCommTarget]; refine slOp_comm_pair fun a b c => ?_
       cases a <;> cases b <;> cases c <;>
       (simp only [slOp, linOnP_mono, map_add, map_smul, LinearMap.zero_apply,
          LinearMap.neg_apply, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add,
          Nat.cast_one]; module)))

lemma slOp_comm_lt {i j : Fin 8} (hij : i < j) :
    slOp i * slOp j - slOp j * slOp i = matToOp (slMat i * slMat j - slMat j * slMat i) := by
  rw [slMat_comm_table i j hij]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i.1 by omega) with
    rfl | rfl | rfl | rfl | rfl | h5
  · exact slOp_comm_0 j hij
  · exact slOp_comm_1 j hij
  · exact if h5 : j.1 < 5 then slOp_comm_2a j hij h5 else slOp_comm_2b j (Nat.le_of_not_lt h5)
  · exact slOp_comm_3 j hij
  · exact slOp_comm_4 j hij
  · exact slOp_comm_567 i j h5 hij

lemma slOp_comm (i j : Fin 8) :
    ⁅slOp i, slOp j⁆ = matToOp (slMat i * slMat j - slMat j * slMat i) := by
  change slOp i * slOp j - slOp j * slOp i = _
  rcases lt_trichotomy i j with h | rfl | h
  · exact slOp_comm_lt h
  · rw [sub_self (slOp i * slOp i)]; simp [matToOp]
  · have hneg : ∀ A : Mat3, matToOp (-A) = -matToOp A := fun A => by
      dsimp only [matToOp]
      simp only [Matrix.neg_apply]
      module
    have h1 : slOp i * slOp j - slOp j * slOp i = -(slOp j * slOp i - slOp i * slOp j) := by abel
    have h2 : slMat i * slMat j - slMat j * slMat i =
        -(slMat j * slMat i - slMat i * slMat j) := by abel
    rw [h1, slOp_comm_lt h, h2, hneg]

noncomputable def pbwLieHom : (ℂ ⊗[ℝ] G) →ₗ⁅ℂ⁆ Module.End ℂ PMod where
  toFun u := matToOp (toMat u)
  map_add' u v := by simp only [map_add, matToOp, Matrix.add_apply, add_smul]; abel
  map_smul' c u := by
    dsimp only [matToOp]
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module
  map_lie' {u v} := by
    have hlin_add : ∀ A B : Mat3, matToOp (A + B) = matToOp A + matToOp B := fun A B => by
      simp only [matToOp, Matrix.add_apply, add_smul]; abel
    have hlin_smul : ∀ (c : ℂ) (A : Mat3), matToOp (c • A) = c • matToOp A := fun c A => by
      dsimp only [matToOp]; simp only [Matrix.smul_apply, smul_eq_mul]; module
    have hbas : ∀ i : Fin 8, matToOp (slMat i) = slOp i := fun i => by
      fin_cases i <;> (simp [matToOp, slMat]; try abel)
    rw [toMat_lie]
    set A := toMat u; set B := toMat v
    have hA : A = ∑ i : Fin 8,
        (![A 0 0, A 0 0 + A 1 1, A 0 1, A 1 2, A 0 2, A 1 0, A 2 1, A 2 0] : Fin 8 → ℂ) i •
          slMat i := by
      simpa [Fin.sum_univ_eight, add_assoc] using slMat_decomp (toMat_trace u)
    have hB : B = ∑ j : Fin 8,
        (![B 0 0, B 0 0 + B 1 1, B 0 1, B 1 2, B 0 2, B 1 0, B 2 1, B 2 0] : Fin 8 → ℂ) j •
          slMat j := by
      simpa [Fin.sum_univ_eight, add_assoc] using slMat_decomp (toMat_trace v)
    have hmap : ∀ d : Fin 8 → ℂ,
        matToOp (∑ i : Fin 8, d i • slMat i) = ∑ i : Fin 8, d i • slOp i := fun d => by
      simp [Fin.sum_univ_eight, hlin_add, hlin_smul, hbas]
    conv_lhs => rw [hA, hB]
    conv_rhs => rw [hA, hB]
    have hlie_sum : ∀ (d e : Fin 8 → ℂ),
        ⁅∑ i : Fin 8, d i • slOp i, ∑ j : Fin 8, e j • slOp j⁆ =
          ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • ⁅slOp i, slOp j⁆ := fun d e => by
      change (∑ i, d i • slOp i) * (∑ j, e j • slOp j) -
        (∑ j, e j • slOp j) * (∑ i, d i • slOp i) = _
      have hl : (∑ i : Fin 8, d i • slOp i) * (∑ j : Fin 8, e j • slOp j) =
          ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • (slOp i * slOp j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hr : (∑ j : Fin 8, e j • slOp j) * (∑ i : Fin 8, d i • slOp i) =
          ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • (slOp j * slOp i) := by
        rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (e j) (d i)]
      rw [hl, hr]
      exact LinearMap.ext fun m => by
        simp [LinearMap.sub_apply, LinearMap.sum_apply, smul_sub]
    have hmat_sum : ∀ (d e : Fin 8 → ℂ),
        (∑ i : Fin 8, d i • slMat i) * (∑ j : Fin 8, e j • slMat j) -
          (∑ j : Fin 8, e j • slMat j) * (∑ i : Fin 8, d i • slMat i) =
          ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • (slMat i * slMat j - slMat j * slMat i) :=
      fun d e => by
        have hl : (∑ i : Fin 8, d i • slMat i) * (∑ j : Fin 8, e j • slMat j) =
            ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • (slMat i * slMat j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hr : (∑ j : Fin 8, e j • slMat j) * (∑ i : Fin 8, d i • slMat i) =
            ∑ i : Fin 8, ∑ j : Fin 8, (d i * e j) • (slMat j * slMat i) := by
          rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (e j) (d i)]
        rw [hl, hr]
        ext p q
        simp [smul_sub]
    have hmap_sum : ∀ (f : Fin 8 → Mat3), matToOp (∑ x : Fin 8, f x) = ∑ x : Fin 8, matToOp (f x) :=
      fun f => by simp only [Fin.sum_univ_eight, hlin_add]
    rw [hmap, hmap, hlie_sum, hmat_sum, hmap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmap_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hlin_smul, slOp_comm]

noncomputable def pbwAlgHom : UG →ₐ[ℂ] Module.End ℂ PMod :=
  UniversalEnvelopingAlgebra.lift ℂ pbwLieHom

noncomputable def evalPBW : UG →ₗ[ℂ] PMod where
  toFun u := pbwAlgHom u (mono (0, 0, 0))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma vermaIdeal_le_ker_evalPBW :
    (vermaIdeal kSub hSub posSet lamW2).restrictScalars ℂ ≤ LinearMap.ker evalPBW := by
  intro u hu
  change pbwAlgHom u (mono (0, 0, 0)) = 0
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, ha, hb])
    (fun w a _ ha => by change pbwAlgHom (w * a) _ = 0; simp [map_mul, ha]) hu
  rintro _ (⟨z, rfl⟩ | ⟨α, ⟨r, s, hrs, rfl⟩, x, hx, rfl⟩)
  · simp only [map_sub, pbwAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
      AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.sub_apply, sub_eq_zero,
      pbwLieHom, LieHom.coe_mk, toMat_tmul, one_smul]
    have htr : z.1.1.1 0 0 + z.1.1.1 1 1 + z.1.1.1 2 2 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_three] using z.1.1.2.1
    have hd : z.1.1.1 |> MatIsDiag := z.2
    have h01 := hd 0 1 (by omega); have h10 := hd 1 0 (by omega)
    have h02 := hd 0 2 (by omega); have h20 := hd 2 0 (by omega)
    have h12 := hd 1 2 (by omega); have h21 := hd 2 1 (by omega)
    have hz2 : z.1.1.1 0 0 + z.1.1.1 1 1 = -z.1.1.1 2 2 := by linear_combination htr
    simp [matToOp, LieSubalgebra.coe_incl, h01, h10, h02, h20, h12, h21, hz2, slOp,
      linOnP_mono, lamW2]
  · rw [rootSpace_eq_span (ne_of_lt hrs) x hx, map_smul, map_smul, LinearMap.smul_apply,
      pbwAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
    suffices pbwLieHom (eVec r s) (mono (0, 0, 0)) = 0 by simp [this]
    simp only [pbwLieHom, LieHom.coe_mk, toMat_eVec (ne_of_lt hrs)]
    rcases (show (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 1 ∧ s = 2) by omega) with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [matToOp, slOp, linOnP_mono]

noncomputable def psiMap : MMod →ₗ[ℂ] PMod :=
  Submodule.liftQ ((vermaIdeal kSub hSub posSet lamW2).restrictScalars ℂ) evalPBW
    vermaIdeal_le_ker_evalPBW

lemma psiMap_smul (u : UG) (m : MMod) : psiMap (u • m) = pbwAlgHom u (psiMap m) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change pbwAlgHom (u * a) _ = pbwAlgHom u (pbwAlgHom a _)
  simp [map_mul]

lemma psiMap_vHW : psiMap vHW = mono (0, 0, 0) := by
  change pbwAlgHom 1 _ = _; simp

lemma pbwMonomial_negY (a : Fin 3 → ℕ) :
    pbwMonomial negY a =
      UniversalEnvelopingAlgebra.ι ℂ (negY 0) ^ a 0 *
        UniversalEnvelopingAlgebra.ι ℂ (negY 1) ^ a 1 *
        UniversalEnvelopingAlgebra.ι ℂ (negY 2) ^ a 2 := by
  simp [pbwMonomial, List.finRange_succ, mul_assoc]

lemma psiMap_pbw (a : Fin 3 → ℕ) :
    psiMap (pbwMonomial negY a • vHW) = mono (a 0, a 1, a 2) := by
  rw [pbwMonomial_negY, psiMap_smul, psiMap_vHW, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hf0 : pbwAlgHom (UniversalEnvelopingAlgebra.ι ℂ (negY 0)) = slOp 5 := by
    simp [pbwAlgHom, pbwLieHom, negY, toMat_eVec (by omega : (1 : Fin 3) ≠ 0),
      matToOp]
  have hf1 : pbwAlgHom (UniversalEnvelopingAlgebra.ι ℂ (negY 1)) = slOp 6 := by
    simp [pbwAlgHom, pbwLieHom, negY, toMat_eVec (by omega : (2 : Fin 3) ≠ 1),
      matToOp]
  have hf2 : pbwAlgHom (UniversalEnvelopingAlgebra.ι ℂ (negY 2)) = slOp 7 := by
    simp [pbwAlgHom, pbwLieHom, negY, toMat_eVec (by omega : (2 : Fin 3) ≠ 0),
      matToOp]
  rw [hf0, hf1, hf2]
  have step2 : ∀ n : ℕ, (slOp 7 ^ n) (mono (0, 0, 0)) = mono (0, 0, n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [slOp, linOnP_mono]
  have step1 : ∀ n c : ℕ, (slOp 6 ^ n) (mono (0, 0, c)) = mono (0, n, c) := by
    intro n c; induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      simp [slOp, linOnP_mono]
  have step0 : ∀ n b c : ℕ, (slOp 5 ^ n) (mono (0, b, c)) = mono (n, b, c) := by
    intro n b c; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [slOp, linOnP_mono]
  simp only [Module.End.mul_apply, step2, step1, step0]

/-- Inverse `ℂ`-linear map `Φ : P → M(ω_2)` sending `mono (a, b, c)` to `Y_0^a Y_1^b Y_2^c v_λ`. -/
noncomputable def phiPBW : PMod →ₗ[ℂ] MMod :=
  Finsupp.lsum ℂ fun e =>
    LinearMap.toSpanSingleton ℂ MMod (pbwMonomial negY ![e.1, e.2.1, e.2.2] • vHW)

lemma phiPBW_mono (a b c : ℕ) :
    phiPBW (mono (a, b, c)) = pbwMonomial negY ![a, b, c] • vHW := by
  simp [phiPBW, mono]

/-- The `ℂ`-linear PBW contraction `φ̃_2 : M(ω_2) → M(ω_2)` multiplying `mono (a, b, c)` by
`2^{a + b}` (since `Y_0, Y_1 ∈ p_ℂ` are noncompact and `Y_2 ∈ k_ℂ` is compact). -/
noncomputable def scaleP : PMod →ₗ[ℂ] PMod :=
  linOnP fun ⟨a, b, c⟩ => ((2 : ℂ) ^ (a + b)) • mono (a, b, c)

noncomputable def phiTilde2 : MMod →ₗ[ℂ] MMod :=
  phiPBW.comp (scaleP.comp psiMap)

lemma isInduced_phiTilde2 :
    IsInducedContraction kSub hSub posSet lamW2 phi2 negY phiTilde2 := by
  intro a
  obtain ⟨h0, h1, h2⟩ := phi2_baseChange_negY
  simp only [phiTilde2, LinearMap.comp_apply, psiMap_pbw, scaleP, linOnP_mono, map_smul,
    phiPBW_mono]
  have ha : (![a 0, a 1, a 2] : Fin 3 → ℕ) = a := by ext i; fin_cases i <;> rfl
  rw [ha]
  have hpbw : pbwMonomial (fun i => (phi2.toLinearMap.baseChange ℂ) (negY i)) a =
      (2 : ℂ) ^ (a 0 + a 1) • pbwMonomial negY a := by
    simp only [pbwMonomial, List.finRange_succ, List.finRange_zero, List.map, List.prod_cons,
      List.prod_nil, mul_one, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2,
      map_smul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, add_comm (a 1) (a 0),
      ← mul_assoc]
  rw [hpbw, ← IsScalarTower.smul_assoc]

/-! ### Section 8: Exact identification `N(ω_2) = ker π`, finite quotient, and disproof -/

lemma negY_lie :
    ⁅negY 1, negY 0⁆ = negY 2 ∧ ⁅negY 2, negY 0⁆ = 0 ∧ ⁅negY 2, negY 1⁆ = 0 := by
  have h0 : toMat (negY 0) = Matrix.single 1 0 1 := toMat_eVec (by omega)
  have h1 : toMat (negY 1) = Matrix.single 2 1 1 := toMat_eVec (by omega)
  have h2 : toMat (negY 2) = Matrix.single 2 0 1 := toMat_eVec (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> apply toMat_injective
  · rw [toMat_lie, h1, h0, h2]
    ext r s; fin_cases r <;> fin_cases s <;> simp
  · rw [toMat_lie, map_zero, h2, h0]
    ext r s; fin_cases r <;> fin_cases s <;> simp
  · rw [toMat_lie, map_zero, h2, h1]
    ext r s; fin_cases r <;> fin_cases s <;> simp

lemma complex_decomp (u : ℂ ⊗[ℝ] G) :
    u = ((-I / 2) * (toMat u 0 0 - toMat u 1 1)) • ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z0.1) +
      ((I / 2) * toMat u 2 2) • ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z1.1) +
      toMat u 0 1 • eVec 0 1 + toMat u 1 2 • eVec 1 2 + toMat u 0 2 • eVec 0 2 +
      toMat u 1 0 • negY 0 + toMat u 2 1 • negY 1 + toMat u 2 0 • negY 2 := by
  apply toMat_injective
  have htr : toMat u 0 0 + toMat u 1 1 + toMat u 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using toMat_trace u
  have h00 : toMat u 0 0 = -toMat u 1 1 - toMat u 2 2 := by linear_combination htr
  have hn0 : toMat (negY 0) = Matrix.single 1 0 1 := toMat_eVec (by omega)
  have hn1 : toMat (negY 1) = Matrix.single 2 1 1 := toMat_eVec (by omega)
  have hn2 : toMat (negY 2) = Matrix.single 2 0 1 := toMat_eVec (by omega)
  simp only [map_add, map_smul, toMat_tmul, one_smul, hn0, hn1, hn2,
    toMat_eVec (by omega : (0 : Fin 3) ≠ 1), toMat_eVec (by omega : (1 : Fin 3) ≠ 2),
    toMat_eVec (by omega : (0 : Fin 3) ≠ 2)]
  ext p q
  fin_cases p <;> fin_cases q <;>
    (simp [z0, z1, h0k, h1k, bVec, bMat, LieSubalgebra.coe_incl, h00]
     try (ring_nf; try simp [Complex.I_sq]; try ring))

lemma phiPBW_mono_smul (a b c : ℕ) (r : ℂ) :
    phiPBW (Finsupp.single (a, b, c) r) = r • phiPBW (mono (a, b, c)) := by
  rw [show Finsupp.single (a, b, c) r = r • mono (a, b, c) by simp [mono], map_smul]

lemma phiPBW_surjective : ∀ m : MMod, m ∈ LinearMap.range phiPBW := by
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] G)
  have hlie_neg := negY_lie
  have hcomm : ∀ x y : ℂ ⊗[ℝ] G, ι x * ι y = ι y * ι x + ι ⁅x, y⁆ := fun x y => by
    have h : ⁅ι x, ι y⁆ = ι ⁅x, y⁆ := (ι.map_lie x y).symm
    rw [Ring.lie_def] at h
    exact eq_add_of_sub_eq' h
  have hc20 : ι (negY 2) * ι (negY 0) = ι (negY 0) * ι (negY 2) := by
    rw [hcomm, hlie_neg.2.1, map_zero, add_zero]
  have hc21 : ι (negY 2) * ι (negY 1) = ι (negY 1) * ι (negY 2) := by
    rw [hcomm, hlie_neg.2.2, map_zero, add_zero]
  have h20_pow : ∀ a : ℕ, ι (negY 2) * ι (negY 0) ^ a = ι (negY 0) ^ a * ι (negY 2) := by
    intro a; induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', ← mul_assoc, hc20, mul_assoc, ih, ← mul_assoc]
  have h21_pow : ∀ b : ℕ, ι (negY 2) * ι (negY 1) ^ b = ι (negY 1) ^ b * ι (negY 2) := by
    intro b; induction b with
    | zero => simp
    | succ b ih => rw [pow_succ', ← mul_assoc, hc21, mul_assoc, ih, ← mul_assoc]
  have h10_pow : ∀ a : ℕ,
      ι (negY 1) * ι (negY 0) ^ a =
        ι (negY 0) ^ a * ι (negY 1) + (a : ℂ) • (ι (negY 0) ^ (a - 1) * ι (negY 2)) := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc (ι (negY 0) ^ a),
        hcomm (negY 1) (negY 0), hlie_neg.1, mul_add, ← mul_assoc, ← pow_succ]
      cases a with
      | zero => simp
      | succ a =>
        simp only [Nat.add_sub_cancel, mul_assoc (ι (negY 0) ^ a), hc20, ← mul_assoc, ← pow_succ,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
  let R : Submodule ℂ MMod := LinearMap.range phiPBW
  have hmono_mem : ∀ a b c : ℕ, (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW ∈ R := by
    intro a b c
    exact ⟨mono (a, b, c), by rw [phiPBW_mono, pbwMonomial_negY]; rfl⟩
  have hY0 : ∀ w ∈ R, ι (negY 0) • w ∈ R := by
    rintro _ ⟨p, rfl⟩
    refine Finsupp.induction p (by simp) fun ⟨a, b, c⟩ r _ _ h1 h2 => ?_
    simp only [map_add, smul_add]
    refine R.add_mem ?_ h2
    rw [phiPBW_mono_smul, smul_comm, phiPBW_mono, pbwMonomial_negY, smul_smul]
    refine R.smul_mem r ?_
    have heq : ι (negY 0) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) =
        ι (negY 0) ^ (a + 1) * ι (negY 1) ^ b * ι (negY 2) ^ c := by
      rw [pow_succ']; simp only [mul_assoc]
    change (ι (negY 0) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c)) • vHW ∈ R
    rw [heq]; exact hmono_mem (a + 1) b c
  have hY2 : ∀ w ∈ R, ι (negY 2) • w ∈ R := by
    rintro _ ⟨p, rfl⟩
    refine Finsupp.induction p (by simp) fun ⟨a, b, c⟩ r _ _ _ h2 => ?_
    simp only [map_add, smul_add]
    refine R.add_mem ?_ h2
    rw [phiPBW_mono_smul, smul_comm, phiPBW_mono, pbwMonomial_negY, smul_smul]
    refine R.smul_mem r ?_
    have : ι (negY 2) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) =
        ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ (c + 1) := by
      calc ι (negY 2) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c)
          = (ι (negY 2) * ι (negY 0) ^ a) * ι (negY 1) ^ b * ι (negY 2) ^ c := by
            simp [mul_assoc]
        _ = ι (negY 0) ^ a * (ι (negY 2) * ι (negY 1) ^ b) * ι (negY 2) ^ c := by
            rw [h20_pow]; simp [mul_assoc]
        _ = ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ (c + 1) := by
            rw [h21_pow, pow_succ']; simp [mul_assoc]
    change (ι (negY 2) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c)) • vHW ∈ R
    rw [this]; exact hmono_mem a b (c + 1)
  have hY1 : ∀ w ∈ R, ι (negY 1) • w ∈ R := by
    rintro _ ⟨p, rfl⟩
    refine Finsupp.induction p (by simp) fun ⟨a, b, c⟩ r _ _ _ h2 => ?_
    simp only [map_add, smul_add]
    refine R.add_mem ?_ h2
    rw [phiPBW_mono_smul, smul_comm, phiPBW_mono, pbwMonomial_negY, smul_smul]
    refine R.smul_mem r ?_
    have : ι (negY 1) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) =
        ι (negY 0) ^ a * ι (negY 1) ^ (b + 1) * ι (negY 2) ^ c +
          (a : ℂ) • (ι (negY 0) ^ (a - 1) * ι (negY 1) ^ b * ι (negY 2) ^ (c + 1)) := by
      have hstep1 : ι (negY 1) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) =
          (ι (negY 1) * ι (negY 0) ^ a) * ι (negY 1) ^ b * ι (negY 2) ^ c := by
        simp only [mul_assoc]
      rw [hstep1, h10_pow, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
      congr 1
      · rw [pow_succ']; simp only [mul_assoc]
      · congr 1
        calc ι (negY 0) ^ (a - 1) * ι (negY 2) * ι (negY 1) ^ b * ι (negY 2) ^ c
            = ι (negY 0) ^ (a - 1) * (ι (negY 2) * ι (negY 1) ^ b) * ι (negY 2) ^ c := by
              simp only [mul_assoc]
          _ = ι (negY 0) ^ (a - 1) * ι (negY 1) ^ b * ι (negY 2) ^ (c + 1) := by
              rw [h21_pow, pow_succ']; simp only [mul_assoc]
    change (ι (negY 1) * (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c)) • vHW ∈ R
    rw [this, add_smul, smul_assoc]
    exact R.add_mem (hmono_mem a (b + 1) c) (R.smul_mem _ (hmono_mem (a - 1) b (c + 1)))
  -- Stability under Cartan and positive root vectors by induction on `a + b + 2 * c`
  have hH_vHW : ∀ z : hSub, ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) • vHW = lamW2 z • vHW := by
    intro z
    have hmem : ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) - algebraMap ℂ UG (lamW2 z) ∈
        vermaIdeal kSub hSub posSet lamW2 :=
      Submodule.subset_span (Or.inl ⟨z, rfl⟩)
    have hq : (Submodule.Quotient.mk
        (ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) - algebraMap ℂ UG (lamW2 z)) : MMod) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hmem
    rw [Submodule.Quotient.mk_sub, sub_eq_zero] at hq
    calc ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) • vHW
        = Submodule.Quotient.mk (ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1)) := by
          change Submodule.Quotient.mk (_ * 1) = _; rw [mul_one]
      _ = lamW2 z • vHW := by
          rw [hq, Algebra.algebraMap_eq_smul_one]; rfl
  have hE_vHW : ∀ r s : Fin 3, r < s → ι (eVec r s) • vHW = 0 := by
    intro r s hrs
    have hmem : ι (eVec r s) ∈ vermaIdeal kSub hSub posSet lamW2 :=
      Submodule.subset_span (Or.inr ⟨rootFun r s, ⟨r, s, hrs, rfl⟩,
        eVec r s, eVec_mem_rootSpace (ne_of_lt hrs), rfl⟩)
    change Submodule.Quotient.mk (ι (eVec r s) * 1) = 0
    rw [mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  have hspan8 : ∀ (v : MMod),
      (∀ z : hSub, ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) • v ∈ R) →
      (∀ r s : Fin 3, r < s → ι (eVec r s) • v ∈ R) →
      v ∈ R →
      ∀ u : ℂ ⊗[ℝ] G, ι u • v ∈ R := fun v hH hE hv u => by
    rw [complex_decomp u]
    repeat rw [map_add]
    repeat rw [add_smul]
    refine R.add_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem ?_ ?_)
      ?_) ?_) ?_) ?_) ?_) ?_ <;>
      (rw [map_smul, smul_assoc]; refine R.smul_mem _ ?_)
    · exact hH z0
    · exact hH z1
    · exact hE 0 1 (by omega)
    · exact hE 1 2 (by omega)
    · exact hE 0 2 (by omega)
    · exact hY0 v hv
    · exact hY1 v hv
    · exact hY2 v hv
  have hdeg : ∀ n : ℕ, ∀ a b c : ℕ, a + b + 2 * c ≤ n →
      (∀ z : hSub,
        ι ((1 : ℂ) ⊗ₜ[ℝ] kSub.incl z.1) •
          ((ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW) ∈ R) ∧
      (∀ r s : Fin 3, r < s →
        ι (eVec r s) •
          ((ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW) ∈ R) := by
    intro n
    induction n with
    | zero =>
      intro a b c hn
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp only [pow_zero, mul_one, one_smul]
      exact ⟨fun z => by rw [hH_vHW]; exact R.smul_mem _ (by simpa using hmono_mem 0 0 0),
        fun r s hrs => by rw [hE_vHW r s hrs]; exact R.zero_mem⟩
    | succ n ih =>
      intro a b c hn
      have step : ∀ (i : Fin 3) (a' b' c' : ℕ),
          a' + b' + 2 * c' ≤ n →
          ι (negY i) • ((ι (negY 0) ^ a' * ι (negY 1) ^ b' * ι (negY 2) ^ c') • vHW) =
            (ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW →
          (∀ u : ℂ ⊗[ℝ] G, ι u • ((ι (negY 0) ^ a' * ι (negY 1) ^ b' * ι (negY 2) ^ c') • vHW) ∈ R →
            ι ⁅u, negY i⁆ • ((ι (negY 0) ^ a' * ι (negY 1) ^ b' * ι (negY 2) ^ c') • vHW) ∈ R →
            ι u • ((ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW) ∈ R) := by
        intro i a' b' c' _ heq u hu hbr
        rw [← heq, smul_smul, hcomm u (negY i), add_smul, ← smul_smul]
        refine R.add_mem ?_ hbr
        fin_cases i
        · exact hY0 _ hu
        · exact hY1 _ hu
        · exact hY2 _ hu
      have hall_lie : ∀ (u : ℂ ⊗[ℝ] G) (a' b' c' : ℕ), a' + b' + 2 * c' ≤ n →
          ι u • ((ι (negY 0) ^ a' * ι (negY 1) ^ b' * ι (negY 2) ^ c') • vHW) ∈ R :=
        fun u a' b' c' hn' => hspan8 _ (ih a' b' c' hn').1 (ih a' b' c' hn').2
          (hmono_mem a' b' c') u
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · rcases Nat.eq_zero_or_pos c with rfl | hc
          · exact ih 0 0 0 (by omega)
          · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
            have hn' : 0 + 0 + 2 * c' ≤ n := by omega
            have heq : ι (negY 2) • ((ι (negY 0) ^ 0 * ι (negY 1) ^ 0 * ι (negY 2) ^ c') • vHW) =
                (ι (negY 0) ^ 0 * ι (negY 1) ^ 0 * ι (negY 2) ^ (c' + 1)) • vHW := by
              simp [smul_smul, pow_succ']
            exact ⟨fun z => step 2 0 0 c' hn' heq _ (hall_lie _ 0 0 c' hn') (hall_lie _ 0 0 c' hn'),
              fun r s _ => step 2 0 0 c' hn' heq _ (hall_lie _ 0 0 c' hn') (hall_lie _ 0 0 c' hn')⟩
        · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
          have hn' : 0 + b' + 2 * c ≤ n := by omega
          have heq : ι (negY 1) • ((ι (negY 0) ^ 0 * ι (negY 1) ^ b' * ι (negY 2) ^ c) • vHW) =
              (ι (negY 0) ^ 0 * ι (negY 1) ^ (b' + 1) * ι (negY 2) ^ c) • vHW := by
            simp [smul_smul, pow_succ', ← mul_assoc]
          exact ⟨fun z => step 1 0 b' c hn' heq _ (hall_lie _ 0 b' c hn') (hall_lie _ 0 b' c hn'),
            fun r s _ => step 1 0 b' c hn' heq _ (hall_lie _ 0 b' c hn') (hall_lie _ 0 b' c hn')⟩
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
        have hn' : a' + b + 2 * c ≤ n := by omega
        have heq : ι (negY 0) • ((ι (negY 0) ^ a' * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW) =
            (ι (negY 0) ^ (a' + 1) * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW := by
          simp [smul_smul, pow_succ', ← mul_assoc]
        exact ⟨fun z => step 0 a' b c hn' heq _ (hall_lie _ a' b c hn') (hall_lie _ a' b c hn'),
          fun r s _ => step 0 a' b c hn' heq _ (hall_lie _ a' b c hn') (hall_lie _ a' b c hn')⟩
  have hlie_R : ∀ u : ℂ ⊗[ℝ] G, ∀ w ∈ R, ι u • w ∈ R := by
    intro u
    have hmono_u : ∀ a b c : ℕ,
        ι u • ((ι (negY 0) ^ a * ι (negY 1) ^ b * ι (negY 2) ^ c) • vHW) ∈ R := by
      intro a b c
      have hd := hdeg (a + b + 2 * c) a b c le_rfl
      exact hspan8 _ hd.1 hd.2 (hmono_mem a b c) u
    rintro _ ⟨p, rfl⟩
    refine Finsupp.induction p (by simp) fun ⟨a, b, c⟩ r _ _ _ h2 => ?_
    simp only [map_add, smul_add]
    refine R.add_mem ?_ h2
    rw [phiPBW_mono_smul, smul_comm, phiPBW_mono, pbwMonomial_negY]
    exact R.smul_mem r (hmono_u a b c)
  -- Subalgebra of `UG` stabilizing `R` contains `ι(g_ℂ)`, hence is `⊤`
  let A : Subalgebra ℂ UG :=
    { carrier := {x | ∀ w ∈ R, x • w ∈ R}
      one_mem' := fun w hw => by simpa using hw
      mul_mem' := fun {x y} hx hy w hw => by rw [mul_smul]; exact hx _ (hy _ hw)
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {x y} hx hy w hw => by rw [add_smul]; exact R.add_mem (hx _ hw) (hy _ hw)
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; exact R.smul_mem c hw }
  have hAtop : A = ⊤ := by
    let _ : LieRing A := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ A := LieAlgebra.ofAssociativeAlgebra
    let f : (ℂ ⊗[ℝ] G) →ₗ⁅ℂ⁆ A :=
      { toFun := fun u => ⟨ι u, hlie_R u⟩
        map_add' := fun u v => Subtype.ext (map_add ι u v)
        map_smul' := fun c u => Subtype.ext (map_smul ι c u)
        map_lie' := fun {u v} => Subtype.ext (ι.map_lie u v) }
    let F : UG →ₐ[ℂ] A := UniversalEnvelopingAlgebra.lift ℂ f
    have hcomp : A.val.comp F = AlgHom.id ℂ UG :=
      (UniversalEnvelopingAlgebra.lift ℂ).symm.injective (LieHom.ext fun u => by
        change A.val ((UniversalEnvelopingAlgebra.lift ℂ f)
          (UniversalEnvelopingAlgebra.ι ℂ u)) = UniversalEnvelopingAlgebra.ι ℂ u
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl)
    rw [eq_top_iff]
    intro x _
    have hx : A.val (F x) = x := AlgHom.congr_fun hcomp x
    rw [← hx]; exact (F x).2
  intro m
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hxA : x ∈ A := hAtop ▸ Algebra.mem_top
  have hmem := hxA vHW (by simpa using hmono_mem 0 0 0)
  have hxv : x • vHW = Submodule.Quotient.mk x := by
    change Submodule.Quotient.mk (x * 1) = _; rw [mul_one]
  rwa [hxv] at hmem

lemma psiMap_injective : Function.Injective psiMap := by
  have hleft : ∀ p : PMod, psiMap (phiPBW p) = p := fun p =>
    Finsupp.induction p (by simp) fun ⟨a, b, c⟩ r _ _ _ h2 => by
      rw [map_add, map_add, h2, phiPBW_mono_smul, map_smul, phiPBW_mono, psiMap_pbw]
      simp [mono]
  intro m1 m2 heq
  obtain ⟨p1, rfl⟩ := phiPBW_surjective m1
  obtain ⟨p2, rfl⟩ := phiPBW_surjective m2
  rw [hleft, hleft] at heq
  rw [heq]

lemma proper_submodule_coeff_zero (S : Submodule UG MMod) (hS : S ≠ ⊤) (m : S) :
    psiMap m.1 (0, 0, 0) = 0 := by
  by_contra hne
  -- Element `hRho = H_1 + H_2` in `ℂ ⊗[ℝ] su(2, 1)` acting as `1 - (a + b + 2c)` on `mono (a,b,c)`
  let hRho : ℂ ⊗[ℝ] G := (-I / 2) ⊗ₜ[ℝ] kSub.incl z0.1 + (-I / 2) ⊗ₜ[ℝ] kSub.incl z1.1
  let uRho : UG := UniversalEnvelopingAlgebra.ι ℂ hRho
  have hopRho : ∀ e : Exp3,
      pbwAlgHom uRho (mono e) = (1 - ((e.1 + e.2.1 + 2 * e.2.2 : ℕ) : ℂ)) • mono e := by
    rintro ⟨a, b, c⟩
    have hmat : toMat hRho = Matrix.single 0 0 1 - Matrix.single 2 2 1 := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        (simp [hRho, toMat_tmul, z0, z1, h0k, h1k, bVec, bMat, LieSubalgebra.coe_incl]
         try (ring_nf; simp [Complex.I_sq]))
    have hop : pbwAlgHom uRho = slOp 0 + slOp 1 := by
      simp only [uRho, pbwAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply, pbwLieHom,
        LieHom.coe_mk, hmat]
      simp [matToOp]
    rw [hop, LinearMap.add_apply]
    simp only [slOp, linOnP_mono, ← add_smul]
    congr 1; push_cast; ring
  have hshift : ∀ (k : ℕ) (p : PMod) (e : Exp3),
      (pbwAlgHom (uRho - algebraMap ℂ UG (1 - (k : ℂ))) p) e =
        ((k : ℂ) - ((e.1 + e.2.1 + 2 * e.2.2 : ℕ) : ℂ)) * p e := by
    intro k p e
    refine Finsupp.induction p (by simp) fun e' r _ _ _ h2 => ?_
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, mul_add, h2]
    congr 1
    rw [show Finsupp.single e' r = r • mono e' by simp [mono], map_smul, map_sub, AlgHom.commutes,
      LinearMap.sub_apply, Module.algebraMap_end_apply, hopRho, ← sub_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hee : e' = e
    · subst hee; ring
    · simp [mono, hee]
  -- Kill every nonzero degree `e.1 + e.2.1 + 2 * e.2.2 > 0` in the support of `psiMap m.1`
  have hkill : ∀ (F : Finset Exp3) (w : MMod),
      w ∈ S → (psiMap w).support ⊆ insert (0, 0, 0) F → psiMap w (0, 0, 0) ≠ 0 →
      ∃ w0 ∈ S, psiMap w0 = mono (0, 0, 0) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      intro w hw hsupp h0
      let c := psiMap w (0, 0, 0)
      refine ⟨algebraMap ℂ UG c⁻¹ • w, S.smul_mem _ hw, ?_⟩
      rw [psiMap_smul, AlgHom.commutes, Module.algebraMap_end_apply]
      ext e
      by_cases he : e = (0, 0, 0)
      · subst he; simp [mono, c, inv_mul_cancel₀ h0]
      · have hpe : psiMap w e = 0 := by
          by_contra hne'
          have := hsupp (Finsupp.mem_support_iff.mpr hne')
          simp [he] at this
        simp [mono, he, hpe]
    | insert d F _ ih =>
      intro w hw hsupp h0
      by_cases hd0 : d = (0, 0, 0)
      · subst hd0
        exact ih w hw (by simpa [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using hsupp)
          h0
      · let k : ℕ := d.1 + d.2.1 + 2 * d.2.2
        have hk : 0 < k := by
          rcases d with ⟨a, b, c⟩
          change 0 < a + b + 2 * c
          simp only [Prod.mk.injEq] at hd0
          omega
        let w' : MMod := (uRho - algebraMap ℂ UG (1 - (k : ℂ))) • w
        refine ih w' (S.smul_mem _ hw) (fun e he => ?_) ?_
        · rw [Finsupp.mem_support_iff, psiMap_smul, hshift] at he
          have hpe : e ∈ (psiMap w).support :=
            Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul he)
          have hed : e ≠ d := fun h => he (by subst h; simp [k])
          rcases Finset.mem_insert.mp (hsupp hpe) with rfl | hrest
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hrest).resolve_left hed)
        · rw [psiMap_smul, hshift]
          simp only [Nat.add_zero, Nat.mul_zero, Nat.cast_zero, sub_zero]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) h0
  obtain ⟨w0, hw0S, hw0eq⟩ := hkill (psiMap m.1).support m.1 m.2 (Finset.subset_insert _ _) hne
  have hvS : vHW ∈ S := by
    have : w0 = vHW := psiMap_injective (hw0eq.trans psiMap_vHW.symm)
    rwa [← this]
  apply hS
  rw [eq_top_iff]
  intro x _
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hux : u • vHW = Submodule.Quotient.mk u := by
    change Submodule.Quotient.mk (u * 1) = _; rw [mul_one]
  exact hux ▸ S.smul_mem u hvS

lemma maximalSubmodule_eq_kerPi : NSub = kerPi := by
  have hN_proper : NSub ≠ ⊤ := by
    let Zc : Submodule ℂ MMod :=
      { carrier := {m | psiMap m (0, 0, 0) = 0}
        zero_mem' := by change psiMap 0 (0, 0, 0) = 0; simp
        add_mem' := fun {a b} ha hb => by
          change psiMap (a + b) (0, 0, 0) = 0; rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
        smul_mem' := fun c a ha => by
          change psiMap (c • a) (0, 0, 0) = 0; rw [map_smul, Finsupp.smul_apply, ha, smul_zero] }
    have hle : NSub.restrictScalars ℂ ≤ Zc := by
      change (sSup {S : Submodule UG MMod | S ≠ ⊤}).restrictScalars ℂ ≤ Zc
      rw [Submodule.restrictScalars_sSup]
      refine sSup_le ?_
      rintro _ ⟨S, hS, rfl⟩ m hm
      exact proper_submodule_coeff_zero S hS ⟨m, hm⟩
    intro htop
    have h0 : psiMap vHW (0, 0, 0) = 0 := hle (show vHW ∈ NSub from htop ▸ Submodule.mem_top)
    rw [psiMap_vHW] at h0
    simp [mono] at h0
  have hker_ne_top : kerPi ≠ ⊤ := fun htop => by
    have : vHW ∈ kerPi := htop ▸ Submodule.mem_top
    change piMap vHW = 0 at this
    rw [piMap_vHW] at this
    have := congr_fun this 2
    simp [u0Vec] at this
  have hker_le : kerPi ≤ NSub := le_sSup hker_ne_top
  refine le_antisymm ?_ hker_le
  by_contra hnot
  obtain ⟨m, hmN, hmK⟩ : ∃ m ∈ NSub, m ∉ kerPi := Set.not_subset.mp hnot
  let W : Submodule ℂ (Fin 3 → ℂ) := Submodule.map piMap (NSub.restrictScalars ℂ)
  have hu0 : u0Vec ∈ W := by
    refine dual_simple W ?_ ⟨m, hmN, rfl⟩ hmK
    rintro u _ ⟨x, hx, rfl⟩
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ u • x, NSub.smul_mem _ hx, ?_⟩
    rw [piMap_smul, dualAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rcases hu0 with ⟨x, hxN, hxpi⟩
  have hv_sub : vHW - x ∈ kerPi := by
    change piMap (vHW - x) = 0
    rw [map_sub, piMap_vHW, hxpi, sub_self]
  have hvN : vHW ∈ NSub := by
    simpa using NSub.add_mem (hker_le hv_sub) hxN
  apply hN_proper
  rw [eq_top_iff]
  intro y _
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have huy : u • vHW = Submodule.Quotient.mk u := by
    change Submodule.Quotient.mk (u * 1) = _; rw [mul_one]
  exact huy ▸ NSub.smul_mem u hvN

lemma finite_quotient : Module.Finite ℂ (MMod ⧸ NSub) := by
  have hsurj : Function.Surjective
      (Submodule.liftQ (NSub.restrictScalars ℂ) piMap (by
        rw [maximalSubmodule_eq_kerPi]; intro m hm; exact hm)) := by
    intro w
    obtain ⟨m, rfl⟩ := piMap_surjective w
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  let f : (MMod ⧸ NSub) →ₗ[ℂ] (Fin 3 → ℂ) :=
    Submodule.liftQ (NSub.restrictScalars ℂ) piMap (by
      rw [maximalSubmodule_eq_kerPi]; intro m hm; exact hm)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hm : m ∈ kerPi := hq
    rw [← maximalSubmodule_eq_kerPi] at hm
    exact (Submodule.Quotient.mk_eq_zero NSub).mpr hm
  exact Module.Finite.equiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

end Mathoverflow204339

open Mathoverflow204339 OMA.S_mo_204339 in
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204339.main) := by
  intro hall
  let _ : LieRing UG := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ UG := LieAlgebra.ofAssociativeAlgebra
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] G)
  have hY0_mem : ι (negY 0) • vHW ∈ NSub := by
    rw [maximalSubmodule_eq_kerPi]
    change piMap (ι (negY 0) • vHW) = 0
    rw [piMap_smul, piMap_vHW, dualAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
      dualLieHom_apply, show toMat (negY 0) = Matrix.single 1 0 1 from toMat_eVec (by omega)]
    ext a
    fin_cases a <;> simp [u0Vec]
  let w : MMod := ι (negY 1) • (ι (negY 0) • vHW)
  have hw_mem : w ∈ NSub := NSub.smul_mem (ι (negY 1)) hY0_mem
  have hlie10 : ⁅negY 1, negY 0⁆ = negY 2 := negY_lie.1
  have hw_pbw :
      w = pbwMonomial negY ![1, 1, 0] • vHW + pbwMonomial negY ![0, 0, 1] • vHW := by
    have hmul : ι (negY 1) * ι (negY 0) = ι (negY 0) * ι (negY 1) + ι (negY 2) := by
      have h := ι.map_lie (negY 1) (negY 0)
      rw [hlie10, Ring.lie_def] at h
      exact eq_add_of_sub_eq' h.symm
    dsimp only [w]
    rw [← mul_smul, hmul, add_smul, pbwMonomial_negY, pbwMonomial_negY]
    simp [ι]
  have hphi_w :
      phiTilde2 w = (4 : ℂ) • w - (3 : ℂ) • (ι (negY 2) • vHW) := by
    obtain ⟨h0, h1, h2⟩ := phi2_baseChange_negY
    have h110 := isInduced_phiTilde2 ![1, 1, 0]
    have h001 := isInduced_phiTilde2 ![0, 0, 1]
    have hp110 : pbwMonomial (fun i => (phi2.toLinearMap.baseChange ℂ) (negY i)) ![1, 1, 0] =
        (4 : ℂ) • pbwMonomial negY ![1, 1, 0] := by
      simp only [pbwMonomial, List.finRange_succ, List.finRange_zero, List.map, List.prod_cons,
        List.prod_nil, mul_one, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one, pow_zero,
        h0, h1, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      norm_num
    have hp001 : pbwMonomial (fun i => (phi2.toLinearMap.baseChange ℂ) (negY i)) ![0, 0, 1] =
        pbwMonomial negY ![0, 0, 1] := by
      simp [pbwMonomial, List.finRange_succ, h2]
    have hm001 : pbwMonomial negY ![0, 0, 1] • vHW = ι (negY 2) • vHW := by
      simp [pbwMonomial_negY, ι]
    set x1 : MMod := pbwMonomial negY ![1, 1, 0] • vHW
    set x2 : MMod := ι (negY 2) • vHW
    have h4x1 : ((4 : ℂ) • pbwMonomial negY ![1, 1, 0]) • vHW = (4 : ℂ) • x1 :=
      smul_assoc (4 : ℂ) (pbwMonomial negY ![1, 1, 0]) vHW
    rw [hw_pbw, map_add, h110, h001, hp110, hp001, hm001]
    change ((4 : ℂ) • pbwMonomial negY ![1, 1, 0]) • vHW + x2 = (4 : ℂ) • (x1 + x2) - (3 : ℂ) • x2
    rw [h4x1, show (4 : ℂ) • (x1 + x2) - (3 : ℂ) • x2 =
      (4 : ℂ) • x1 + ((4 : ℂ) - (3 : ℂ)) • x2 by rw [smul_add, sub_smul]; abel]
    norm_num
  have hstab : phiTilde2 w ∈ NSub :=
    hall G kSub pSub isCartanDecomp_kp hSub hSub_isCartan hSub_map_isCartan posSet
      isPosRoots_posSet lamW2 finite_quotient 2 (by norm_num) phi2 isContraction_phi2
      3 negBeta negY isOrderedNegBasis_negY phiTilde2 isInduced_phiTilde2 w hw_mem
  rw [maximalSubmodule_eq_kerPi] at hstab hw_mem
  have hpi_stab : piMap (phiTilde2 w) = 0 := hstab
  have hpi_w : piMap w = 0 := hw_mem
  rw [hphi_w, map_sub, LinearMap.map_smul, LinearMap.map_smul, hpi_w, smul_zero, zero_sub,
    piMap_smul, piMap_vHW, dualAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply] at hpi_stab
  have h0 := congr_fun hpi_stab 0
  have hn2 : toMat (negY 2) = Matrix.single 2 0 1 := toMat_eVec (by omega)
  simp [dualLieHom_apply, hn2, u0Vec] at h0
