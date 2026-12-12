import OMAStatements.S_mo_195079
import Mathlib

/-!
# Disproof of MO 195079

Source: https://mathoverflow.net/questions/195079

We disprove the claim that every outer automorphism `[φ] ∈ Out(F_n)` geometric
with respect to a compact connected nonorientable surface with nonempty
boundary is also geometric with respect to some compact connected orientable
surface with nonempty boundary.

At `n = 4`, on the nonorientable surface `N_{4, 1}` (connected sum of four
real projective planes with one boundary component, `π₁(N_{4, 1}) ≅ F_4` and
boundary word `w₄ = (g₀² g₁² g₂² g₃²)⁻¹`), we compose four explicit Lickorish
generators of `Mod(N_{4, 1})`: two crosscap slides (`y₀, y₁`) and two crosscap
transpositions (`u₁, u₂`), setting `φ₀ = y₀ ∘ u₁ ∘ u₂ ∘ y₁`. Each generator
fixes `w₄` identically, so `φ₀` is geometric on `N_{4, 1}`. Its abelianization
matrix `M₀ ∈ GL_4(ℤ)` has `trace M₀ = 1`, `trace M₀⁻¹ = 3`,
`charpoly M₀ = (X - 1)(X³ + 2X - 1)`, and order `13` modulo `3`.

Every compact connected orientable surface with nonempty boundary and `π₁ ≅ F_4`
has `(g, m) ∈ {(2, 0), (1, 2), (0, 4)}`:
* `(2, 0)` (`S_{2, 1}`): a 2-step nilpotent homomorphism `F_4 →* Heis4Grp`
  forces `A J₄ Aᵀ = ±J₄`, hence `trace A⁻¹ = ±trace A`, contradicting `3 = ±1`.
* `(1, 2)` (`S_{1, 3}`): invariance of the 2-dimensional boundary homology
  subspace makes `A` block lower-triangular, forcing `charpoly M₀` to factor
  as a product of two quadratic polynomials, impossible over `ZMod 3` because
  `X³ + 2X - 1` is irreducible over `ZMod 3`.
* `(0, 4)` (`S_{0, 5}`): permuting the 5 boundary homology classes up to `±1`
  forces `A ^ 120 = 1` and hence `M₀ ^ 120 = 1`, contradicting
  `(M₀ mod 3) ^ 120 = (M₀ mod 3) ^ 3 ≠ 1`.
-/

namespace OMA.P_mo_195079

open OMA.S_mo_195079 Polynomial Matrix

/-! ### 1. Abelianization of `FreeGroup (Fin n)` and induced `ℤ`-matrices -/

private def abHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i (1 : ℤ))

private def ab (n : ℕ) (w : FreeGroup (Fin n)) : Fin n → ℤ :=
  Multiplicative.toAdd (abHom n w)

private lemma ab_one (n : ℕ) : ab n 1 = 0 := by
  simp [ab]

private lemma ab_mul (n : ℕ) (u v : FreeGroup (Fin n)) :
    ab n (u * v) = ab n u + ab n v := by
  simp [ab]

private lemma ab_inv (n : ℕ) (u : FreeGroup (Fin n)) :
    ab n u⁻¹ = -ab n u := by
  simp [ab]

private lemma ab_of (n : ℕ) (i : Fin n) :
    ab n (FreeGroup.of i) = Pi.single i (1 : ℤ) := by
  simp [ab, abHom]

private lemma ab_conj (n : ℕ) (g u : FreeGroup (Fin n)) :
    ab n (g * u * g⁻¹) = ab n u := by
  rw [ab_mul, ab_mul, ab_inv]
  abel

private lemma ab_comm (n : ℕ) (u v : FreeGroup (Fin n)) :
    ab n (OMA.S_mo_195079.comm u v) = 0 := by
  simp only [OMA.S_mo_195079.comm, ab_mul, ab_inv]
  abel

private def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

private lemma ab_signedPow (n : ℕ) (b : Bool) (u : FreeGroup (Fin n)) :
    ab n (signedPow b u) = boolSign b • ab n u := by
  cases b <;> simp [signedPow, boolSign, ab_inv]

private def abMat {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ab n (f (FreeGroup.of j)) i

private lemma ab_map {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (w : FreeGroup (Fin n)) :
    ab n (f w) = (abMat f).mulVec (ab n w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [ab_one]
  · intro j
    rw [ab_of]
    ext i
    simp [abMat, Matrix.mulVec_single]
  · intro j ih
    rw [map_inv, ab_inv, ab_inv, ih, Matrix.mulVec_neg]
  · intro u v ihu ihv
    rw [map_mul, ab_mul, ab_mul, ihu, ihv, Matrix.mulVec_add]

private lemma abMat_id (n : ℕ) : abMat (MonoidHom.id (FreeGroup (Fin n))) = 1 := by
  ext i j
  simp [abMat, ab_of, Pi.single_apply, Matrix.one_apply]

private lemma abMat_comp {n : ℕ}
    (g f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    abMat (g.comp f) = abMat g * abMat f := by
  ext i j
  have h := congr_fun (ab_map g (f (FreeGroup.of j))) i
  simpa [abMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

private lemma abMat_symm_mul {n : ℕ} (α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    abMat α.symm.toMonoidHom * abMat α.toMonoidHom = 1 := by
  have h : α.symm.toMonoidHom.comp α.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [← abMat_comp, h, abMat_id]

private lemma abMat_mul_symm {n : ℕ} (α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    abMat α.toMonoidHom * abMat α.symm.toMonoidHom = 1 := by
  have h : α.toMonoidHom.comp α.symm.toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [← abMat_comp, h, abMat_id]

private lemma abMat_conj_charpoly {n : ℕ}
    (α φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    (abMat ((α.trans φ).trans α.symm).toMonoidHom).charpoly =
      (abMat φ.toMonoidHom).charpoly := by
  have h : abMat ((α.trans φ).trans α.symm).toMonoidHom =
      abMat α.symm.toMonoidHom * abMat φ.toMonoidHom * abMat α.toMonoidHom := by
    change abMat ((α.symm.toMonoidHom.comp φ.toMonoidHom).comp α.toMonoidHom) = _
    rw [abMat_comp, abMat_comp]
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, abMat_mul_symm, one_mul]

private lemma abMat_conj_trace {n : ℕ}
    (α φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    Matrix.trace (abMat ((α.trans φ).trans α.symm).toMonoidHom) =
      Matrix.trace (abMat φ.toMonoidHom) := by
  have h : abMat ((α.trans φ).trans α.symm).toMonoidHom =
      abMat α.symm.toMonoidHom * abMat φ.toMonoidHom * abMat α.toMonoidHom := by
    change abMat ((α.symm.toMonoidHom.comp φ.toMonoidHom).comp α.toMonoidHom) = _
    rw [abMat_comp, abMat_comp]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, abMat_mul_symm, one_mul]

/-! ### 2. Explicit Lickorish generators and witness `φ0` on `N_{4, 1}` -/

private def g0 : FreeGroup (Fin 4) := FreeGroup.of 0
private def g1 : FreeGroup (Fin 4) := FreeGroup.of 1
private def g2 : FreeGroup (Fin 4) := FreeGroup.of 2
private def g3 : FreeGroup (Fin 4) := FreeGroup.of 3

private def w4 : FreeGroup (Fin 4) :=
  (g0 * g0) * (g1 * g1) * (g2 * g2) * (g3 * g3)

private def mkF4Hom (v0 v1 v2 v3 : FreeGroup (Fin 4)) :
    FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  FreeGroup.lift ![v0, v1, v2, v3]

private def mkMulEquiv (f g : FreeGroup (Fin 4) →* FreeGroup (Fin 4))
    (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) :
    FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  { toFun := f
    invFun := g
    left_inv := hl
    right_inv := hr
    map_mul' := f.map_mul }

private lemma ext_f4 (f g : FreeGroup (Fin 4) →* FreeGroup (Fin 4))
    (h0 : f g0 = g g0) (h1 : f g1 = g g1)
    (h2 : f g2 = g g2) (h3 : f g3 = g g3) : ∀ x, f x = g x := by
  have h : f = g := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  intro x
  exact congr_fun (congr_arg DFunLike.coe h) x

-- Crosscap transposition `u1` (swaps crosscaps 1 and 2)
private def u1Hom : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 (g1 * g1 * g2 * g1⁻¹ * g1⁻¹) g1 g3

private def u1Inv : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 g2 (g2⁻¹ * g2⁻¹ * g1 * g2 * g2) g3

private lemma u1_left : ∀ x, u1Inv (u1Hom x) = x :=
  ext_f4 (u1Inv.comp u1Hom) (MonoidHom.id _)
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])

private lemma u1_right : ∀ x, u1Hom (u1Inv x) = x :=
  ext_f4 (u1Hom.comp u1Inv) (MonoidHom.id _)
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [u1Hom, u1Inv, mkF4Hom, g0, g1, g2, g3])

private def u1Equiv : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  mkMulEquiv u1Hom u1Inv u1_left u1_right

-- Crosscap transposition `u2` (swaps crosscaps 2 and 3)
private def u2Hom : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 g1 (g2 * g2 * g3 * g2⁻¹ * g2⁻¹) g2

private def u2Inv : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 g1 g3 (g3⁻¹ * g3⁻¹ * g2 * g3 * g3)

private lemma u2_left : ∀ x, u2Inv (u2Hom x) = x :=
  ext_f4 (u2Inv.comp u2Hom) (MonoidHom.id _)
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])

private lemma u2_right : ∀ x, u2Hom (u2Inv x) = x :=
  ext_f4 (u2Hom.comp u2Inv) (MonoidHom.id _)
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [u2Hom, u2Inv, mkF4Hom, g0, g1, g2, g3]; group)

private def u2Equiv : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  mkMulEquiv u2Hom u2Inv u2_left u2_right

-- Lickorish Y-homeomorphism (crosscap slide) `y0` on crosscaps 0 and 1
private def y0Hom : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom (g0 * g1 * g1) (g1⁻¹ * g1⁻¹ * g0⁻¹ * g1⁻¹ * g0 * g1 * g1) g2 g3

private def y0Inv : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom (g0 * g0 * g1 * g1 * g0⁻¹) (g0 * g1⁻¹ * g0⁻¹) g2 g3

private lemma y0_left : ∀ x, y0Inv (y0Hom x) = x :=
  ext_f4 (y0Inv.comp y0Hom) (MonoidHom.id _)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3])

private lemma y0_right : ∀ x, y0Hom (y0Inv x) = x :=
  ext_f4 (y0Hom.comp y0Inv) (MonoidHom.id _)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [y0Hom, y0Inv, mkF4Hom, g0, g1, g2, g3])

private def y0Equiv : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  mkMulEquiv y0Hom y0Inv y0_left y0_right

-- Lickorish Y-homeomorphism (crosscap slide) `y1` on crosscaps 1 and 2
private def y1Hom : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 (g1 * g2 * g2) (g2⁻¹ * g2⁻¹ * g1⁻¹ * g2⁻¹ * g1 * g2 * g2) g3

private def y1Inv : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
  mkF4Hom g0 (g1 * g1 * g2 * g2 * g1⁻¹) (g1 * g2⁻¹ * g1⁻¹) g3

private lemma y1_left : ∀ x, y1Inv (y1Hom x) = x :=
  ext_f4 (y1Inv.comp y1Hom) (MonoidHom.id _)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3])

private lemma y1_right : ∀ x, y1Hom (y1Inv x) = x :=
  ext_f4 (y1Hom.comp y1Inv) (MonoidHom.id _)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3])
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3]; group)
    (by simp [y1Hom, y1Inv, mkF4Hom, g0, g1, g2, g3])

private def y1Equiv : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  mkMulEquiv y1Hom y1Inv y1_left y1_right

-- Our witness `φ0 = y0 ∘ u1 ∘ u2 ∘ y1`
private def φ0 : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  y1Equiv.trans (u2Equiv.trans (u1Equiv.trans y0Equiv))

private lemma u1_fixes_w4 : u1Equiv w4 = w4 := by
  change u1Hom w4 = w4
  simp only [w4, map_mul, u1Hom, mkF4Hom, g0, g1, g2, g3, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  group

private lemma u2_fixes_w4 : u2Equiv w4 = w4 := by
  change u2Hom w4 = w4
  simp only [w4, map_mul, u2Hom, mkF4Hom, g0, g1, g2, g3, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  group

private lemma y0_fixes_w4 : y0Equiv w4 = w4 := by
  change y0Hom w4 = w4
  simp only [w4, map_mul, y0Hom, mkF4Hom, g0, g1, g2, g3, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  group

private lemma y1_fixes_w4 : y1Equiv w4 = w4 := by
  change y1Hom w4 = w4
  simp only [w4, map_mul, y1Hom, mkF4Hom, g0, g1, g2, g3, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  group

private lemma φ0_fixes_w4 : φ0 w4 = w4 := by
  simp [φ0, y1_fixes_w4, u2_fixes_w4, u1_fixes_w4, y0_fixes_w4]

private lemma nonorientableBoundary_3_0 :
    nonorientableBoundary 3 0 0 = w4⁻¹ := by
  change nonorientableBoundary 3 0 (Fin.last 0) = w4⁻¹
  simp only [nonorientableBoundary, Fin.lastCases_last]
  have hfr4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  have hfr0 : List.finRange 0 = [] := rfl
  rw [hfr4, hfr0]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    w4, g0, g1, g2, g3, Fin.castAdd_zero, mul_assoc]
  rfl

private lemma φ0_isNonorientableGeometric : IsNonorientableGeometric 4 φ0 := by
  refine ⟨3, 0, rfl, MulEquiv.refl _, Equiv.refl _, fun _ => true, ?_⟩
  intro j
  fin_cases j
  refine ⟨1, ?_⟩
  simp [signedPow, nonorientableBoundary_3_0, φ0_fixes_w4]

/-! ### 3. Explicit abelianization matrices `M0`, `M0Inv`, and `M0.charpoly` -/

private def M0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     2, 0, 0, -1;
     0, 1, 0, 0;
     0, 2, -1, 0]

private def M0Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 2, -1;
     2, -1, 0, 0]

private lemma abMat_u1 :
    abMat u1Equiv.toMonoidHom = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
  ext i j
  change ab 4 (u1Hom (FreeGroup.of j)) i = _
  fin_cases j <;> fin_cases i <;>
    simp [u1Hom, mkF4Hom, g0, g1, g2, g3, ab_mul, ab_inv, ab_of]

private lemma abMat_u2 :
    abMat u2Equiv.toMonoidHom = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext i j
  change ab 4 (u2Hom (FreeGroup.of j)) i = _
  fin_cases j <;> fin_cases i <;>
    simp [u2Hom, mkF4Hom, g0, g1, g2, g3, ab_mul, ab_inv, ab_of]

private lemma abMat_y0 :
    abMat y0Equiv.toMonoidHom = !![1, 0, 0, 0; 2, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  change ab 4 (y0Hom (FreeGroup.of j)) i = _
  fin_cases j <;> fin_cases i <;>
    simp [y0Hom, mkF4Hom, g0, g1, g2, g3, ab_mul, ab_inv, ab_of]

private lemma abMat_y1 :
    abMat y1Equiv.toMonoidHom = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 2, -1, 0; 0, 0, 0, 1] := by
  ext i j
  change ab 4 (y1Hom (FreeGroup.of j)) i = _
  fin_cases j <;> fin_cases i <;>
    simp [y1Hom, mkF4Hom, g0, g1, g2, g3, ab_mul, ab_inv, ab_of]

private lemma abMat_φ0 : abMat φ0.toMonoidHom = M0 := by
  have h : φ0.toMonoidHom =
      y0Equiv.toMonoidHom.comp (u1Equiv.toMonoidHom.comp
        (u2Equiv.toMonoidHom.comp y1Equiv.toMonoidHom)) := rfl
  rw [h, abMat_comp, abMat_comp, abMat_comp, abMat_y0, abMat_u1, abMat_u2, abMat_y1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma M0_mul_M0Inv : M0 * M0Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma abMat_φ0_symm : abMat φ0.symm.toMonoidHom = M0Inv := by
  have h1 : abMat φ0.symm.toMonoidHom * M0 = 1 := by
    rw [← abMat_φ0, abMat_symm_mul]
  calc abMat φ0.symm.toMonoidHom
      = abMat φ0.symm.toMonoidHom * (M0 * M0Inv) := by rw [M0_mul_M0Inv, mul_one]
    _ = (abMat φ0.symm.toMonoidHom * M0) * M0Inv := by rw [Matrix.mul_assoc]
    _ = M0Inv := by rw [h1, one_mul]

private lemma trace_M0 : Matrix.trace M0 = 1 := by
  decide

private lemma trace_M0Inv : Matrix.trace M0Inv = 3 := by
  decide

private lemma charpoly_M0 :
    M0.charpoly = (X - 1) * (X ^ 3 + 2 * X - 1) := by
  let C0 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ) :=
    !![X - 1, 0, 0, 0;
       -2, X, 0, 1;
       0, -1, X, 0;
       0, -2, 1, X]
  let S0 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ) :=
    !![X, 0, 1;
       -1, X, 0;
       -2, 1, X]
  have hC0 : M0.charmatrix = C0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, M0, C0]
  have hS0 : C0.submatrix Fin.succ (Fin.succAbove 0) = S0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdetS0 : S0.det = X ^ 3 + 2 * X - 1 := by
    rw [Matrix.det_fin_three]
    change (X : Polynomial ℤ) * X * X - X * 0 * 1 - 0 * (-1) * X +
      0 * 0 * (-2) + 1 * (-1) * 1 - 1 * X * (-2) = X ^ 3 + 2 * X - 1
    ring
  rw [Matrix.charpoly, hC0, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hc00 : C0 0 0 = X - 1 := rfl
  have hc01 : C0 0 1 = 0 := rfl
  have hc02 : C0 0 2 = 0 := rfl
  have hc03 : C0 0 3 = 0 := rfl
  rw [hc00, hc01, hc02, hc03, hS0, hdetS0]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]

/-! ### 4. Case `(g, m) = (2, 0)` (`S_{2, 1}`): 2-step nilpotent symplectic obstruction -/

private abbrev Heis4 := (Fin 4 → ℤ) × (Fin 4 → Fin 4 → ℤ)

private def heisMul (x y : Heis4) : Heis4 :=
  (x.1 + y.1, fun i j => x.2 i j + y.2 i j + (x.1 i * y.1 j - x.1 j * y.1 i))

private def heisOne : Heis4 := (0, 0)

private def heisInv (x : Heis4) : Heis4 := (-x.1, -x.2)

private lemma heis_mul_assoc (a b c : Heis4) :
    heisMul (heisMul a b) c = heisMul a (heisMul b c) := by
  apply Prod.ext
  · exact add_assoc a.1 b.1 c.1
  · ext i j
    simp only [heisMul, Pi.add_apply]
    ring

private lemma heis_one_mul (a : Heis4) : heisMul heisOne a = a := by
  apply Prod.ext
  · exact zero_add a.1
  · ext i j
    simp only [heisMul, heisOne, Pi.zero_apply]
    ring

private lemma heis_mul_one (a : Heis4) : heisMul a heisOne = a := by
  apply Prod.ext
  · exact add_zero a.1
  · ext i j
    simp only [heisMul, heisOne, Pi.zero_apply]
    ring

private lemma heis_inv_mul_cancel (a : Heis4) : heisMul (heisInv a) a = heisOne := by
  apply Prod.ext
  · exact neg_add_cancel a.1
  · ext i j
    simp only [heisMul, heisInv, heisOne, Pi.neg_apply, Pi.zero_apply]
    ring

private structure Heis4Grp where
  val : Heis4

private instance : Group Heis4Grp where
  mul x y := ⟨heisMul x.val y.val⟩
  mul_assoc a b c := congrArg Heis4Grp.mk (heis_mul_assoc a.val b.val c.val)
  one := ⟨heisOne⟩
  one_mul a := congrArg Heis4Grp.mk (heis_one_mul a.val)
  mul_one a := congrArg Heis4Grp.mk (heis_mul_one a.val)
  inv a := ⟨heisInv a.val⟩
  inv_mul_cancel a := congrArg Heis4Grp.mk (heis_inv_mul_cancel a.val)

private def heisHom : FreeGroup (Fin 4) →* Heis4Grp :=
  FreeGroup.lift fun i => ⟨(Pi.single i (1 : ℤ), 0)⟩

private lemma heisHom_fst (w : FreeGroup (Fin 4)) : (heisHom w).val.1 = ab 4 w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rfl
  · intro i
    simp [heisHom, ab_of]
  · intro i ih
    rw [map_inv, ab_inv, ← ih]
    rfl
  · intro u v ihu ihv
    rw [map_mul, ab_mul, ← ihu, ← ihv]
    rfl

private lemma heis_comm (x y : Heis4Grp) :
    OMA.S_mo_195079.comm x y =
      ⟨(0, fun i j => 2 * (x.val.1 i * y.val.1 j - x.val.1 j * y.val.1 i))⟩ := by
  apply congrArg Heis4Grp.mk
  apply Prod.ext
  · ext i
    change x.val.1 i + y.val.1 i + -x.val.1 i + -y.val.1 i = 0
    ring
  · ext i j
    change x.val.2 i j + y.val.2 i j + (x.val.1 i * y.val.1 j - x.val.1 j * y.val.1 i) +
      -x.val.2 i j + ((x.val.1 i + y.val.1 i) * -x.val.1 j - (x.val.1 j + y.val.1 j) * -x.val.1 i) +
      -y.val.2 i j + ((x.val.1 i + y.val.1 i + -x.val.1 i) * -y.val.1 j -
        (x.val.1 j + y.val.1 j + -x.val.1 j) * -y.val.1 i) =
      2 * (x.val.1 i * y.val.1 j - x.val.1 j * y.val.1 i)
    ring

private lemma heis_conj_zero (g : Heis4Grp) (B : Fin 4 → Fin 4 → ℤ) :
    g * ⟨(0, B)⟩ * g⁻¹ = ⟨(0, B)⟩ := by
  apply congrArg Heis4Grp.mk
  apply Prod.ext
  · ext i
    change g.val.1 i + 0 + -g.val.1 i = 0
    ring
  · ext i j
    change g.val.2 i j + B i j + (g.val.1 i * 0 - g.val.1 j * 0) +
      -g.val.2 i j + ((g.val.1 i + 0) * -g.val.1 j - (g.val.1 j + 0) * -g.val.1 i) = B i j
    ring

private def J4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 0, 0, 0;
     0, -1, 0, 0]

private lemma J4_mul_neg_J4 : J4 * (-J4) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma neg_J4_mul_J4 : (-J4) * J4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma orientableBoundary_2_0 :
    orientableBoundary 2 0 0 =
      (OMA.S_mo_195079.comm g0 g2 * OMA.S_mo_195079.comm g1 g3)⁻¹ := by
  change orientableBoundary 2 0 (Fin.last 0) = _
  simp only [orientableBoundary, Fin.lastCases_last]
  have hfr2 : List.finRange 2 = [0, 1] := rfl
  have hfr0 : List.finRange 0 = [] := rfl
  rw [hfr2, hfr0]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

private lemma heisHom_comm (u v : FreeGroup (Fin 4)) :
    heisHom (OMA.S_mo_195079.comm u v) =
      ⟨(0, fun i j => 2 * (ab 4 u i * ab 4 v j - ab 4 u j * ab 4 v i))⟩ := by
  have h : heisHom (OMA.S_mo_195079.comm u v) =
      OMA.S_mo_195079.comm (heisHom u) (heisHom v) := by
    simp [OMA.S_mo_195079.comm]
  rw [h, heis_comm, heisHom_fst, heisHom_fst]

private lemma not_case_2_0
    (α : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4))
    (σ : Equiv.Perm (Fin 1)) (ε : Bool)
    (h : ∀ j : Fin 1,
      IsConjugate (α.symm (φ0 (α (orientableBoundary 2 0 j))))
        (signedPow ε (orientableBoundary 2 0 (σ j)))) : False := by
  let ψ : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) := (α.trans φ0).trans α.symm
  let A : Matrix (Fin 4) (Fin 4) ℤ := abMat ψ.toMonoidHom
  let B : Matrix (Fin 4) (Fin 4) ℤ := abMat ψ.symm.toMonoidHom
  have h0 := h 0
  have hσ : σ 0 = 0 := Subsingleton.elim _ _
  rw [hσ] at h0
  rcases h0 with ⟨u, hu⟩
  have hψw : ψ (orientableBoundary 2 0 0) =
      u * signedPow ε (orientableBoundary 2 0 0) * u⁻¹ := hu
  have hw20 : heisHom (orientableBoundary 2 0 0) = ⟨(0, fun i j => -2 * J4 i j)⟩ := by
    rw [orientableBoundary_2_0, map_inv, map_mul, heisHom_comm, heisHom_comm]
    apply congrArg Heis4Grp.mk
    apply Prod.ext
    · ext i; rfl
    · ext i j
      change -(2 * (ab 4 g0 i * ab 4 g2 j - ab 4 g0 j * ab 4 g2 i) +
        2 * (ab 4 g1 i * ab 4 g3 j - ab 4 g1 j * ab 4 g3 i) + ((0 : ℤ) * 0 - 0 * 0)) =
        -2 * J4 i j
      fin_cases i <;> fin_cases j <;>
        simp [g0, g1, g2, g3, ab_of, J4]
  have hLHS : heisHom (ψ (orientableBoundary 2 0 0)) =
      ⟨(0, fun i j => -2 * (A * J4 * Aᵀ) i j)⟩ := by
    rw [orientableBoundary_2_0, map_inv, map_mul]
    have hc02 : ψ (OMA.S_mo_195079.comm g0 g2) = OMA.S_mo_195079.comm (ψ g0) (ψ g2) := by
      simp [OMA.S_mo_195079.comm]
    have hc13 : ψ (OMA.S_mo_195079.comm g1 g3) = OMA.S_mo_195079.comm (ψ g1) (ψ g3) := by
      simp [OMA.S_mo_195079.comm]
    rw [hc02, hc13, map_inv, map_mul, heisHom_comm, heisHom_comm]
    apply congrArg Heis4Grp.mk
    apply Prod.ext
    · ext i; rfl
    · ext i j
      change -(2 * (ab 4 (ψ g0) i * ab 4 (ψ g2) j - ab 4 (ψ g0) j * ab 4 (ψ g2) i) +
        2 * (ab 4 (ψ g1) i * ab 4 (ψ g3) j - ab 4 (ψ g1) j * ab 4 (ψ g3) i) +
        ((0 : ℤ) * 0 - 0 * 0)) = -2 * (A * J4 * Aᵀ) i j
      have hA : (A * J4 * Aᵀ) i j =
          (A i 0 * A j 2 - A i 2 * A j 0) + (A i 1 * A j 3 - A i 3 * A j 1) := by
        simp [Matrix.mul_apply, Fin.sum_univ_four, J4]
        ring
      rw [hA]
      change -(2 * (A i 0 * A j 2 - A j 0 * A i 2) +
        2 * (A i 1 * A j 3 - A j 1 * A i 3) + ((0 : ℤ) * 0 - 0 * 0)) = _
      ring
  have hRHS : heisHom (u * signedPow ε (orientableBoundary 2 0 0) * u⁻¹) =
      ⟨(0, fun i j => -2 * (boolSign ε * J4 i j))⟩ := by
    rw [map_mul, map_mul, map_inv]
    have hsp : heisHom (signedPow ε (orientableBoundary 2 0 0)) =
        ⟨(0, fun i j => -2 * (boolSign ε * J4 i j))⟩ := by
      cases ε
      · simp only [signedPow, Bool.false_eq_true, ↓reduceIte, map_inv, hw20, boolSign]
        apply congrArg Heis4Grp.mk
        apply Prod.ext
        · ext i; rfl
        · ext i j; change -(-2 * J4 i j) = -2 * (-1 * J4 i j); ring
      · simp only [signedPow, ↓reduceIte, hw20, boolSign]
        apply congrArg Heis4Grp.mk
        apply Prod.ext
        · rfl
        · ext i j; ring
    rw [hsp, heis_conj_zero]
  have heq : heisHom (ψ (orientableBoundary 2 0 0)) =
      heisHom (u * signedPow ε (orientableBoundary 2 0 0) * u⁻¹) := congrArg heisHom hψw
  rw [hLHS, hRHS] at heq
  have hsymp : A * J4 * Aᵀ = boolSign ε • J4 := by
    ext i j
    have hij := congr_fun (congr_fun (congrArg (fun x => x.val.2) heq) i) j
    dsimp only at hij
    simp only [Matrix.smul_apply, smul_eq_mul]
    linarith
  have hBA : B * A = 1 := abMat_symm_mul ψ
  have hB : B = J4 * (boolSign ε • Aᵀ) * (-J4) := by
    have h1 : B * (A * J4 * Aᵀ) * (-J4) = B * (boolSign ε • J4) * (-J4) := by
      rw [hsymp]
    have hL : B * (A * J4 * Aᵀ) * (-J4) = J4 * Aᵀ * (-J4) := by
      calc B * (A * J4 * Aᵀ) * (-J4)
          = (B * A) * J4 * Aᵀ * (-J4) := by simp [Matrix.mul_assoc]
        _ = J4 * Aᵀ * (-J4) := by rw [hBA, one_mul]
    have hR : B * (boolSign ε • J4) * (-J4) = boolSign ε • B := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, J4_mul_neg_J4, mul_one]
    rw [hL, hR] at h1
    calc B = (boolSign ε * boolSign ε) • B := by rw [boolSign_sq, one_smul]
      _ = boolSign ε • (boolSign ε • B) := by rw [mul_smul]
      _ = boolSign ε • (J4 * Aᵀ * (-J4)) := by rw [← h1]
      _ = J4 * (boolSign ε • Aᵀ) * (-J4) := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have htrB : Matrix.trace B = boolSign ε * Matrix.trace A := by
    rw [hB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, neg_J4_mul_J4, one_mul,
      Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
  have htrA : Matrix.trace A = 1 := by
    change Matrix.trace (abMat ((α.trans φ0).trans α.symm).toMonoidHom) = 1
    rw [abMat_conj_trace, abMat_φ0, trace_M0]
  have htrB3 : Matrix.trace B = 3 := by
    have hψsymm : ψ.symm = (α.trans φ0.symm).trans α.symm := by
      ext x
      simp [ψ]
    change Matrix.trace (abMat ψ.symm.toMonoidHom) = 3
    rw [hψsymm, abMat_conj_trace, abMat_φ0_symm, trace_M0Inv]
  rw [htrB3, htrA, mul_one] at htrB
  cases ε <;> simp [boolSign] at htrB

/-! ### 5. Case `(g, m) = (1, 2)` (`S_{1, 3}`): block-triangular mod-3 irreducibility -/

private lemma ab_orientableBoundary_1_2 (j : Fin 3) (i : Fin 2) :
    ab 4 (orientableBoundary 1 2 j) (Fin.castAdd 2 i) = 0 := by
  fin_cases j
  · change ab 4 (orientableBoundary 1 2 (0 : Fin 2).castSucc) (Fin.castAdd 2 i) = 0
    simp only [orientableBoundary, Fin.lastCases_castSucc, ab_of, Pi.single_apply]
    fin_cases i <;> decide
  · change ab 4 (orientableBoundary 1 2 (1 : Fin 2).castSucc) (Fin.castAdd 2 i) = 0
    simp only [orientableBoundary, Fin.lastCases_castSucc, ab_of, Pi.single_apply]
    fin_cases i <;> decide
  · change ab 4 (orientableBoundary 1 2 (Fin.last 2)) (Fin.castAdd 2 i) = 0
    simp only [orientableBoundary, Fin.lastCases_last]
    have hfr1 : List.finRange 1 = [0] := rfl
    have hfr2 : List.finRange 2 = [0, 1] := rfl
    rw [hfr1, hfr2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ab_inv, ab_mul, ab_comm, ab_of, Pi.neg_apply, Pi.add_apply, Pi.zero_apply,
      Pi.single_apply]
    fin_cases i <;> decide

private lemma cubic_mod3_deg :
    ((X ^ 3 + 2 * X - 1 : Polynomial (ZMod 3))).natDegree = 3 := by
  compute_degree!

private lemma cubic_mod3_irreducible :
    Irreducible ((X ^ 3 + 2 * X - 1 : Polynomial (ZMod 3))) := by
  set f : Polynomial (ZMod 3) := X ^ 3 + 2 * X - 1
  have hdeg : f.natDegree = 3 := cubic_mod3_deg
  have heval : ∀ r : ZMod 3, f.eval r = r ^ 3 + 2 * r - 1 := by
    intro r
    simp [f]
  have hroot : ∀ r : ZMod 3, f.eval r ≠ 0 := by
    intro r
    rw [heval]
    fin_cases r <;> decide
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have hne : f ≠ 0 := by
      intro h0
      rw [h0] at hdeg
      simp at hdeg
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hc : a.coeff 0 ≠ 0 := by
        intro hc0
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc0, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc : b.coeff 0 ≠ 0 := by
          intro hc0
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc0, map_zero]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · have hlc : a.coeff 1 ≠ 0 := by
            rw [← ha1]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          let r : ZMod 3 := -(a.coeff 0 / a.coeff 1)
          have har : a.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_degree_le_one
              (Polynomial.degree_le_of_natDegree_le ha1.le)]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r]
            field_simp [hlc]
            ring
          have hfr : f.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, har, zero_mul]
          exact hroot r hfr
        · have hlc : b.coeff 1 ≠ 0 := by
            rw [← hb1]
            exact Polynomial.leadingCoeff_ne_zero.mpr hb0
          let r : ZMod 3 := -(b.coeff 0 / b.coeff 1)
          have hbr : b.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_degree_le_one
              (Polynomial.degree_le_of_natDegree_le hb1.le)]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r]
            field_simp [hlc]
            ring
          have hfr : f.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, hbr, mul_zero]
          exact hroot r hfr

private lemma not_case_1_2
    (α : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4))
    (σ : Equiv.Perm (Fin 3)) (ε : Bool)
    (h : ∀ j : Fin 3,
      IsConjugate (α.symm (φ0 (α (orientableBoundary 1 2 j))))
        (signedPow ε (orientableBoundary 1 2 (σ j)))) : False := by
  let ψ : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) := (α.trans φ0).trans α.symm
  let A : Matrix (Fin 4) (Fin 4) ℤ := abMat ψ.toMonoidHom
  have hzero : ∀ (i j : Fin 2), A (Fin.castAdd 2 i) (Fin.natAdd 2 j) = 0 := by
    intro i j
    have hj := h j.castSucc
    rcases hj with ⟨u, hu⟩
    have hab : ab 4 (ψ (orientableBoundary 1 2 j.castSucc)) =
        boolSign ε • ab 4 (orientableBoundary 1 2 (σ j.castSucc)) := by
      change ab 4 (α.symm (φ0 (α (orientableBoundary 1 2 j.castSucc)))) = _
      rw [hu, ab_conj, ab_signedPow]
    have hbw : orientableBoundary 1 2 j.castSucc = FreeGroup.of (Fin.natAdd 2 j) := by
      simp [orientableBoundary]
    rw [hbw] at hab
    have hval := congr_fun hab (Fin.castAdd 2 i)
    rw [Pi.smul_apply, smul_eq_mul, ab_orientableBoundary_1_2, mul_zero] at hval
    exact hval
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let A' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := A.reindex e.symm e.symm
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => A (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let M₂₁ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => A (Fin.natAdd 2 i) (Fin.castAdd 2 j)
  let M₂₂ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => A (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hA' : A' = Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;> rfl
      | inr j =>
        fin_cases i <;> fin_cases j <;> exact hzero _ _
    | inr i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;> rfl
      | inr j =>
        fin_cases i <;> fin_cases j <;> rfl
  have hAcp : A.charpoly = M0.charpoly := by
    change (abMat ((α.trans φ0).trans α.symm).toMonoidHom).charpoly = M0.charpoly
    rw [abMat_conj_charpoly, abMat_φ0]
  have hcp : M0.charpoly = M₁₁.charpoly * M₂₂.charpoly := by
    rw [← hAcp, ← Matrix.charpoly_reindex e.symm A]
    change A'.charpoly = M₁₁.charpoly * M₂₂.charpoly
    rw [hA', Matrix.charpoly_fromBlocks_zero₁₂]
  let φ3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  let P : Polynomial (ZMod 3) := M₁₁.charpoly.map φ3
  let Q : Polynomial (ZMod 3) := M₂₂.charpoly.map φ3
  have hfac : (X - 1 : Polynomial (ZMod 3)) * (X ^ 3 + 2 * X - 1) = P * Q := by
    have hm : M0.charpoly.map φ3 = P * Q := by
      rw [hcp, Polynomial.map_mul]
    rw [charpoly_M0] at hm
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_ofNat] using hm
  have hPdeg : P.natDegree = 2 := by
    have hmon : M₁₁.charpoly.Monic := Matrix.charpoly_monic M₁₁
    rw [hmon.natDegree_map φ3, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hQdeg : Q.natDegree = 2 := by
    have hmon : M₂₂.charpoly.Monic := Matrix.charpoly_monic M₂₂
    rw [hmon.natDegree_map φ3, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdvd : (X ^ 3 + 2 * X - 1 : Polynomial (ZMod 3)) ∣ P * Q :=
    ⟨X - 1, by rw [← hfac, mul_comm]⟩
  rcases cubic_mod3_irreducible.prime.dvd_or_dvd hdvd with hP | hQ
  · have hP0 : P ≠ 0 := by
      intro h0; rw [h0] at hPdeg; simp at hPdeg
    have := Polynomial.natDegree_le_of_dvd hP hP0
    have := cubic_mod3_deg
    omega
  · have hQ0 : Q ≠ 0 := by
      intro h0; rw [h0] at hQdeg; simp at hQdeg
    have := Polynomial.natDegree_le_of_dvd hQ hQ0
    have := cubic_mod3_deg
    omega

/-! ### 6. Case `(g, m) = (0, 4)` (`S_{0, 5}`): finite-order mod-3 obstruction -/

private def M0mod3 : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  M0.map (Int.castRingHom (ZMod 3))

private def M0mod3_pow3 : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![1, 0, 0, 0;
     1, 1, 0, 2;
     2, 1, 1, 0;
     2, 2, 2, 1]

private lemma M0mod3_pow3_eq : M0mod3 ^ 3 = M0mod3_pow3 := by
  decide

private lemma M0mod3_pow13_eq : M0mod3 ^ 13 = 1 := by
  have h6 : M0mod3 ^ 6 = M0mod3_pow3 * M0mod3_pow3 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, M0mod3_pow3_eq]
  rw [show (13 : ℕ) = 6 + 6 + 1 by rfl, pow_add, pow_add, pow_one, h6]
  decide

private lemma M0_mod3_pow_120_ne_one : M0mod3 ^ 120 ≠ 1 := by
  rw [show (120 : ℕ) = 13 * 9 + 3 by rfl, pow_add, pow_mul, M0mod3_pow13_eq,
    one_pow, one_mul, M0mod3_pow3_eq]
  decide

private lemma not_case_0_4
    (α : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4))
    (σ : Equiv.Perm (Fin 5)) (ε : Bool)
    (h : ∀ j : Fin 5,
      IsConjugate (α.symm (φ0 (α (orientableBoundary 0 4 j))))
        (signedPow ε (orientableBoundary 0 4 (σ j)))) : False := by
  let ψ : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) := (α.trans φ0).trans α.symm
  let A : Matrix (Fin 4) (Fin 4) ℤ := abMat ψ.toMonoidHom
  let v : Fin 5 → (Fin 4 → ℤ) := fun j => ab 4 (orientableBoundary 0 4 j)
  have hstep : ∀ j : Fin 5, A.mulVec (v j) = boolSign ε • v (σ j) := by
    intro j
    rcases h j with ⟨u, hu⟩
    have hab : ab 4 (ψ (orientableBoundary 0 4 j)) =
        boolSign ε • ab 4 (orientableBoundary 0 4 (σ j)) := by
      change ab 4 (α.symm (φ0 (α (orientableBoundary 0 4 j)))) = _
      rw [hu, ab_conj, ab_signedPow]
    rw [← ab_map]
    exact hab
  have hpow : ∀ (r : ℕ) (j : Fin 5),
      (A ^ r).mulVec (v j) = (boolSign ε) ^ r • v ((σ ^ r) j) := by
    intro r
    induction r with
    | zero =>
      intro j
      simp
    | succ r ih =>
      intro j
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hstep, smul_smul,
        mul_comm (boolSign ε ^ r), ← pow_succ', pow_succ' σ, Equiv.Perm.mul_apply]
  have hσ120 : σ ^ 120 = 1 := by
    have hcard : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
      simp [Fintype.card_perm]
      rfl
    simpa [hcard] using pow_card_eq_one (x := σ)
  have hs120 : (boolSign ε) ^ 120 = 1 := by
    cases ε <;> decide
  have hA120 : A ^ 120 = 1 := by
    ext i j
    have hvj : v j.castSucc = Pi.single j (1 : ℤ) := by
      simp [v, orientableBoundary, ab_of]
    have h1 := congr_fun (hpow 120 j.castSucc) i
    rw [hσ120, hs120, one_smul, Equiv.Perm.coe_one, id_eq, hvj] at h1
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hconj : A = abMat α.symm.toMonoidHom * M0 * abMat α.toMonoidHom := by
    change abMat ((α.symm.toMonoidHom.comp φ0.toMonoidHom).comp α.toMonoidHom) = _
    rw [abMat_comp, abMat_comp, abMat_φ0]
  have hpow_conj : ∀ r : ℕ,
      A ^ r = abMat α.symm.toMonoidHom * M0 ^ r * abMat α.toMonoidHom := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, abMat_symm_mul]
    | succ r ih =>
      rw [pow_succ, ih, hconj, pow_succ]
      calc abMat α.symm.toMonoidHom * M0 ^ r * abMat α.toMonoidHom *
            (abMat α.symm.toMonoidHom * M0 * abMat α.toMonoidHom)
          = abMat α.symm.toMonoidHom * M0 ^ r *
            (abMat α.toMonoidHom * abMat α.symm.toMonoidHom) * M0 * abMat α.toMonoidHom := by
              simp [Matrix.mul_assoc]
        _ = abMat α.symm.toMonoidHom * (M0 ^ r * M0) * abMat α.toMonoidHom := by
              rw [abMat_mul_symm]; simp [Matrix.mul_assoc]
  have hM120 : M0 ^ 120 = 1 := by
    have h1 := hpow_conj 120
    rw [hA120] at h1
    calc M0 ^ 120
        = (abMat α.toMonoidHom * abMat α.symm.toMonoidHom) * M0 ^ 120 *
            (abMat α.toMonoidHom * abMat α.symm.toMonoidHom) := by
              rw [abMat_mul_symm, one_mul, mul_one]
      _ = abMat α.toMonoidHom * (abMat α.symm.toMonoidHom * M0 ^ 120 * abMat α.toMonoidHom) *
            abMat α.symm.toMonoidHom := by simp [Matrix.mul_assoc]
      _ = abMat α.toMonoidHom * 1 * abMat α.symm.toMonoidHom := by rw [← h1]
      _ = 1 := by rw [mul_one, abMat_mul_symm]
  have hmod : M0mod3 ^ 120 = 1 := by
    have hrm : (RingHom.mapMatrix (Int.castRingHom (ZMod 3))) (M0 ^ 120) =
        (RingHom.mapMatrix (Int.castRingHom (ZMod 3))) 1 := congrArg _ hM120
    simpa [M0mod3, map_pow, map_one] using hrm
  exact M0_mod3_pow_120_ne_one hmod

/-! ### 7. Main disproof -/

private lemma φ0_not_isOrientableGeometric : ¬ IsOrientableGeometric 4 φ0 := by
  rintro ⟨g, m, hgm, α, σ, ε, h⟩
  have hcases : (g = 2 ∧ m = 0) ∨ (g = 1 ∧ m = 2) ∨ (g = 0 ∧ m = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_case_2_0 α σ ε h
  · exact not_case_1_2 α σ ε h
  · exact not_case_0_4 α σ ε h

end OMA.P_mo_195079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195079.main) := fun h =>
  OMA.P_mo_195079.φ0_not_isOrientableGeometric
    (h 4 OMA.P_mo_195079.φ0 OMA.P_mo_195079.φ0_isNonorientableGeometric)
