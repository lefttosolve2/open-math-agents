import OMAStatements.S_mo_141951
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disproof of mo-141951

We disprove the existence of a function determining the Neron defect of smoothness of the
centralizer group scheme `I_γ ⊆ SL_{n, ℂ⟦t⟧}` along its identity section from the Weyl
discriminant of `γ`. For `n = 2`, the matrices `γ₁ = !![1, t; t, 1 + t²]` and
`γ₂ = !![1, 1; t², 1 + t²]` in `SL_2(ℂ⟦t⟧)` share the exact characteristic polynomial
`T² - (2 + t²) T + 1` (separable over `Frac(ℂ⟦t⟧)`) and exact Weyl discriminant `-4 t² - t⁴`
(of `t`-adic valuation `2`), yet `γ₁` has strictly positive Neron defect of smoothness (torsion
differential `d(X_{0,1} - X_{1,0}) ⊗ 1` annihilated by `t` and detected by a derivation into `ℂ`),
whereas `γ₂` has Neron defect of smoothness `0` (`e* Ω¹_{I_{γ₂}/ℂ⟦t⟧} ≅ ℂ⟦t⟧` is free of rank `1`,
hence torsion-free). Replacing `t` by `t²` gives elements even conjugate in `SL_2(ℂ((t)))`.
-/

namespace Mo141951Disproof

open OMA.S_mo_141951

/-- The uniformizer `t = X` of `ℂ⟦t⟧`. -/
noncomputable abbrev t : BaseRing :=
  PowerSeries.X

/-- Evaluation `ℂ⟦t⟧[X_{i,j}] →ₐ[ℂ⟦t⟧] ℂ⟦t⟧` at the identity matrix `X_{i,j} = δ_{i,j}`. -/
noncomputable def evalId (n : ℕ) : MvPolynomial (Fin n × Fin n) BaseRing →ₐ[BaseRing] BaseRing :=
  MvPolynomial.aeval fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) BaseRing) p.1 p.2

lemma evalId_X {n : ℕ} (i j : Fin n) :
    evalId n (MvPolynomial.X (i, j)) = (1 : Matrix (Fin n) (Fin n) BaseRing) i j := by
  simp [evalId]

lemma evalId_C {n : ℕ} (r : BaseRing) :
    evalId n (MvPolynomial.C r) = r := by
  simp [evalId]

lemma evalId_genericMatrix (n : ℕ) :
    (evalId n).toRingHom.mapMatrix (genericMatrix n) = (1 : Matrix (Fin n) (Fin n) BaseRing) := by
  ext i j
  simp [genericMatrix, evalId]

lemma commutatorPoly_eq_sum {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing)
    (i j : Fin n) :
    commutatorPoly γ i j =
      (∑ k : Fin n, MvPolynomial.X (i, k) * MvPolynomial.C (γ.1 k j)) -
        ∑ k : Fin n, MvPolynomial.C (γ.1 i k) * MvPolynomial.X (k, j) := by
  simp [commutatorPoly, genericMatrix, Matrix.mul_apply]

lemma centralizerIdeal_le_ker_evalId {n : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) :
    centralizerIdeal n γ ≤ RingHom.ker (evalId n).toRingHom := by
  rw [centralizerIdeal, Ideal.span_le]
  rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
  · change evalId n ((genericMatrix n).det - 1) = 0
    have hdet : evalId n (genericMatrix n).det = 1 := by
      change (evalId n).toRingHom (genericMatrix n).det = 1
      rw [RingHom.map_det, evalId_genericMatrix, Matrix.det_one]
    rw [map_sub, map_one, hdet, sub_self]
  · change evalId n (commutatorPoly γ i j) = 0
    rw [commutatorPoly_eq_sum, map_sub, map_sum, map_sum]
    simp only [map_mul, evalId_X, evalId_C, Matrix.one_apply]
    simp

/-- The canonical identity section augmentation `ε_γ : 𝒪(I_γ) →ₐ[ℂ⟦t⟧] ℂ⟦t⟧`. -/
noncomputable def mkIdentitySection {n : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) :
    CentralizerAlgebra n γ →ₐ[BaseRing] BaseRing :=
  Ideal.Quotient.liftₐ (centralizerIdeal n γ) (evalId n)
    (fun _ hf => centralizerIdeal_le_ker_evalId γ hf)

lemma isIdentitySection_mk {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing) :
    IsIdentitySection (mkIdentitySection γ) := by
  intro i j
  simp [mkIdentitySection, evalId]

section AbstractPullback

/-- General criterion for positive Neron defect: if `b ∈ B` is annihilated by a non-zero-divisor
`s ∈ R` and an `R`-derivation `d : B → Q` (at `ε`) satisfies `d b ≠ 0`, then the torsion
submodule of `Ω¹_{B/R} ⊗_B R` has positive `R`-length. -/
lemma pullbackDefect_pos_of_torsion_deriv {R B Q : Type} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup Q] [Module R Q] (ε : B →ₐ[R] R)
    {s : R} (hs : s ∈ nonZeroDivisors R) {b : B} (hsb : algebraMap R B s * b = 0)
    (d : B → Q)
    (hadd : ∀ x y : B, d (x + y) = d x + d y)
    (halg : ∀ r : R, d (algebraMap R B r) = 0)
    (hleib : ∀ x y : B, d (x * y) = ε x • d y + ε y • d x)
    (hdb : d b ≠ 0) :
    0 < pullbackDefect ε := by
  let _ : Module B R := Module.compHom R ε.toRingHom
  let _ : Module B Q := Module.compHom Q ε.toRingHom
  have : IsScalarTower R B Q :=
    ⟨fun r x q => by show ε (r • x) • q = r • (ε x • q); rw [map_smul, smul_assoc]⟩
  have : SMulCommClass B R Q :=
    ⟨fun x r q => by show ε x • (r • q) = r • (ε x • q); rw [smul_smul, smul_smul, mul_comm]⟩
  have hd1 : d 1 = 0 := by
    rw [← map_one (algebraMap R B)]
    exact halg 1
  have hsmul : ∀ (r : R) (x : B), d (r • x) = r • d x := by
    intro r x
    rw [Algebra.smul_def, hleib, halg, smul_zero, add_zero, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  let D : Derivation R B Q :=
    { toLinearMap := { toFun := d, map_add' := hadd, map_smul' := hsmul }
      map_one_eq_zero' := hd1
      leibniz' := hleib }
  change 0 < Module.length R (Submodule.torsion R (TensorProduct B (KaehlerDifferential R B) R))
  rw [Module.length_pos_iff]
  let ω : TensorProduct B (KaehlerDifferential R B) R :=
    TensorProduct.tmul B (KaehlerDifferential.D R B b) (1 : R)
  have hω_tors : ω ∈ Submodule.torsion R (TensorProduct B (KaehlerDifferential R B) R) := by
    refine ⟨⟨s, hs⟩, ?_⟩
    show TensorProduct.tmul B (s • KaehlerDifferential.D R B b) (1 : R) = 0
    have hsb' : s • b = 0 := by rw [Algebra.smul_def, hsb]
    rw [← (KaehlerDifferential.D R B).map_smul, hsb', map_zero, TensorProduct.zero_tmul]
  let φ : KaehlerDifferential R B →ₗ[B] Q :=
    (KaehlerDifferential.linearMapEquivDerivation R B).symm D
  have hφD : φ (KaehlerDifferential.D R B b) = d b :=
    congr_arg (fun δ : Derivation R B Q => δ b)
      ((KaehlerDifferential.linearMapEquivDerivation R B).apply_symm_apply D)
  let bilin : KaehlerDifferential R B →ₗ[B] R →ₗ[B] Q :=
    { toFun := fun η =>
        { toFun := fun r => r • φ η
          map_add' := fun r₁ r₂ => by rw [add_smul]
          map_smul' := fun x r => by show (ε x * r) • φ η = ε x • (r • φ η); rw [mul_smul] }
      map_add' := fun η₁ η₂ => by ext r; simp [map_add, smul_add]
      map_smul' := fun x η => by
        ext r
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        exact smul_comm r x (φ η) }
  let ΛB : TensorProduct B (KaehlerDifferential R B) R →ₗ[B] Q := TensorProduct.lift bilin
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hval : ΛB ω = d b := by
      show (1 : R) • φ (KaehlerDifferential.D R B b) = d b
      rw [one_smul, hφD]
    rw [h0, map_zero] at hval
    exact hdb hval.symm
  exact ⟨⟨⟨ω, hω_tors⟩, 0, fun h => hω_ne (congr_arg Subtype.val h)⟩⟩

/-- General criterion for vanishing Neron defect over an integral domain `R`: if `e* Ω¹_{B/R}` is
generated over `R` by a single `d(b₀) ⊗ 1` and there is an `R`-derivation `d : B → R` (at `ε`)
with `d b₀ = 1`, then the torsion submodule of `Ω¹_{B/R} ⊗_B R` has `R`-length zero. -/
lemma pullbackDefect_eq_zero_of_cyclic_deriv {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (ε : B →ₐ[R] R) (b₀ : B)
    (hgen : letI : Module B R := Module.compHom R ε.toRingHom
      ∀ b : B, ∃ r : R,
        (TensorProduct.tmul B (KaehlerDifferential.D R B b) (1 : R) :
          TensorProduct B (KaehlerDifferential R B) R) =
        r • TensorProduct.tmul B (KaehlerDifferential.D R B b₀) (1 : R))
    (d : B → R)
    (hadd : ∀ x y : B, d (x + y) = d x + d y)
    (halg : ∀ r : R, d (algebraMap R B r) = 0)
    (hleib : ∀ x y : B, d (x * y) = ε x * d y + ε y * d x)
    (hdb₀ : d b₀ = 1) :
    pullbackDefect ε = 0 := by
  let _ : Module B R := Module.compHom R ε.toRingHom
  have : IsScalarTower R B R :=
    ⟨fun r x q => by show ε (r • x) • q = r • (ε x • q); rw [map_smul, smul_assoc]⟩
  have : SMulCommClass B R R :=
    ⟨fun x r q => by show (ε x) * (r * q) = r * (ε x * q); ring⟩
  have hd1 : d 1 = 0 := by
    rw [← map_one (algebraMap R B)]
    exact halg 1
  have hsmul : ∀ (r : R) (x : B), d (r • x) = r • d x := by
    intro r x
    rw [Algebra.smul_def, hleib, halg, mul_zero, add_zero, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  let D : Derivation R B R :=
    { toLinearMap := { toFun := d, map_add' := hadd, map_smul' := hsmul }
      map_one_eq_zero' := hd1
      leibniz' := hleib }
  let M := TensorProduct B (KaehlerDifferential R B) R
  let ω₀ : M := TensorProduct.tmul B (KaehlerDifferential.D R B b₀) (1 : R)
  have htmul_r : ∀ (r : R) (η : KaehlerDifferential R B),
      (TensorProduct.tmul B η r : M) = r • TensorProduct.tmul B η (1 : R) := by
    intro r η
    show TensorProduct.tmul B η r = TensorProduct.tmul B (r • η) (1 : R)
    rw [← algebraMap_smul B r η, TensorProduct.smul_tmul]
    show TensorProduct.tmul B η r = TensorProduct.tmul B η (ε (algebraMap R B r) * 1)
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  let S : Submodule R M := Submodule.span R {ω₀}
  have htmul : ∀ (η : KaehlerDifferential R B) (r : R),
      (TensorProduct.tmul B η r : M) ∈ S := by
    intro η
    have hspan : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hspan using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨b, rfl⟩
        intro r
        obtain ⟨c, hc⟩ := hgen b
        rw [htmul_r, hc]
        exact S.smul_mem r (S.smul_mem c (Submodule.subset_span rfl))
    | zero => intro r; simp
    | add _ _ _ _ ihx ihy =>
        intro r
        rw [TensorProduct.add_tmul]
        exact S.add_mem (ihx r) (ihy r)
    | smul x _ _ ihx =>
        intro r
        rw [TensorProduct.smul_tmul]
        exact ihx (ε x * r)
  have hall : ∀ z : M, ∃ r : R, z = r • ω₀ := by
    intro z
    have hz : z ∈ S := by
      induction z using TensorProduct.induction_on with
      | zero => exact S.zero_mem
      | tmul η r => exact htmul η r
      | add _ _ ih₁ ih₂ => exact S.add_mem ih₁ ih₂
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r, hr.symm⟩
  let φ : KaehlerDifferential R B →ₗ[B] R :=
    (KaehlerDifferential.linearMapEquivDerivation R B).symm D
  have hφD : φ (KaehlerDifferential.D R B b₀) = d b₀ :=
    congr_arg (fun δ : Derivation R B R => δ b₀)
      ((KaehlerDifferential.linearMapEquivDerivation R B).apply_symm_apply D)
  let bilin : KaehlerDifferential R B →ₗ[B] R →ₗ[B] R :=
    { toFun := fun η =>
        { toFun := fun r => r * φ η
          map_add' := fun r₁ r₂ => by rw [add_mul]
          map_smul' := fun x r => by show (ε x * r) * φ η = ε x * (r * φ η); ring }
      map_add' := fun η₁ η₂ => by ext r; simp [map_add, mul_add]
      map_smul' := fun x η => by
        ext r
        have hφx : φ (x • η) = ε x * φ η := map_smul φ x η
        change r * φ (x • η) = ε x * (r * φ η)
        rw [hφx]
        ring }
  let ΛB : M →ₗ[B] R := TensorProduct.lift bilin
  have hΛ_smul : ∀ (r : R) (z : M), ΛB (r • z) = r * ΛB z := by
    intro r z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul η s =>
        show s * φ (r • η) = r * (s * φ η)
        have hφr : φ (r • η) = r * φ η := by
          rw [← algebraMap_smul B r η, map_smul]
          show ε (algebraMap R B r) * φ η = r * φ η
          rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hφr]
        ring
    | add z₁ z₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, mul_add]
  have hΛ0 : ΛB ω₀ = 1 := by
    show 1 * φ (KaehlerDifferential.D R B b₀) = 1
    rw [one_mul, hφD, hdb₀]
  have hzero : ∀ x : Submodule.torsion R M, x = 0 := by
    rintro ⟨z, ⟨s, hs⟩, hsz⟩
    apply Subtype.ext
    obtain ⟨r, rfl⟩ := hall z
    have hsz' : (s : R) • (r • ω₀) = 0 := hsz
    have h0 : ΛB ((s : R) • (r • ω₀)) = 0 := by rw [hsz', map_zero]
    rw [hΛ_smul, hΛ_smul, hΛ0, mul_one] at h0
    have hr0 : r = 0 := (mul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero hs)
    show r • ω₀ = 0
    rw [hr0, zero_smul]
  have : Subsingleton (Submodule.torsion R M) :=
    Subsingleton.intro fun a b => by rw [hzero a, hzero b]
  exact Module.length_eq_zero

/-- Descend a first-order weight matrix `w : Fin n × Fin n → Q` annihilating a generating set `S`
of an ideal `I ⊆ R[X_{i,j}]` (inside the kernel of an augmentation `ev`) to an `R`-derivation
`d : R[X_{i,j}] ⧸ I → Q`. -/
lemma exists_quotientDeriv {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
    (ev : MvPolynomial (Fin n × Fin n) R →ₐ[R] R)
    (S : Set (MvPolynomial (Fin n × Fin n) R))
    (hker : Ideal.span S ≤ RingHom.ker ev.toRingHom)
    (w : Fin n × Fin n → Q)
    (hgen : ∀ f ∈ S, (∑ p : Fin n × Fin n, ev (MvPolynomial.pderiv p f) • w p) = 0) :
    ∃ d : (MvPolynomial (Fin n × Fin n) R ⧸ Ideal.span S) → Q,
      (∀ x y, d (x + y) = d x + d y) ∧
      (∀ r : R, d (algebraMap R (MvPolynomial (Fin n × Fin n) R ⧸ Ideal.span S) r) = 0) ∧
      (∀ x y,
        d (x * y) =
          Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf) x • d y +
          Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf) y • d x) ∧
      (∀ i j : Fin n,
        d (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X (i, j))) = w (i, j)) := by
  let d0 : MvPolynomial (Fin n × Fin n) R →+ Q :=
    { toFun := fun f => ∑ p : Fin n × Fin n, ev (MvPolynomial.pderiv p f) • w p
      map_zero' := by simp
      map_add' := fun f g => by simp [map_add, add_smul, Finset.sum_add_distrib] }
  have hd0_leib : ∀ f g : MvPolynomial (Fin n × Fin n) R,
      d0 (f * g) = ev f • d0 g + ev g • d0 f := by
    intro f g
    simp only [d0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add,
      map_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have hvan : ∀ f ∈ Ideal.span S, d0 f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hgen g hg
    | zero => exact map_zero d0
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a b hb ihb =>
        have hb0 : ev b = 0 := hker hb
        rw [smul_eq_mul, hd0_leib, ihb, hb0, smul_zero, zero_smul, add_zero]
  let d : (MvPolynomial (Fin n × Fin n) R ⧸ Ideal.span S) →+ Q :=
    QuotientAddGroup.lift (Ideal.span S).toAddSubgroup d0 hvan
  refine ⟨d, d.map_add, ?_, ?_, ?_⟩
  · intro r
    show (∑ p : Fin n × Fin n, ev (MvPolynomial.pderiv p (MvPolynomial.C r)) • w p) = 0
    simp
  · intro x y
    induction x using Quotient.inductionOn' with
    | h fx =>
      induction y using Quotient.inductionOn' with
      | h fy => exact hd0_leib fx fy
  · intro i j
    show (∑ p : Fin n × Fin n,
      ev (MvPolynomial.pderiv p (MvPolynomial.X (i, j))) • w p) = w (i, j)
    rw [Finset.sum_eq_single (i, j)]
    · simp [MvPolynomial.pderiv_X]
    · intro p _ hp
      have hne : (i, j) ≠ p := hp.symm
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- First-order expansion of `d(mk f) ⊗ 1` in any quotient of `R[X_{i,j}]` along an augmentation. -/
lemma quotient_tmul_D_eq_sum {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (ε : B →ₐ[R] R) (mk : MvPolynomial (Fin n × Fin n) R →ₐ[R] B)
    (f : MvPolynomial (Fin n × Fin n) R) :
    letI : Module B R := Module.compHom R ε.toRingHom
    (TensorProduct.tmul B (KaehlerDifferential.D R B (mk f)) (1 : R) :
      TensorProduct B (KaehlerDifferential R B) R) =
      ∑ p : Fin n × Fin n, (ε (mk (MvPolynomial.pderiv p f))) •
        TensorProduct.tmul B (KaehlerDifferential.D R B (mk (MvPolynomial.X p))) (1 : R) := by
  let _ : Module B R := Module.compHom R ε.toRingHom
  have htmul_r : ∀ (r : R) (η : KaehlerDifferential R B),
      TensorProduct.tmul B η r = r • TensorProduct.tmul B η (1 : R) := by
    intro r η
    show TensorProduct.tmul B η r = TensorProduct.tmul B (r • η) (1 : R)
    rw [← algebraMap_smul B r η, TensorProduct.smul_tmul]
    show TensorProduct.tmul B η r = TensorProduct.tmul B η (ε (algebraMap R B r) * 1)
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  have htmul_smul : ∀ (g : MvPolynomial (Fin n × Fin n) R) (η : KaehlerDifferential R B),
      TensorProduct.tmul B (mk g • η) (1 : R) =
        (ε (mk g)) • TensorProduct.tmul B η (1 : R) := by
    intro g η
    rw [TensorProduct.smul_tmul]
    show TensorProduct.tmul B η (ε (mk g) * 1) = _
    rw [mul_one, htmul_r]
  induction f using MvPolynomial.induction_on with
  | C r =>
      have hmk : mk (MvPolynomial.C r) = algebraMap R B r := mk.commutes r
      rw [hmk, Derivation.map_algebraMap]
      simp
  | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.add_tmul, add_smul, Finset.sum_add_distrib]
      rw [ih₁, ih₂]
  | mul_X f₁ p ih =>
      rw [map_mul, Derivation.leibniz, TensorProduct.add_tmul, htmul_smul, htmul_smul, ih]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_smul,
        Finset.sum_add_distrib, Finset.smul_sum, smul_smul, MvPolynomial.pderiv_X,
        Pi.single_apply]
      congr 1
      · symm
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          have hne : p ≠ q := hqp.symm
          simp [hne]
        · intro hp
          exact False.elim (hp (Finset.mem_univ p))

end AbstractPullback

/-- First counterexample element `γ₁ = !![1, t; t, 1 + t²] ∈ SL_2(ℂ⟦t⟧)`. -/
noncomputable def gamma1 : Matrix.SpecialLinearGroup (Fin 2) BaseRing :=
  ⟨!![1, t; t, 1 + t ^ 2], by
    rw [Matrix.det_fin_two_of]
    ring⟩

/-- Second counterexample element `γ₂ = !![1, 1; t², 1 + t²] ∈ SL_2(ℂ⟦t⟧)`, sharing the exact
characteristic polynomial and Weyl discriminant of `γ₁`. -/
noncomputable def gamma2 : Matrix.SpecialLinearGroup (Fin 2) BaseRing :=
  ⟨!![1, 1; t ^ 2, 1 + t ^ 2], by
    rw [Matrix.det_fin_two_of]
    ring⟩

lemma charpoly_fin_two_eq {S : Type} [CommRing S] [Nontrivial S] (M : Matrix (Fin 2) (Fin 2) S) :
    M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

lemma charpoly_gamma1_eq :
    gamma1.1.charpoly = Polynomial.X ^ 2 - Polynomial.C (2 + t ^ 2) * Polynomial.X + 1 := by
  rw [charpoly_fin_two_eq]
  have htr : gamma1.1 0 0 + gamma1.1 1 1 = 2 + t ^ 2 := by
    show (1 : BaseRing) + (1 + t ^ 2) = 2 + t ^ 2; ring
  have hdet : gamma1.1 0 0 * gamma1.1 1 1 - gamma1.1 0 1 * gamma1.1 1 0 = 1 := by
    show (1 : BaseRing) * (1 + t ^ 2) - t * t = 1; ring
  rw [htr, hdet, map_one]

lemma charpoly_gamma2_eq :
    gamma2.1.charpoly = Polynomial.X ^ 2 - Polynomial.C (2 + t ^ 2) * Polynomial.X + 1 := by
  rw [charpoly_fin_two_eq]
  have htr : gamma2.1 0 0 + gamma2.1 1 1 = 2 + t ^ 2 := by
    show (1 : BaseRing) + (1 + t ^ 2) = 2 + t ^ 2; ring
  have hdet : gamma2.1 0 0 * gamma2.1 1 1 - gamma2.1 0 1 * gamma2.1 1 0 = 1 := by
    show (1 : BaseRing) * (1 + t ^ 2) - 1 * t ^ 2 = 1; ring
  rw [htr, hdet, map_one]

lemma weylDiscriminant_gamma1_eq_gamma2 :
    weylDiscriminant gamma1 = weylDiscriminant gamma2 := by
  simp only [weylDiscriminant, charpoly_gamma1_eq, charpoly_gamma2_eq]

lemma disc_series_ne_zero : (4 : BaseRing) * t ^ 2 + t ^ 4 ≠ 0 := by
  intro h
  have hc := congr_arg (PowerSeries.coeff (R := ℂ) 2) h
  have h2 : (PowerSeries.coeff (R := ℂ) 2) ((4 : BaseRing) * t ^ 2 + t ^ 4) = 4 := by
    have h4 : (4 : BaseRing) = PowerSeries.C (4 : ℂ) := (map_ofNat PowerSeries.C 4).symm
    rw [map_add, h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    norm_num
  rw [map_zero, h2] at hc
  norm_num at hc

lemma separable_common_charpoly :
    (Polynomial.map (algebraMap BaseRing GenericField)
      (Polynomial.X ^ 2 - Polynomial.C (2 + t ^ 2) * Polynomial.X + 1)).Separable := by
  let ι := algebraMap BaseRing GenericField
  let s : GenericField := ι (2 + t ^ 2)
  let f : Polynomial GenericField := Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + 1
  have hmap : Polynomial.map ι
      (Polynomial.X ^ 2 - Polynomial.C (2 + t ^ 2) * Polynomial.X + 1) = f := by
    simp [f, s]
  rw [hmap]
  have hdf : Polynomial.derivative f = Polynomial.C 2 * Polynomial.X - Polynomial.C s := by
    simp only [f, map_add, map_sub, Polynomial.derivative_one, add_zero,
      Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X]
    norm_num
  have hΔ_eq : s ^ 2 - 4 = ι ((4 : BaseRing) * t ^ 2 + t ^ 4) := by
    have hR : (2 + t ^ 2 : BaseRing) ^ 2 - 4 = (4 : BaseRing) * t ^ 2 + t ^ 4 := by ring
    rw [← hR, map_sub, map_pow, map_ofNat]
  have hΔ_nz : s ^ 2 - 4 ≠ 0 := by
    rw [hΔ_eq]
    intro h0
    apply disc_series_ne_zero
    exact IsFractionRing.injective BaseRing GenericField (by simpa [ι] using h0)
  refine ⟨Polynomial.C (-(4 * (s ^ 2 - 4)⁻¹)),
    Polynomial.C ((s ^ 2 - 4)⁻¹) * (Polynomial.C 2 * Polynomial.X - Polynomial.C s), ?_⟩
  rw [hdf]
  have hbez : Polynomial.C (-(4 : GenericField)) * f +
      (Polynomial.C 2 * Polynomial.X - Polynomial.C s) *
        (Polynomial.C 2 * Polynomial.X - Polynomial.C s) =
      Polynomial.C (s ^ 2 - 4) := by
    have hexp : Polynomial.C (-(4 : GenericField)) * f +
        (Polynomial.C 2 * Polynomial.X - Polynomial.C s) *
          (Polynomial.C 2 * Polynomial.X - Polynomial.C s) =
        Polynomial.C s ^ 2 - Polynomial.C 4 := by
      simp only [f]
      have h2 : (Polynomial.C (2 : GenericField)) = 2 := map_ofNat Polynomial.C 2
      have h4 : (Polynomial.C (4 : GenericField)) = 4 := map_ofNat Polynomial.C 4
      have hn4 : Polynomial.C (-(4 : GenericField)) = -4 := by rw [map_neg, h4]
      rw [h2, h4, hn4]
      ring
    rw [hexp, ← map_pow, ← map_sub]
  calc Polynomial.C (-(4 * (s ^ 2 - 4)⁻¹)) * f +
        Polynomial.C ((s ^ 2 - 4)⁻¹) * (Polynomial.C 2 * Polynomial.X - Polynomial.C s) *
          (Polynomial.C 2 * Polynomial.X - Polynomial.C s)
      = Polynomial.C ((s ^ 2 - 4)⁻¹) *
          (Polynomial.C (-(4 : GenericField)) * f +
            (Polynomial.C 2 * Polynomial.X - Polynomial.C s) *
              (Polynomial.C 2 * Polynomial.X - Polynomial.C s)) := by
        have hc : Polynomial.C (-(4 * (s ^ 2 - 4)⁻¹)) =
            Polynomial.C ((s ^ 2 - 4)⁻¹) * Polynomial.C (-(4 : GenericField)) := by
          rw [← map_mul]; congr 1; ring
        rw [hc]
        ring
    _ = Polynomial.C ((s ^ 2 - 4)⁻¹) * Polynomial.C (s ^ 2 - 4) := by rw [hbez]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hΔ_nz, Polynomial.C_1]

lemma isGenericRegularSemisimple_of_trace_det {γ : Matrix.SpecialLinearGroup (Fin 2) BaseRing}
    (htr : γ.1 0 0 + γ.1 1 1 = 2 + t ^ 2) :
    IsGenericRegularSemisimple γ := by
  rw [IsGenericRegularSemisimple, charpoly_fin_two_eq]
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, γ.2]
  have h1 : (γ.1.map (algebraMap BaseRing GenericField)) 0 0 +
      (γ.1.map (algebraMap BaseRing GenericField)) 1 1 =
      algebraMap BaseRing GenericField (2 + t ^ 2) := by
    rw [← htr, map_add]; rfl
  have h2 : (γ.1.map (algebraMap BaseRing GenericField)) 0 0 *
        (γ.1.map (algebraMap BaseRing GenericField)) 1 1 -
      (γ.1.map (algebraMap BaseRing GenericField)) 0 1 *
        (γ.1.map (algebraMap BaseRing GenericField)) 1 0 = 1 := by
    change algebraMap BaseRing GenericField (γ.1 0 0) *
        algebraMap BaseRing GenericField (γ.1 1 1) -
      algebraMap BaseRing GenericField (γ.1 0 1) *
        algebraMap BaseRing GenericField (γ.1 1 0) = 1
    rw [← map_mul, ← map_mul, ← map_sub, hdet, map_one]
  rw [h1, h2, map_one]
  simpa using separable_common_charpoly

lemma sum_pderiv_det_fin_two {Q : Type} [AddCommGroup Q] [Module BaseRing Q]
    (w : Fin 2 × Fin 2 → Q) :
    (∑ p : Fin 2 × Fin 2, evalId 2 (MvPolynomial.pderiv p ((genericMatrix 2).det - 1)) • w p) =
      w (0, 0) + w (1, 1) := by
  have hp : ∀ p : Fin 2 × Fin 2,
      evalId 2 (MvPolynomial.pderiv p ((genericMatrix 2).det - 1)) =
        if p = (0, 0) ∨ p = (1, 1) then 1 else 0 := by
    rintro ⟨i, j⟩
    rw [Matrix.det_fin_two]
    simp only [genericMatrix, Matrix.of_apply, map_sub, Derivation.leibniz,
      smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X, Pi.single_apply, evalId_X]
    fin_cases i <;> fin_cases j <;> simp
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    hp, hp, hp, hp]
  simp

lemma sum_pderiv_comm_fin_two {Q : Type} [AddCommGroup Q] [Module BaseRing Q]
    (γ : Matrix.SpecialLinearGroup (Fin 2) BaseRing) (i j : Fin 2)
    (w : Fin 2 × Fin 2 → Q) :
    (∑ p : Fin 2 × Fin 2, evalId 2 (MvPolynomial.pderiv p (commutatorPoly γ i j)) • w p) =
      (γ.1 0 j • w (i, 0) + γ.1 1 j • w (i, 1)) -
        (γ.1 i 0 • w (0, j) + γ.1 i 1 • w (1, j)) := by
  have hX : ∀ (a b : Fin 2) (r : BaseRing),
      (∑ p : Fin 2 × Fin 2,
        evalId 2 (MvPolynomial.pderiv p (MvPolynomial.X (a, b) * MvPolynomial.C r)) • w p) =
        r • w (a, b) := by
    intro a b r
    rw [Finset.sum_eq_single (a, b)]
    · simp [MvPolynomial.pderiv_X, evalId]
    · intro p _ hp
      have hne : (a, b) ≠ p := hp.symm
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [commutatorPoly_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [map_sub, map_add, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm (MvPolynomial.C _)]
  rw [hX, hX, hX, hX]

/-- Abstract criterion for `pullbackDefect > 0` on a matrix-polynomial quotient over `R`. -/
lemma pullbackDefect_span_pos {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    (ev : MvPolynomial (Fin 2 × Fin 2) R →ₐ[R] R)
    (S : Set (MvPolynomial (Fin 2 × Fin 2) R))
    (hker : Ideal.span S ≤ RingHom.ker ev.toRingHom)
    {s : R} (hs : s ∈ nonZeroDivisors R)
    (hmem : MvPolynomial.C s * (MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0)) ∈ Ideal.span S)
    (w : Fin 2 × Fin 2 → Q)
    (hgen : ∀ f ∈ S, (∑ p : Fin 2 × Fin 2, ev (MvPolynomial.pderiv p f) • w p) = 0)
    (hw : w (0, 1) - w (1, 0) ≠ 0) :
    0 < pullbackDefect (Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf)) := by
  let B := MvPolynomial (Fin 2 × Fin 2) R ⧸ Ideal.span S
  let mk : MvPolynomial (Fin 2 × Fin 2) R →+* B := Ideal.Quotient.mk (Ideal.span S)
  obtain ⟨d, hadd, halg, hleib, hdX⟩ := exists_quotientDeriv ev S hker w hgen
  have hsb : algebraMap R B s * (mk (MvPolynomial.X (0, 1)) - mk (MvPolynomial.X (1, 0))) = 0 := by
    have halg_s : algebraMap R B s = mk (MvPolynomial.C s) := rfl
    rw [halg_s, ← map_sub, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  refine pullbackDefect_pos_of_torsion_deriv
    (Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf)) hs hsb d hadd halg hleib ?_
  have hneg : d (-mk (MvPolynomial.X (1, 0))) = -d (mk (MvPolynomial.X (1, 0))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd, neg_add_cancel]
    simpa using halg 0
  rw [sub_eq_add_neg, hadd, hneg, hdX 0 1, hdX 1 0, ← sub_eq_add_neg]
  exact hw

lemma neronDefect_gamma1_pos : 0 < neronDefect (mkIdentitySection gamma1) := by
  let S : Set (MvPolynomial (Fin 2 × Fin 2) BaseRing) :=
    {(genericMatrix 2).det - 1} ∪ Set.range fun p : Fin 2 × Fin 2 => commutatorPoly gamma1 p.1 p.2
  have hmem : MvPolynomial.C t * (MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0)) ∈
      Ideal.span S := by
    have h00 : commutatorPoly gamma1 0 0 ∈ Ideal.span S :=
      Ideal.subset_span (Or.inr ⟨(0, 0), rfl⟩)
    have hform : commutatorPoly gamma1 0 0 =
        MvPolynomial.C t * (MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0)) := by
      rw [commutatorPoly_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      show (MvPolynomial.X (0, 0) * MvPolynomial.C 1 +
          MvPolynomial.X (0, 1) * MvPolynomial.C t) -
        (MvPolynomial.C 1 * MvPolynomial.X (0, 0) +
          MvPolynomial.C t * MvPolynomial.X (1, 0)) =
        MvPolynomial.C t * (MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0))
      rw [map_one]
      ring
    rwa [hform] at h00
  let cc : BaseRing →+* ℂ := PowerSeries.constantCoeff
  let _ : Module BaseRing ℂ := Module.compHom ℂ cc
  let w : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else 0
  have hsmul : ∀ (r : BaseRing) (z : ℂ), r • z = cc r * z := fun _ _ => rfl
  have hct : cc t = 0 := PowerSeries.constantCoeff_X
  have hgen : ∀ f ∈ S, (∑ p : Fin 2 × Fin 2, evalId 2 (MvPolynomial.pderiv p f) • w p) = 0 := by
    rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
    · rw [sum_pderiv_det_fin_two]; simp [w]
    · rw [sum_pderiv_comm_fin_two, hsmul, hsmul, hsmul, hsmul]
      fin_cases i <;> fin_cases j <;> simp [w, gamma1, hct]
  have hw : w (0, 1) - w (1, 0) ≠ 0 := by simp [w]
  exact pullbackDefect_span_pos (evalId 2) S (centralizerIdeal_le_ker_evalId gamma1)
    (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero) hmem w hgen hw

lemma cyclic_of_quotient_rels {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) (mk : MvPolynomial (Fin 2 × Fin 2) R →ₐ[R] B)
    (hsurj : Function.Surjective mk)
    (half s : R) (h2h : (2 : R) * half = 1)
    (hdet : mk ((MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) - 1) = 0)
    (hc00 : mk (MvPolynomial.C s * MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0)) = 0)
    (hc01 : mk (MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1) +
      MvPolynomial.C s * MvPolynomial.X (0, 1)) = 0)
    (heval : ∀ i j : Fin 2, ε (mk (MvPolynomial.X (i, j))) = if i = j then 1 else 0) :
    letI : Module B R := Module.compHom R ε.toRingHom
    ∀ b : B, ∃ r : R,
      (TensorProduct.tmul B (KaehlerDifferential.D R B b) (1 : R) :
        TensorProduct B (KaehlerDifferential R B) R) =
      r • TensorProduct.tmul B
        (KaehlerDifferential.D R B (mk (MvPolynomial.X (0, 1)))) (1 : R) := by
  let _ : Module B R := Module.compHom R ε.toRingHom
  let dX : Fin 2 × Fin 2 → TensorProduct B (KaehlerDifferential R B) R := fun p =>
    TensorProduct.tmul B (KaehlerDifferential.D R B (mk (MvPolynomial.X p))) (1 : R)
  have hrel : ∀ f : MvPolynomial (Fin 2 × Fin 2) R, mk f = 0 →
      (∑ p : Fin 2 × Fin 2, ε (mk (MvPolynomial.pderiv p f)) • dX p) = 0 := by
    intro f hf
    have h := quotient_tmul_D_eq_sum ε mk f
    rw [hf, map_zero, TensorProduct.zero_tmul] at h
    exact h.symm
  have heC : ∀ r : R, ε (mk (MvPolynomial.C r)) = r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hsumX : ∀ q : Fin 2 × Fin 2,
      (∑ p : Fin 2 × Fin 2, ε (mk (MvPolynomial.pderiv p (MvPolynomial.X q))) • dX p) = dX q := by
    intro q
    rw [Finset.sum_eq_single q]
    · simp [MvPolynomial.pderiv_X]
    · intro p _ hp
      have hne : q ≠ p := hp.symm
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsumCX : ∀ (c : R) (q : Fin 2 × Fin 2),
      (∑ p : Fin 2 × Fin 2,
        ε (mk (MvPolynomial.pderiv p (MvPolynomial.C c * MvPolynomial.X q))) • dX p) =
        c • dX q := by
    intro c q
    rw [Finset.sum_eq_single q]
    · simp only [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
        Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, heC]
    · intro p _ hp
      have hne : q ≠ p := hp.symm
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hr1 : dX (0, 0) + dX (1, 1) = 0 := by
    have h := hrel _ hdet
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [MvPolynomial.pderiv_X, Pi.single_apply, heval] using h
  have hr2 : dX (1, 0) = s • dX (0, 1) := by
    have h := hrel _ hc00
    simp only [map_sub, sub_smul, Finset.sum_sub_distrib, hsumCX, hsumX] at h
    exact (eq_of_sub_eq_zero h).symm
  have hr3 : dX (0, 0) - dX (1, 1) + s • dX (0, 1) = 0 := by
    have h := hrel _ hc01
    simp only [map_add, map_sub, add_smul, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hsumCX, hsumX] at h
    exact h
  have hd11_neg : dX (1, 1) = -dX (0, 0) := eq_neg_of_add_eq_zero_right hr1
  have hd00 : dX (0, 0) = (-(half * s)) • dX (0, 1) := by
    have h2 : (2 : R) • dX (0, 0) = (-s) • dX (0, 1) := by
      rw [two_smul, neg_smul]
      rw [hd11_neg, sub_neg_eq_add] at hr3
      exact eq_neg_of_add_eq_zero_left hr3
    have hmul := congr_arg (fun z => half • z) h2
    simp only [smul_smul] at hmul
    have hlhs : half * (2 : R) = 1 := by rw [mul_comm]; exact h2h
    rwa [hlhs, one_smul, mul_neg] at hmul
  have hd11 : dX (1, 1) = (half * s) • dX (0, 1) := by
    rw [hd11_neg, hd00, neg_smul, neg_neg]
  have hcoord : ∀ p : Fin 2 × Fin 2, ∃ r : R, dX p = r • dX (0, 1) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact ⟨-(half * s), hd00⟩
    · exact ⟨1, (one_smul R _).symm⟩
    · exact ⟨s, hr2⟩
    · exact ⟨half * s, hd11⟩
  intro b
  obtain ⟨f, rfl⟩ := hsurj b
  rw [quotient_tmul_D_eq_sum ε mk f]
  have hmem : (∑ p : Fin 2 × Fin 2, ε (mk (MvPolynomial.pderiv p f)) • dX p) ∈
      Submodule.span R {dX (0, 1)} := by
    refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨c, hc⟩ := hcoord p
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨r, hr.symm⟩

/-- Abstract calculation of `pullbackDefect = 0` for the smooth centralizer quotient over any
integral domain `R` in which `2` is invertible. -/
lemma pullbackDefect_span_eq_zero {R : Type} [CommRing R] [IsDomain R]
    (ev : MvPolynomial (Fin 2 × Fin 2) R →ₐ[R] R)
    (heval : ∀ i j : Fin 2, ev (MvPolynomial.X (i, j)) = if i = j then 1 else 0)
    (S : Set (MvPolynomial (Fin 2 × Fin 2) R))
    (hker : Ideal.span S ≤ RingHom.ker ev.toRingHom)
    (half s : R) (h2h : (2 : R) * half = 1)
    (hdet : (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) - 1 ∈ Ideal.span S)
    (hc00 : MvPolynomial.C s * MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0) ∈ Ideal.span S)
    (hc01 : MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1) +
      MvPolynomial.C s * MvPolynomial.X (0, 1) ∈ Ideal.span S)
    (w : Fin 2 × Fin 2 → R)
    (hgen : ∀ f ∈ S, (∑ p : Fin 2 × Fin 2, ev (MvPolynomial.pderiv p f) • w p) = 0)
    (hw01 : w (0, 1) = 1) :
    pullbackDefect (Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf)) = 0 := by
  let ε := Ideal.Quotient.liftₐ (Ideal.span S) ev (fun _ hf => hker hf)
  let mk := Ideal.Quotient.mkₐ R (Ideal.span S)
  obtain ⟨d, hadd, halg, hleib, hdX⟩ := exists_quotientDeriv ev S hker w hgen
  refine pullbackDefect_eq_zero_of_cyclic_deriv ε (mk (MvPolynomial.X (0, 1)))
    (cyclic_of_quotient_rels ε mk Ideal.Quotient.mk_surjective half s h2h
      (Ideal.Quotient.eq_zero_iff_mem.mpr hdet)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hc00)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hc01)
      (fun i j => heval i j))
    d hadd halg hleib ?_
  exact (hdX 0 1).trans hw01

lemma neronDefect_gamma2_eq_zero : neronDefect (mkIdentitySection gamma2) = 0 := by
  let S : Set (MvPolynomial (Fin 2 × Fin 2) BaseRing) :=
    {(genericMatrix 2).det - 1} ∪ Set.range fun p : Fin 2 × Fin 2 => commutatorPoly gamma2 p.1 p.2
  let half : BaseRing := PowerSeries.C (2⁻¹ : ℂ)
  have htwo_half : (2 : BaseRing) * half = 1 := by
    have h2 : (2 : BaseRing) = PowerSeries.C (2 : ℂ) := map_ofNat PowerSeries.C 2
    rw [h2, ← map_mul]
    norm_num
  have hdet : (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) - 1 ∈ Ideal.span S := by
    have hmem : (genericMatrix 2).det - 1 ∈ Ideal.span S := Ideal.subset_span (Or.inl rfl)
    rwa [Matrix.det_fin_two] at hmem
  have hg00 : gamma2.1 0 0 = 1 := rfl
  have hg01 : gamma2.1 0 1 = 1 := rfl
  have hg10 : gamma2.1 1 0 = t ^ 2 := rfl
  have hg11 : gamma2.1 1 1 = 1 + t ^ 2 := rfl
  have hc00 : MvPolynomial.C (t ^ 2) * MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0) ∈
      Ideal.span S := by
    have hmem : commutatorPoly gamma2 0 0 ∈ Ideal.span S :=
      Ideal.subset_span (Or.inr ⟨(0, 0), rfl⟩)
    have hform : commutatorPoly gamma2 0 0 =
        MvPolynomial.C (t ^ 2) * MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0) := by
      rw [commutatorPoly_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, hg00, hg01, hg10, map_one]
      ring
    rwa [hform] at hmem
  have hc01 : MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1) +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X (0, 1) ∈ Ideal.span S := by
    have hmem : commutatorPoly gamma2 0 1 ∈ Ideal.span S :=
      Ideal.subset_span (Or.inr ⟨(0, 1), rfl⟩)
    have hform : commutatorPoly gamma2 0 1 =
        MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1) +
          MvPolynomial.C (t ^ 2) * MvPolynomial.X (0, 1) := by
      rw [commutatorPoly_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, hg00, hg01, hg11,
        map_add, map_one]
      ring
    rwa [hform] at hmem
  let w : Fin 2 × Fin 2 → BaseRing := fun p =>
    if p = (0, 0) then -(half * t ^ 2)
    else if p = (0, 1) then 1
    else if p = (1, 0) then t ^ 2
    else half * t ^ 2
  have hgen : ∀ f ∈ S, (∑ p : Fin 2 × Fin 2, evalId 2 (MvPolynomial.pderiv p f) • w p) = 0 := by
    rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
    · rw [sum_pderiv_det_fin_two]; simp [w]
    · rw [sum_pderiv_comm_fin_two]
      simp only [smul_eq_mul]
      have hw00 : w (0, 0) = -(half * t ^ 2) := rfl
      have hw01 : w (0, 1) = 1 := rfl
      have hw10 : w (1, 0) = t ^ 2 := rfl
      have hw11 : w (1, 1) = half * t ^ 2 := by simp [w]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          hw00, hw01, hw10, hw11, hg00, hg01, hg10, hg11]
      · ring
      · calc 1 * -(half * t ^ 2) + (1 + t ^ 2) * 1 - (1 * 1 + 1 * (half * t ^ 2))
            = (1 - (2 : BaseRing) * half) * t ^ 2 := by ring
          _ = 0 := by rw [htwo_half, sub_self, zero_mul]
      · calc 1 * t ^ 2 + t ^ 2 * (half * t ^ 2) -
              (t ^ 2 * -(half * t ^ 2) + (1 + t ^ 2) * t ^ 2)
            = ((2 : BaseRing) * half - 1) * t ^ 4 := by ring
          _ = 0 := by rw [htwo_half, sub_self, zero_mul]
      · ring
  exact pullbackDefect_span_eq_zero (evalId 2) (fun i j => evalId_X i j) S
    (centralizerIdeal_le_ker_evalId gamma2) half (t ^ 2) htwo_half hdet hc00 hc01 w hgen rfl

theorem not_main : ¬ (∀ n : ℕ, 2 ≤ n →
    ∃ F : BaseRing → ℕ∞,
      ∀ (γ : Matrix.SpecialLinearGroup (Fin n) BaseRing)
        (ε : CentralizerAlgebra n γ →ₐ[BaseRing] BaseRing),
        IsGenericRegularSemisimple γ →
        IsIdentitySection ε →
        neronDefect ε = F (weylDiscriminant γ)) := by
  intro h
  obtain ⟨F, hF⟩ := h 2 le_rfl
  have htr1 : gamma1.1 0 0 + gamma1.1 1 1 = 2 + t ^ 2 := by
    show (1 : BaseRing) + (1 + t ^ 2) = 2 + t ^ 2; ring
  have htr2 : gamma2.1 0 0 + gamma2.1 1 1 = 2 + t ^ 2 := by
    show (1 : BaseRing) + (1 + t ^ 2) = 2 + t ^ 2; ring
  have h1 := hF gamma1 (mkIdentitySection gamma1)
    (isGenericRegularSemisimple_of_trace_det htr1) (isIdentitySection_mk gamma1)
  have h2 := hF gamma2 (mkIdentitySection gamma2)
    (isGenericRegularSemisimple_of_trace_det htr2) (isIdentitySection_mk gamma2)
  rw [weylDiscriminant_gamma1_eq_gamma2, ← h2, neronDefect_gamma2_eq_zero] at h1
  exact (ne_of_gt neronDefect_gamma1_pos) h1

end Mo141951Disproof

/-- The Neron defect of smoothness of `I_γ` along its identity section is not determined by the
Weyl discriminant of `γ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141951.main) :=
  Mo141951Disproof.not_main
