import Mathlib

/-!
# Adelic functions of moderate growth

Source: https://mathoverflow.net/questions/444172

For `f : GL_2(𝔸_ℚ) → ℂ`, where `‖g‖_v = max_{1 ≤ i, j ≤ 2} (|g_{ij}|_v, |(g⁻¹)_{ij}|_v)` for each
place `v` of `ℚ`, consider three definitions of `f` being slowly increasing:
1. For all `x ∈ GL_2(𝔸_f)`, there exist `C, N > 0` such that `|f(x y)| ≤ C ‖y‖_∞^N` for all
   `y ∈ GL_2(ℝ)`.
2. There exist `C, N > 0` such that `|f(g)| ≤ C (sup_v ‖g‖_v)^N` for all `g ∈ GL_2(𝔸_ℚ)`.
3. There exist `C, N > 0` such that `|f(g)| ≤ C (∏_v ‖g‖_v)^N` for all `g ∈ GL_2(𝔸_ℚ)`.

Assuming `f` satisfies all the other conditions for an automorphic form (left `GL_2(ℚ)`-invariance,
right `K`-finiteness, smoothness, and `Z(g)`-finiteness), are these three definitions equivalent?
-/

open scoped ContDiff Matrix Matrix.Norms.Frobenius
open NumberField IsDedekindDomain

namespace OMA.S_mo_444172

/-- The adele ring `𝔸_ℚ` of `ℚ`. -/
abbrev AdeleQ : Type := NumberField.AdeleRing ℤ ℚ

/-- The finite adele ring `𝔸_f` of `ℚ`. -/
abbrev FiniteAdeleQ : Type := IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- The general linear group `GL_2(R)` over a commutative ring `R`. -/
abbrev GL2 (R : Type*) [CommRing R] : Type _ := Matrix.GeneralLinearGroup (Fin 2) R

/-- The places of `ℚ`: `none` is the unique archimedean place `∞`, and `some v` is the
non-archimedean place attached to a prime `v : HeightOneSpectrum ℤ`. -/
abbrev PlaceQ : Type := Option (HeightOneSpectrum ℤ)

/-- Canonical ring isomorphism between the infinite adele ring of `ℚ` and `ℝ`. -/
noncomputable def infAdeleEquivReal : NumberField.InfiniteAdeleRing ℚ ≃+* ℝ where
  toFun a := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    (a Rat.infinitePlace)
  invFun r v :=
    (Subsingleton.elim Rat.infinitePlace v) ▸
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm r
  left_inv a := funext fun v =>
    Subsingleton.elim Rat.infinitePlace v ▸
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm_apply_apply
        (a Rat.infinitePlace)
  right_inv r :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).apply_symm_apply r
  map_mul' a b := map_mul _ (a Rat.infinitePlace) (b Rat.infinitePlace)
  map_add' a b := map_add _ (a Rat.infinitePlace) (b Rat.infinitePlace)

/-- Canonical ring isomorphism `𝔸_ℚ ≃+* ℝ × 𝔸_f`. -/
noncomputable def adeleEquivProd : AdeleQ ≃+* ℝ × FiniteAdeleQ :=
  RingEquiv.prodCongr infAdeleEquivReal (RingEquiv.refl FiniteAdeleQ)

/-- Canonical multiplicative isomorphism `M_2(R × S) ≃* M_2(R) × M_2(S)`. -/
def matrixProdMulEquiv (R S : Type*) [CommRing R] [CommRing S] :
    Matrix (Fin 2) (Fin 2) (R × S) ≃* Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S where
  toFun M := (Matrix.of fun i j => (M i j).1, Matrix.of fun i j => (M i j).2)
  invFun P := Matrix.of fun i j => (P.1 i j, P.2 i j)
  left_inv _ := Matrix.ext fun _ _ => Prod.mk.eta
  right_inv _ := Prod.ext (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl)
  map_mul' M N := Prod.ext
    (Matrix.ext fun i j =>
      (Prod.fst_sum (s := Finset.univ) (f := fun k : Fin 2 => M i k * N k j)))
    (Matrix.ext fun i j =>
      (Prod.snd_sum (s := Finset.univ) (f := fun k : Fin 2 => M i k * N k j)))

/-- Canonical group isomorphism `GL_2(𝔸_ℚ) ≃* GL_2(ℝ) × GL_2(𝔸_f)`. -/
noncomputable def gl2AdeleEquiv : GL2 AdeleQ ≃* GL2 ℝ × GL2 FiniteAdeleQ :=
  ((Units.mapEquiv adeleEquivProd.mapMatrix.toMulEquiv).trans
    (Units.mapEquiv (matrixProdMulEquiv ℝ FiniteAdeleQ))).trans MulEquiv.prodUnits

/-- Diagonal embedding `GL_2(ℚ) →* GL_2(𝔸_ℚ)`. -/
noncomputable def gl2RatToAdele : GL2 ℚ →* GL2 AdeleQ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ AdeleQ)

/-- Factor embedding `GL_2(𝔸_f) →* GL_2(𝔸_ℚ)`, `x ↦ (1, x)`. -/
noncomputable def gl2FiniteToAdele : GL2 FiniteAdeleQ →* GL2 AdeleQ :=
  gl2AdeleEquiv.symm.toMonoidHom.comp (MonoidHom.inr (GL2 ℝ) (GL2 FiniteAdeleQ))

/-- Factor embedding `GL_2(ℝ) →* GL_2(𝔸_ℚ)`, `y ↦ (y, 1)`. -/
noncomputable def gl2RealToAdele : GL2 ℝ →* GL2 AdeleQ :=
  gl2AdeleEquiv.symm.toMonoidHom.comp (MonoidHom.inl (GL2 ℝ) (GL2 FiniteAdeleQ))

/-- Archimedean matrix norm `‖y‖_∞ = max_{1 ≤ i, j ≤ 2} max(|y_{ij}|, |(y⁻¹)_{ij}|)`. -/
noncomputable def archNorm (y : GL2 ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 =>
    max |y.1 p.1 p.2| |(y⁻¹).1 p.1 p.2|

/-- Non-archimedean matrix norm `‖x‖_v = max_{1 ≤ i, j ≤ 2} max(|x_{ij}|_v, |(x⁻¹)_{ij}|_v)`
at a finite place `v` of `ℚ`, using the normalized `p`-adic absolute value (`|p|_p = p⁻¹`). -/
noncomputable def finPlaceNorm (v : HeightOneSpectrum ℤ) (x : GL2 FiniteAdeleQ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 =>
    max ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (x.1 p.1 p.2 v)‖
        ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v ((x⁻¹).1 p.1 p.2 v)‖

/-- Local norm `‖g‖_v = max_{1 ≤ i, j ≤ 2} max(|g_{ij}|_v, |(g⁻¹)_{ij}|_v)` for `g ∈ GL_2(𝔸_ℚ)`
and a place `v` of `ℚ`. -/
noncomputable def placeNorm : PlaceQ → GL2 AdeleQ → ℝ
  | none, g => archNorm (gl2AdeleEquiv g).1
  | some v, g => finPlaceNorm v (gl2AdeleEquiv g).2

/-- Definition 1 of slowly increasing: for all `x ∈ GL_2(𝔸_f)`, there exist `C, N > 0`
such that `|f(x y)| ≤ C ‖y‖_∞^N` for all `y ∈ GL_2(ℝ)`. -/
def SlowlyIncreasing1 (f : GL2 AdeleQ → ℂ) : Prop :=
  ∀ x : GL2 FiniteAdeleQ, ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ y : GL2 ℝ, ‖f (gl2FiniteToAdele x * gl2RealToAdele y)‖ ≤ C * archNorm y ^ N

/-- Definition 2 of slowly increasing: there exist constants `C, N > 0` such that
`|f(g)| ≤ C (sup_v ‖g‖_v)^N` for all `g ∈ GL_2(𝔸_ℚ)`. -/
def SlowlyIncreasing2 (f : GL2 AdeleQ → ℂ) : Prop :=
  ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ g : GL2 AdeleQ, ‖f g‖ ≤ C * (⨆ v : PlaceQ, placeNorm v g) ^ N

/-- Definition 3 of slowly increasing: there exist constants `C, N > 0` such that
`|f(g)| ≤ C (∏_v ‖g‖_v)^N` for all `g ∈ GL_2(𝔸_ℚ)`. -/
def SlowlyIncreasing3 (f : GL2 AdeleQ → ℂ) : Prop :=
  ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ g : GL2 AdeleQ, ‖f g‖ ≤ C * (∏ᶠ v : PlaceQ, placeNorm v g) ^ N

/-- Left `GL_2(ℚ)`-invariance of `f : GL_2(𝔸_ℚ) → ℂ`. -/
def IsLeftGL2QInvariant (f : GL2 AdeleQ → ℂ) : Prop :=
  ∀ (γ : GL2 ℚ) (g : GL2 AdeleQ), f (gl2RatToAdele γ * g) = f g

/-- Membership in the standard maximal compact subgroup
`K = O_2(ℝ) × ∏_p GL_2(ℤ_p)` of `GL_2(𝔸_ℚ)`. -/
def IsInMaximalCompact (k : GL2 AdeleQ) : Prop :=
  (gl2AdeleEquiv k).1.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
    ∀ (v : HeightOneSpectrum ℤ) (i j : Fin 2),
      (gl2AdeleEquiv k).2.1 i j v ∈ v.adicCompletionIntegers ℚ ∧
      ((gl2AdeleEquiv k).2⁻¹).1 i j v ∈ v.adicCompletionIntegers ℚ

/-- Right `K`-finiteness: the `ℂ`-span of right `K`-translates of `f` is finite-dimensional. -/
def IsRightKFinite (f : GL2 AdeleQ → ℂ) : Prop :=
  Module.Finite ℂ (Submodule.span ℂ
    {h : GL2 AdeleQ → ℂ | ∃ k : GL2 AdeleQ, IsInMaximalCompact k ∧ h = fun g => f (g * k)})

/-- Adelic smoothness of `f : GL_2(𝔸_ℚ) → ℂ`: smooth (`C^∞`) in the archimedean variable
`y ∈ GL_2(ℝ)` for every `x ∈ GL_2(𝔸_f)`, and right-invariant under an open subgroup of
`GL_2(𝔸_f)`. -/
def IsAdelicSmooth (f : GL2 AdeleQ → ℂ) : Prop :=
  (∀ x : GL2 FiniteAdeleQ, ∃ F : Matrix (Fin 2) (Fin 2) ℝ → ℂ,
    ContDiffOn ℝ ∞ F {M | IsUnit M.det} ∧
    ∀ y : GL2 ℝ, F y.1 = f (gl2FiniteToAdele x * gl2RealToAdele y)) ∧
  (∃ U : Subgroup (GL2 FiniteAdeleQ), IsOpen (U : Set (GL2 FiniteAdeleQ)) ∧
    ∀ (g : GL2 AdeleQ) (u : U), f (g * gl2FiniteToAdele u.1) = f g)

/-- Matrix exponential `exp(X) ∈ GL_2(ℝ)` for `X ∈ gl_2(ℝ) = M_2(ℝ)`. -/
noncomputable def gl2RealExp (X : Matrix (Fin 2) (Fin 2) ℝ) : GL2 ℝ :=
  ⟨NormedSpace.exp X, NormedSpace.exp (-X),
    (Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X))).symm.trans
      ((add_neg_cancel X).symm ▸ NormedSpace.exp_zero),
    (Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X))).symm.trans
      ((neg_add_cancel X).symm ▸ NormedSpace.exp_zero)⟩

/-- Right-regular infinitesimal action of `X ∈ gl_2(ℝ)` on `f : GL_2(𝔸_ℚ) → ℂ`. -/
noncomputable def lieDerivReal (X : Matrix (Fin 2) (Fin 2) ℝ)
    (f : GL2 AdeleQ → ℂ) (g : GL2 AdeleQ) : ℂ :=
  deriv (fun t : ℝ => f (g * gl2RealToAdele (gl2RealExp (t • X)))) 0

/-- Complexified right-regular infinitesimal action of `Z ∈ gl_2(ℂ)` on `f : GL_2(𝔸_ℚ) → ℂ`. -/
noncomputable def lieDerivComplex (Z : Matrix (Fin 2) (Fin 2) ℂ)
    (f : GL2 AdeleQ → ℂ) (g : GL2 AdeleQ) : ℂ :=
  lieDerivReal (Matrix.of fun i j => (Z i j).re) f g +
    Complex.I * lieDerivReal (Matrix.of fun i j => (Z i j).im) f g

/-- The complexified Lie algebra `gl_2(ℂ) = M_2(ℂ)` with the commutator Lie bracket. -/
def Gl2C : Type := Matrix (Fin 2) (Fin 2) ℂ

instance : AddCommGroup Gl2C := inferInstanceAs (AddCommGroup (Matrix (Fin 2) (Fin 2) ℂ))
instance : Ring Gl2C := inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) ℂ))
noncomputable instance : Algebra ℂ Gl2C := inferInstanceAs (Algebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
instance : LieRing Gl2C := LieRing.ofAssociativeRing
noncomputable instance : LieAlgebra ℂ Gl2C := LieAlgebra.ofAssociativeAlgebra

/-- The unique `ℂ`-algebra representation `ρ` of the universal enveloping algebra `U(gl_2(ℂ))`
on the `ℂ`-space `S` of smooth functions `GL_2(𝔸_ℚ) → ℂ` extending `lieDerivComplex`. -/
def IsInfinitesimalAction (S : Submodule ℂ (GL2 AdeleQ → ℂ))
    (ρ : UniversalEnvelopingAlgebra ℂ Gl2C →ₐ[ℂ] Module.End ℂ S) : Prop :=
  (∀ h : GL2 AdeleQ → ℂ, h ∈ S ↔ IsAdelicSmooth h) ∧
    ∀ (Z : Gl2C) (h : S) (g : GL2 AdeleQ),
      (ρ (UniversalEnvelopingAlgebra.ι ℂ Z) h).1 g =
        lieDerivComplex Z h.1 g

/-- `Z(g)`-finiteness: under the induced action of the center `Z(gl_2(ℂ))` of `U(gl_2(ℂ))` on
the space of smooth functions, the `ℂ`-span of `{ρ(z) f : z ∈ Z(gl_2(ℂ))}` is
finite-dimensional. -/
def IsZFinite (f : GL2 AdeleQ → ℂ) : Prop :=
  ∃ (S : Submodule ℂ (GL2 AdeleQ → ℂ))
    (ρ : UniversalEnvelopingAlgebra ℂ Gl2C →ₐ[ℂ] Module.End ℂ S)
    (hf : f ∈ S),
    IsInfinitesimalAction S ρ ∧
    Module.Finite ℂ (Submodule.span ℂ
      {h : GL2 AdeleQ → ℂ |
        ∃ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Gl2C),
        h = (ρ z ⟨f, hf⟩).1})

/-- Are the three definitions of slowly increasing equivalent for every function
`f : GL_2(𝔸_ℚ) → ℂ` satisfying all the other conditions for an automorphic form
(left `GL_2(ℚ)`-invariance, right `K`-finiteness, smoothness, and `Z(g)`-finiteness)? -/
theorem main :
    ∀ f : GL2 AdeleQ → ℂ,
      IsLeftGL2QInvariant f →
      IsRightKFinite f →
      IsAdelicSmooth f →
      IsZFinite f →
      ((SlowlyIncreasing1 f ↔ SlowlyIncreasing2 f) ∧
       (SlowlyIncreasing2 f ↔ SlowlyIncreasing3 f)) := by
  sorry

end OMA.S_mo_444172
