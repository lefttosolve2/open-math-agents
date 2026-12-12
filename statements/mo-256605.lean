import Mathlib

/-!
# L^2 norms of Whittaker vectors and zeros of intertwining operators

Source: https://mathoverflow.net/questions/256605

For a prime `p` and `μ, ν ∈ ℂ`, let `I(μ, ν)` be the normalized smooth principal series
representation of `GL₂(ℚ_p)` induced from the unramified character `|·|_p^μ ⊗ |·|_p^ν` of the
upper-triangular Borel subgroup `B`, with `s = μ - ν`. Let `M(s) : I(μ, ν) → I(ν, μ)` be the
standard intertwining operator `(M(s) f)(g) = ∫_{ℚ_p} f(w n(x) g) dx` (convergent for `Re(s) > 0`)
and `M*(s) := ((1 - p^(-s)) / (1 - p^(-1))) M(s)` its entire normalization. Let `ψ` be an
unramified nontrivial additive character of `ℚ_p` (trivial on `ℤ_p`, nontrivial on `p⁻¹ℤ_p`),
`W_f(g) = ∫_{ℚ_p} f(w n(x) g) ψ(-x) dx` the Jacquet–Whittaker functional (analytically continued
to all `(μ, ν) ∈ ℂ²`), and `‖W‖_K² = ∫_{ℚ_pˣ} |W(diag(y, 1))|² dˣy` the squared Kirillov model
`L²`-norm with additive Haar measure normalized by `vol(ℤ_p) = 1` and multiplicative Haar measure
`dˣy = (p / (p - 1)) |y|_p⁻¹ dy` normalized by `volˣ(ℤ_pˣ) = 1`.

This statement formalizes both parts of the MathOverflow question for every prime `p` and every
unramified additive character `ψ` (together with an explicit witness `stdPsi p`):
1. Explicit verification of the entire continuations of `M*(s)` and `W_f`, uniqueness of both
   continuations, the spherical eigenvalue `M*(s) f° = ((1 - p^(-s-1)) / (1 - p^(-1))) f°`,
   characterization of `ker M*(μ - ν)` at `μ - ν = -1` as precisely the spherical line `ℂ · f°`,
   the scalar identity `M*(-s) M*(s) f = (1 - p⁻¹)⁻² (1 - p^(s-1)) (1 - p^(-s-1)) f` for every
   smooth flat section `f`, and the spherical normalized Kirillov norm squared
   `‖W°_norm‖_K² = ((p + 1) / (p - 1)) / ((1 - p^(s-1)) (1 - p^(-s-1)))` on tempered parameters
   `Re(μ) = Re(ν) = 0` (together with real `L²`-divergence as `σ → ±1/2` along `(σ, -σ)`).
2. Negative answer to Question (1) across all natural classes of non-spherical Whittaker vectors
   normalized by `W(1) = 1`: (a) two explicit Iwahori-fixed non-spherical flat sections `f₀, f₁`
   with nonvanishing `W(1)` everywhere on `ℂ²` and identically constant tempered Kirillov norm
   squared `p / (p - 1)` and `p² / (p - 1)` (no poles at `μ - ν = ±1`); (b) an explicit smooth
   entire holomorphic non-spherical section `h` whose Whittaker function restricts on `diag(y, 1)`
   to `1_{ℤ_pˣ}(y)`, so `W_h(1) = 1` and `‖W_h‖_K² = 1` for all `μ, ν ∈ ℂ`; (c) for every
   `w ∈ ℂˣ`, a non-spherical flat section `f_w` with `W_{f_w}(1) = w - p^(-s-1)` and constant
   positive unnormalized tempered norm squared, shifting the poles away from `μ - ν = ±1`
   whenever `w ∉ {1, p⁻²}`.
3. Structural answer to Question (2) for every smooth flat section `f`: (a) Kirillov–Plancherel
   constancy showing `‖W_f‖_K² = (p / (p - 1)) ∫_{ℚ_p} |f(0, 0)(w n(u))|² du` is independent of
   tempered `(μ, ν)` (and strictly positive if `f ≠ 0`), so poles of `‖W_f / W_f(1)‖_K²` arise
   solely from zeros of `W_f(1; μ, ν)` and its conjugate-reflected counterpart
   `W_{f̃}(1; -μ, -ν)`; (b) the local Whittaker–intertwining functional equation
   `W_{M*(s) f}(g) = ((1 - p^(s-1)) / (1 - p⁻¹)) W_f(g)` for all `μ, ν ∈ ℂ` and `g ∈ GL₂(ℚ_p)`,
   forcing `W_f(1; μ, ν) = 0` whenever `M*(s) f = 0` at `s = -1` (in particular for `f = f°`).
-/

namespace OMA.S_mo_256605

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

/-- The group `GL₂(ℚ_p)`. -/
abbrev GL2 (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

/-- Borel measurable space structure on `ℚ_p`. -/
scoped instance padicMeasurableSpace (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] :=
  borel ℚ_[p]

/-- Compatibility of the Borel measurable space on `ℚ_p` with its `p`-adic topology. -/
scoped instance padicBorelSpace (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] :=
  ⟨rfl⟩

/-- The closed unit ball `ℤ_p ⊂ ℚ_p` as a positive compact set normalizing additive Haar measure. -/
def padicUnitBall (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩

/-- Additive Haar measure on `ℚ_p` normalized so that `vol(ℤ_p) = 1`. -/
def padicHaar (p : ℕ) [Fact p.Prime] : Measure ℚ_[p] :=
  Measure.addHaarMeasure (padicUnitBall p)

/-- Helper scaling `x ∈ ℚ_p` into `ℤ_p` by `p ^ (-v_p(x))⁺`. -/
def padicUnitScale (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℤ_[p] :=
  if h : ‖(p : ℚ_[p]) ^ (-x.valuation).toNat * x‖ ≤ 1 then
    ⟨(p : ℚ_[p]) ^ (-x.valuation).toNat * x, h⟩
  else 0

/-- Canonical unramified additive character `x ↦ exp(2πi · {x}_p)` on `ℚ_p`. -/
def stdPsiFun (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℂ :=
  let k := (-x.valuation).toNat
  Complex.exp (2 * Real.pi * Complex.I *
    (((PadicInt.toZModPow k (padicUnitScale p x)).val : ℝ) / (p : ℝ) ^ k))

/-- Predicate that an additive character `ψ : ℚ_p → ℂ` has conductor `ℤ_p` (unramified). -/
def IsUnramifiedAddChar (p : ℕ) [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ) : Prop :=
  (∀ x : ℚ_[p], ‖x‖ ≤ 1 → ψ x = 1) ∧ ∃ x : ℚ_[p], ‖x‖ = (p : ℝ) ∧ ψ x ≠ 1

/-- The Weyl element `w = [[0, -1], [1, 0]]`. -/
def weyl (p : ℕ) [Fact p.Prime] : GL2 p where
  val := !![(0 : ℚ_[p]), -1; 1, 0]
  inv := !![(0 : ℚ_[p]), 1; -1, 0]
  val_inv := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul (0 : ℚ_[p]))
          ((neg_mul_neg (1 : ℚ_[p]) 1).trans (one_mul 1))).trans (zero_add 1))
        ((congrArg₂ (· + ·) (zero_mul (1 : ℚ_[p])) (mul_zero (-1 : ℚ_[p]))).trans (add_zero 0)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (mul_zero (1 : ℚ_[p])) (zero_mul (-1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) (one_mul (1 : ℚ_[p])) (mul_zero (0 : ℚ_[p]))).trans (add_zero 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)
  inv_val := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul (0 : ℚ_[p])) (one_mul (1 : ℚ_[p]))).trans (zero_add 1))
        ((congrArg₂ (· + ·) (zero_mul (-1 : ℚ_[p])) (mul_zero (1 : ℚ_[p]))).trans (add_zero 0)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (mul_zero (-1 : ℚ_[p])) (zero_mul (1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) ((neg_mul_neg (1 : ℚ_[p]) 1).trans (one_mul 1))
          (mul_zero (0 : ℚ_[p]))).trans (add_zero 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)

/-- Upper-triangular unipotent element `n(x)` as a direct `GL2 p` matrix with explicit inverse. -/
def unipMat (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : GL2 p where
  val := !![(1 : ℚ_[p]), x; 0, 1]
  inv := !![(1 : ℚ_[p]), -x; 0, 1]
  val_inv := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (one_mul (1 : ℚ_[p])) (mul_zero x)).trans (add_zero 1))
        ((congrArg₂ (· + ·) (one_mul (-x)) (mul_one x)).trans (neg_add_cancel x)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul (1 : ℚ_[p])) (mul_zero (1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) (zero_mul (-x)) (one_mul (1 : ℚ_[p]))).trans (zero_add 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)
  inv_val := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (one_mul (1 : ℚ_[p])) (mul_zero (-x))).trans (add_zero 1))
        ((congrArg₂ (· + ·) (one_mul x) (mul_one (-x))).trans (add_neg_cancel x)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul (1 : ℚ_[p])) (mul_zero (1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) (zero_mul x) (one_mul (1 : ℚ_[p]))).trans (zero_add 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)

/-- Diagonal torus element `diag(y, 1)` for `y ∈ ℚ_pˣ`. -/
def diagMat (p : ℕ) [Fact p.Prime] (y : ℚ_[p]ˣ) : GL2 p where
  val := !![(y : ℚ_[p]), 0; 0, 1]
  inv := !![((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]), 0; 0, 1]
  val_inv := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) y.mul_inv (mul_zero (0 : ℚ_[p]))).trans (add_zero 1))
        ((congrArg₂ (· + ·) (mul_zero (y : ℚ_[p])) (zero_mul (1 : ℚ_[p]))).trans (add_zero 0)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))
          (mul_zero (1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) (zero_mul (0 : ℚ_[p])) (one_mul (1 : ℚ_[p]))).trans (zero_add 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)
  inv_val := (Matrix.mul_fin_two _ _ _ _ _ _ _ _).trans
    ((congrArg Matrix.of (Matrix.vec2_eq
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) y.inv_mul (mul_zero (0 : ℚ_[p]))).trans (add_zero 1))
        ((congrArg₂ (· + ·) (mul_zero ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))
          (zero_mul (1 : ℚ_[p]))).trans (add_zero 0)))
      (Matrix.vec2_eq
        ((congrArg₂ (· + ·) (zero_mul (y : ℚ_[p])) (mul_zero (1 : ℚ_[p]))).trans (add_zero 0))
        ((congrArg₂ (· + ·) (zero_mul (0 : ℚ_[p])) (one_mul (1 : ℚ_[p]))).trans (zero_add 1)))))
    |>.trans (Matrix.eta_fin_two 1).symm)

/-- Predicate that a matrix `g ∈ GL₂(ℚ_p)` lies in the upper-triangular Borel subgroup `B`. -/
def IsBorel (p : ℕ) [Fact p.Prime] (g : GL2 p) : Prop :=
  g.val 1 0 = 0

/-- The maximal compact subgroup `K = GL₂(ℤ_p)`. -/
def IsInK (p : ℕ) [Fact p.Prime] (g : GL2 p) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖(g.det : ℚ_[p])‖ = 1

/-- The principal congruence subgroup `K(p^m) ⊆ GL₂(ℤ_p)`. -/
def IsInCongSub (p : ℕ) [Fact p.Prime] (m : ℕ) (g : GL2 p) : Prop :=
  IsInK p g ∧ ∀ i j, ‖g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(m : ℤ))

/-- Complex power `|x|_p^s` of the normalized `p`-adic absolute value. -/
noncomputable def cpowNorm (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (s : ℂ) : ℂ :=
  ((‖x‖ : ℝ) : ℂ) ^ s

/-- Membership in the normalized smooth principal series `I(μ, ν)` induced from `|·|^μ ⊗ |·|^ν`. -/
def InPrincipalSeries (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (f : GL2 p → ℂ) : Prop :=
  (∀ b g : GL2 p, IsBorel p b →
    f (b * g) = cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (ν - 1 / 2) * f g) ∧
  ∃ m : ℕ, ∀ g k : GL2 p, IsInCongSub p m k → f (g * k) = f g

/-- A smooth flat section `f(μ, ν) ∈ I(μ, ν)` whose restriction to `K = GL₂(ℤ_p)` is constant in
`(μ, ν)`. -/
def FlatSection (p : ℕ) [Fact p.Prime] (f : ℂ → ℂ → GL2 p → ℂ) : Prop :=
  (∀ μ ν, InPrincipalSeries p μ ν (f μ ν)) ∧
  (∀ μ₁ ν₁ μ₂ ν₂ g, IsInK p g → f μ₁ ν₁ g = f μ₂ ν₂ g)

/-- Right `K`-invariance (sphericity). -/
def IsSpherical (p : ℕ) [Fact p.Prime] (f : GL2 p → ℂ) : Prop :=
  ∀ g k : GL2 p, IsInK p k → f (g * k) = f g

/-- Conjugate-reflected flat section `f̃(μ, ν)(g) = conj(f(conj μ, conj ν)(g · diag(-1, 1)))`. -/
noncomputable def conjReflFlat (p : ℕ) [Fact p.Prime]
    (f : ℂ → ℂ → GL2 p → ℂ) (μ ν : ℂ) (g : GL2 p) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ μ) (starRingEnd ℂ ν) (g * diagMat p (-1)))

/-- Standard intertwining integral `M(s) f (g) = ∫_{ℚ_p} f(w n(x) g) dx` (for `Re(μ - ν) > 0`). -/
noncomputable def stdIntertwine (p : ℕ) [Fact p.Prime] (f : GL2 p → ℂ) (g : GL2 p) : ℂ :=
  ∫ x : ℚ_[p], f (weyl p * unipMat p x * g) ∂(padicHaar p)

/-- Normalized intertwining factor `(1 - p^(-s)) / (1 - p^(-1))`. -/
noncomputable def normFactor (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-1 : ℂ))

/-- Plancherel scalar eigenvalue of `M*(-s) M*(s)`:
`(1 - p⁻¹)⁻² (1 - p^(s - 1)) (1 - p^(-s - 1))`. -/
noncomputable def intertwineProdScalar (p : ℕ) (s : ℂ) : ℂ :=
  ((1 - (p : ℂ) ^ (-1 : ℂ)) ^ 2)⁻¹ * (1 - (p : ℂ) ^ (s - 1)) * (1 - (p : ℂ) ^ (-s - 1))

/-- `F` is the entire analytic continuation of `M*(μ - ν)(f(μ, ν)) ∈ I(ν, μ)` from
`Re(μ - ν) > 0`. -/
def IsNormIntertwineCont (p : ℕ) [Fact p.Prime] (f F : ℂ → ℂ → GL2 p → ℂ) : Prop :=
  (∀ μ ν, InPrincipalSeries p ν μ (F μ ν)) ∧
  (∀ g, Differentiable ℂ (fun z : ℂ × ℂ => F z.1 z.2 g)) ∧
  (∀ μ ν g, 0 < (μ - ν).re → F μ ν g = normFactor p (μ - ν) * stdIntertwine p (f μ ν) g)

/-- Jacquet–Whittaker integral `W_f(g) = ∫_{ℚ_p} f(w n(x) g) ψ(-x) dx`. -/
noncomputable def jacquetWhittaker (p : ℕ) [Fact p.Prime]
    (ψ : AddChar ℚ_[p] ℂ) (f : GL2 p → ℂ) (g : GL2 p) : ℂ :=
  ∫ x : ℚ_[p], f (weyl p * unipMat p x * g) * ψ (-x) ∂(padicHaar p)

/-- `W` is the entire analytic continuation of the Jacquet–Whittaker function of `f(μ, ν)` from
`Re(μ - ν) > 0`. -/
def IsWhittakerCont (p : ℕ) [Fact p.Prime]
    (ψ : AddChar ℚ_[p] ℂ) (f W : ℂ → ℂ → GL2 p → ℂ) : Prop :=
  (∀ g, Differentiable ℂ (fun z : ℂ × ℂ => W z.1 z.2 g)) ∧
  (∀ μ ν g, 0 < (μ - ν).re → W μ ν g = jacquetWhittaker p ψ (f μ ν) g)

/-- Squared Kirillov model `L²`-norm `∫_{ℚ_pˣ} |W(diag(y, 1))|² dˣy` (`volˣ(ℤ_pˣ) = 1`). -/
noncomputable def kirillovNormSq (p : ℕ) [Fact p.Prime] (W : GL2 p → ℂ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) - 1)) *
    ∫ y : ℚ_[p], (if h : y = 0 then (0 : ℝ) else
      (‖y‖ : ℝ)⁻¹ * ‖W (diagMat p (Units.mk0 y h))‖ ^ 2) ∂(padicHaar p)

/-- Unnormalized big-cell `L²`-constant `(p / (p - 1)) ∫_{ℚ_p} |f(0, 0)(w n(u))|² du`. -/
noncomputable def flatNormConst (p : ℕ) [Fact p.Prime] (f : ℂ → ℂ → GL2 p → ℂ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) - 1)) *
    ∫ u : ℚ_[p], ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p)

/-- Normalized spherical flat section `f°(μ, ν) ∈ I(μ, ν)` with `f°|_K = 1`. -/
noncomputable def sphericalFlat (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  let m : ℝ := max ‖g.val 1 0‖ ‖g.val 1 1‖
  cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) * ((m : ℂ) ^ (-(μ - ν) - 1))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∃ ψ : AddChar ℚ_[p] ℂ, (∀ x, ψ x = stdPsiFun p x) ∧ IsUnramifiedAddChar p ψ) ∧
      ∀ (ψ : AddChar ℚ_[p] ℂ), IsUnramifiedAddChar p ψ →
        -- (A) Intertwining & Whittaker continuations, uniqueness, spherical norm & divergence.
        (FlatSection p (sphericalFlat p) ∧
          (∀ μ ν, IsSpherical p (sphericalFlat p μ ν) ∧ sphericalFlat p μ ν 1 = 1) ∧
          (∀ f F₁ F₂, IsNormIntertwineCont p f F₁ → IsNormIntertwineCont p f F₂ → F₁ = F₂) ∧
          (∀ f W₁ W₂, IsWhittakerCont p ψ f W₁ → IsWhittakerCont p ψ f W₂ → W₁ = W₂) ∧
          (∃ F₀, IsNormIntertwineCont p (sphericalFlat p) F₀ ∧
            ∀ μ ν g, F₀ μ ν g =
              ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) *
                sphericalFlat p ν μ g) ∧
          (∃ W₀, IsWhittakerCont p ψ (sphericalFlat p) W₀ ∧
            (∀ μ ν, W₀ μ ν 1 = 1 - (p : ℂ) ^ (-(μ - ν) - 1)) ∧
            (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
              (kirillovNormSq p (fun g => (W₀ μ ν 1)⁻¹ * W₀ μ ν g) : ℂ) =
                (((p : ℂ) + 1) / ((p : ℂ) - 1)) /
                  ((1 - (p : ℂ) ^ (μ - ν - 1)) * (1 - (p : ℂ) ^ (ν - μ - 1)))) ∧
            Tendsto (fun σ : ℝ =>
              kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
              (𝓝[<] (1 / 2 : ℝ)) atTop ∧
            Tendsto (fun σ : ℝ =>
              kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
              (𝓝[>] (-(1 / 2 : ℝ))) atTop)) ∧
        -- (B) Negative answer to Question (1): non-spherical vectors with constant Kirillov norm
        -- (two Iwahori-fixed flat sections, one entire section with Kirillov function 1_{ℤ_pˣ}),
        -- and flat sections with arbitrarily shifted poles.
        ((∃ f₀ f₁ W₀ W₁,
            FlatSection p f₀ ∧ FlatSection p f₁ ∧
            (∀ μ ν, ¬ IsSpherical p (f₀ μ ν) ∧ ¬ IsSpherical p (f₁ μ ν)) ∧
            IsWhittakerCont p ψ f₀ W₀ ∧ IsWhittakerCont p ψ f₁ W₁ ∧
            (∀ μ ν, W₀ μ ν 1 = 1 ∧ W₁ μ ν 1 = -((p : ℂ) ^ (-(μ - ν) - 1))) ∧
            (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
              kirillovNormSq p (fun g => (W₀ μ ν 1)⁻¹ * W₀ μ ν g) = (p : ℝ) / ((p : ℝ) - 1) ∧
              kirillovNormSq p (fun g => (W₁ μ ν 1)⁻¹ * W₁ μ ν g) =
                (p : ℝ) ^ 2 / ((p : ℝ) - 1))) ∧
          (∃ h W_h,
            (∀ μ ν, InPrincipalSeries p μ ν (h μ ν) ∧ ¬ IsSpherical p (h μ ν)) ∧
            (∀ g, Differentiable ℂ (fun z : ℂ × ℂ => h z.1 z.2 g)) ∧
            IsWhittakerCont p ψ h W_h ∧
            (∀ μ ν (y : ℚ_[p]ˣ),
              W_h μ ν (diagMat p y) = if ‖(y : ℚ_[p])‖ = 1 then 1 else 0) ∧
            (∀ μ ν, W_h μ ν 1 = 1 ∧ kirillovNormSq p (W_h μ ν) = 1)) ∧
          (∀ w : ℂ, w ≠ 0 → w ≠ 1 → ∃ f_w W_w,
            FlatSection p f_w ∧ (∀ μ ν, ¬ IsSpherical p (f_w μ ν)) ∧
            IsWhittakerCont p ψ f_w W_w ∧
            0 < flatNormConst p f_w ∧
            (∀ μ ν, W_w μ ν 1 = w - (p : ℂ) ^ (-(μ - ν) - 1)) ∧
            (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 → W_w μ ν 1 ≠ 0 →
              (kirillovNormSq p (fun g => (W_w μ ν 1)⁻¹ * W_w μ ν g) : ℂ) =
                (flatNormConst p f_w : ℂ) /
                  ((w - (p : ℂ) ^ (-(μ - ν) - 1)) *
                    (starRingEnd ℂ w - (p : ℂ) ^ ((μ - ν) - 1)))))) ∧
        -- (C) Exact structural answer to Question (2) for every smooth flat section `f`.
        (∀ f, FlatSection p f →
          ∃ F G W W_refl WF,
            IsNormIntertwineCont p f F ∧
            IsNormIntertwineCont p (fun a b => F b a) G ∧
            IsWhittakerCont p ψ f W ∧
            IsWhittakerCont p ψ (conjReflFlat p f) W_refl ∧
            IsWhittakerCont p ψ (fun a b => F b a) WF ∧
            (∀ μ ν g, G ν μ g = intertwineProdScalar p (μ - ν) * f μ ν g) ∧
            (∀ μ ν, μ - ν = -1 →
              ((∀ g, F μ ν g = 0) ↔ ∃ c : ℂ, ∀ g, f μ ν g = c * sphericalFlat p μ ν g)) ∧
            ((∃ g, f 0 0 g ≠ 0) → 0 < flatNormConst p f) ∧
            (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
              kirillovNormSq p (W μ ν) = flatNormConst p f ∧
              (W μ ν 1 ≠ 0 →
                (kirillovNormSq p (fun g => (W μ ν 1)⁻¹ * W μ ν g) : ℂ) =
                  (flatNormConst p f : ℂ) / (W μ ν 1 * W_refl (-μ) (-ν) 1))) ∧
            (∀ μ ν g, WF ν μ g =
              ((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W μ ν g)) := by
  sorry

end

end OMA.S_mo_256605
