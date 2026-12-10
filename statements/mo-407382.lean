import Mathlib

/-!
# Principal bundles with no trivializable extensions (MO 407382)

Source: https://mathoverflow.net/questions/407382

For a principal `G`-bundle `Q → M` and a group homomorphism `φ : G → H`, the
extended principal `H`-bundle is `Q_H := (Q × H) / G`. The question asks:

1. Is it possible to have a principal bundle such that none of its extensions
   along injective homomorphisms are trivial?
2. For a reductive group `G`, parabolic subgroup `P`, and Levi quotient
   `P → L`, consider the principal `L`-bundle `G_L := (G × L) / P` over `G / P`.
   Does `G_L` have any extensions that are trivial?

The author's edit specifies the holomorphic setting as the primary interest
(alongside the algebraic and continuous/smooth settings), highlighting the
example `G = SL₂(ℂ)`, `P = B` (upper-triangular Borel), `L = ℂˣ`,
`G / P ≅ ℂP¹`.

We formalize this example directly:
* `SL2C` is `SL(2, ℂ)`, `BorelSL2` is its upper-triangular subgroup, and
  `leviHom : BorelSL2 →* ℂˣ` extracts the `(0, 0)` diagonal entry.
* `GLBundle` is the associated principal `ℂˣ`-bundle `(SL2C × ℂˣ) / BorelSL2`
  over `SL2C ⧸ BorelSL2` (the bundle `𝒪(-1) \ 0 → ℂP¹`).
* For any group `H` and homomorphism `φ : ℂˣ →* H`, `ExtBundle φ` is the
  extended principal `H`-bundle `(GLBundle × H) / ℂˣ` over `SL2C ⧸ BorelSL2`.
* Part 1 (holomorphic, hence also algebraic): for every finite-dimensional
  complex Lie group `H` (not restricted to linear or algebraic groups) and every
  injective holomorphic homomorphism `φ : ℂˣ →* H`, `ExtBundle φ` admits no
  holomorphic global section. (Taking `H = ℂˣ, φ = id` also shows `GLBundle`
  itself is holomorphically nontrivial.)
* Part 2 (smooth, hence also continuous): extending `GLBundle` along the
  injective holomorphic inclusion `diagHom : ℂˣ →* SL2C`,
  `λ ↦ diag(λ, λ⁻¹)`, yields a principal `SL2C`-bundle admitting a global
  smooth section.
-/

namespace OMA.S_mo_407382

open scoped Manifold ContDiff Matrix

/-- The complex special linear group `SL(2, ℂ)`. -/
abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The upper-triangular Borel subgroup of `SL(2, ℂ)`. -/
def BorelSL2 : Subgroup SL2C where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb :=
    let ha' : a.1 1 0 = 0 := ha
    let hb' : b.1 1 0 = 0 := hb
    calc (a.1 * b.1) 1 0
        = ∑ k : Fin 2, a.1 1 k * b.1 k 0 := Matrix.mul_apply
      _ = a.1 1 0 * b.1 0 0 + a.1 1 1 * b.1 1 0 := Fin.sum_univ_two _
      _ = 0 * b.1 0 0 + a.1 1 1 * 0 :=
            congrArg₂ (· + ·) (congrArg (· * _) ha') (congrArg _ hb')
      _ = 0 := (congrArg₂ (· + ·) (zero_mul _) (mul_zero _)).trans (zero_add 0)
  inv_mem' {a} ha :=
    let ha' : a.1 1 0 = 0 := ha
    calc (a⁻¹).1 1 0
        = a.1.adjugate 1 0 := congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv a) 1) 0
      _ = -a.1 1 0 := congrFun (congrFun (Matrix.adjugate_fin_two a.1) 1) 0
      _ = 0 := neg_eq_zero.mpr ha'

/-- The Levi quotient homomorphism `BorelSL2 →* ℂˣ`, sending `[[λ, u], [0, λ⁻¹]]` to `λ`. -/
def leviHom : BorelSL2 →* ℂˣ where
  toFun b :=
    let hmul : b.1.1 0 0 * b.1.1 1 1 = 1 :=
      calc b.1.1 0 0 * b.1.1 1 1
          = b.1.1 0 0 * b.1.1 1 1 - b.1.1 0 1 * 0 := (sub_zero _).symm.trans
              (congrArg (b.1.1 0 0 * b.1.1 1 1 - ·) (mul_zero _).symm)
        _ = b.1.1 0 0 * b.1.1 1 1 - b.1.1 0 1 * b.1.1 1 0 :=
              congrArg (fun x => b.1.1 0 0 * b.1.1 1 1 - b.1.1 0 1 * x) b.2.symm
        _ = b.1.1.det := (Matrix.det_fin_two b.1.1).symm
        _ = 1 := b.1.2
    Units.mk (b.1.1 0 0) (b.1.1 1 1) hmul ((mul_comm _ _).trans hmul)
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext (
    calc (a.1.1 * b.1.1) 0 0
        = ∑ k : Fin 2, a.1.1 0 k * b.1.1 k 0 := Matrix.mul_apply
      _ = a.1.1 0 0 * b.1.1 0 0 + a.1.1 0 1 * b.1.1 1 0 := Fin.sum_univ_two _
      _ = a.1.1 0 0 * b.1.1 0 0 + a.1.1 0 1 * 0 :=
            congrArg (fun x => a.1.1 0 0 * b.1.1 0 0 + a.1.1 0 1 * x) b.2
      _ = a.1.1 0 0 * b.1.1 0 0 := (congrArg (_ + ·) (mul_zero _)).trans (add_zero _))

/-- Equivalence relation on `SL2C × ℂˣ` defining `G_L = (SL2C × ℂˣ) / BorelSL2`:
`(g * b, l) ~ (g, leviHom b * l)`. -/
def glSetoid : Setoid (SL2C × ℂˣ) where
  r p q := ∃ b : BorelSL2, q.1 = p.1 * b.1 ∧ p.2 = leviHom b * q.2
  iseqv :=
    ⟨fun p => ⟨1, (mul_one p.1).symm, ((map_one leviHom).symm ▸ (one_mul p.2).symm)⟩,
     fun {p q} ⟨b, h1, h2⟩ => ⟨b⁻¹,
       ((congrArg (· * (b.1)⁻¹) h1).trans (mul_inv_cancel_right p.1 b.1)).symm,
       ((congrArg (leviHom b⁻¹ * ·) h2).trans
         ((mul_assoc _ _ _).symm.trans
           ((congrArg (· * _) ((map_mul leviHom b⁻¹ b).symm.trans
             ((congrArg leviHom (inv_mul_cancel b)).trans (map_one leviHom)))).trans
             (one_mul _)))).symm⟩,
     fun {p q r} ⟨b₁, h11, h12⟩ ⟨b₂, h21, h22⟩ => ⟨b₁ * b₂,
       h21.trans ((congrArg (· * b₂.1) h11).trans (mul_assoc _ _ _)),
       h12.trans ((congrArg (leviHom b₁ * ·) h22).trans
         ((mul_assoc _ _ _).symm.trans
           (congrArg (· * _) (map_mul leviHom b₁ b₂).symm)))⟩⟩

/-- The associated principal `ℂˣ`-bundle `G_L = (SL2C × ℂˣ) / BorelSL2`. -/
def GLBundle : Type := Quotient glSetoid

/-- The bundle projection `G_L → SL2C ⧸ BorelSL2`. -/
def glProj : GLBundle → SL2C ⧸ BorelSL2 :=
  Quotient.lift (fun p => QuotientGroup.mk (s := BorelSL2) p.1) fun p _ ⟨b, h1, _⟩ =>
    QuotientGroup.eq.mpr
      ((congrArg (p.1⁻¹ * ·) h1).trans (inv_mul_cancel_left p.1 b.1) ▸ b.2)

/-- The right `ℂˣ`-action on `G_L`. -/
def glRightAct (q : GLBundle) (u : ℂˣ) : GLBundle :=
  Quotient.liftOn q (fun p => Quotient.mk glSetoid (p.1, p.2 * u)) fun _ _ ⟨b, h1, h2⟩ =>
    Quotient.sound ⟨b, h1, (congrArg (· * u) h2).trans (mul_assoc _ _ _)⟩

/-- Equivalence relation on `GLBundle × H` defining `(G_L × H) / ℂˣ`:
`(q · u, h) ~ (q, φ u * h)`. -/
def extSetoid {H : Type} [Group H] (φ : ℂˣ →* H) : Setoid (GLBundle × H) where
  r p q := ∃ u : ℂˣ, q.1 = glRightAct p.1 u ∧ p.2 = φ u * q.2
  iseqv :=
    ⟨fun p => ⟨1,
       Quotient.inductionOn (motive := fun x => x = glRightAct x 1) p.1 fun a =>
         congrArg (Quotient.mk glSetoid)
           (@Prod.ext SL2C ℂˣ (a.1, a.2) (a.1, a.2 * 1) rfl (mul_one a.2).symm),
       ((map_one φ).symm ▸ (one_mul p.2).symm)⟩,
     fun {p q} ⟨u, h1, h2⟩ => ⟨u⁻¹,
       ((congrArg (fun x => glRightAct x u⁻¹) h1).trans
         (Quotient.inductionOn (motive := fun x => glRightAct (glRightAct x u) u⁻¹ = x) p.1
           fun a => congrArg (Quotient.mk glSetoid)
             (@Prod.ext SL2C ℂˣ (a.1, a.2 * u * u⁻¹) (a.1, a.2) rfl
               ((mul_assoc a.2 u u⁻¹).trans
                 ((congrArg (a.2 * ·) (mul_inv_cancel u)).trans (mul_one a.2)))))).symm,
       ((congrArg (φ u⁻¹ * ·) h2).trans
         ((mul_assoc _ _ _).symm.trans
           ((congrArg (· * _) ((map_mul φ u⁻¹ u).symm.trans
             ((congrArg φ (inv_mul_cancel u)).trans (map_one φ)))).trans
             (one_mul _)))).symm⟩,
     fun {p q r} ⟨u₁, h11, h12⟩ ⟨u₂, h21, h22⟩ => ⟨u₁ * u₂,
       h21.trans ((congrArg (fun x => glRightAct x u₂) h11).trans
         (Quotient.inductionOn
           (motive := fun x => glRightAct (glRightAct x u₁) u₂ = glRightAct x (u₁ * u₂)) p.1
           fun a => congrArg (Quotient.mk glSetoid)
             (@Prod.ext SL2C ℂˣ (a.1, a.2 * u₁ * u₂) (a.1, a.2 * (u₁ * u₂)) rfl
               (mul_assoc a.2 u₁ u₂)))),
       h12.trans ((congrArg (φ u₁ * ·) h22).trans
         ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (map_mul φ u₁ u₂).symm)))⟩⟩

/-- The extended principal `H`-bundle `(G_L × H) / ℂˣ`. -/
def ExtBundle {H : Type} [Group H] (φ : ℂˣ →* H) : Type := Quotient (extSetoid φ)

/-- The projection `(G_L × H) / ℂˣ → SL2C ⧸ BorelSL2`. -/
def extProj {H : Type} [Group H] (φ : ℂˣ →* H) : ExtBundle φ → SL2C ⧸ BorelSL2 :=
  Quotient.lift (s := extSetoid φ) (fun p => glProj p.1) fun p q ⟨u, h1, _⟩ =>
    let hgl : glProj p.1 = glProj (glRightAct p.1 u) :=
      Quotient.inductionOn (motive := fun x => glProj x = glProj (glRightAct x u)) p.1 fun _ => rfl
    hgl.trans (congrArg glProj h1).symm

/-- Standard affine chart representative `[[1, 0], [w, 1]] ∈ SL2C` for `[1 : w] ∈ ℂP¹`. -/
def mat0 (w : ℂ) : SL2C :=
  ⟨Matrix.of ![![1, 0], ![w, 1]],
    (Matrix.det_fin_two _).trans
      ((congrArg₂ (· - ·) (mul_one 1) (zero_mul w)).trans (sub_zero 1))⟩

/-- Standard affine chart representative `[[z, -1], [1, 0]] ∈ SL2C` for `[z : 1] ∈ ℂP¹`. -/
def mat1 (z : ℂ) : SL2C :=
  ⟨Matrix.of ![![z, -1], ![1, 0]],
    (Matrix.det_fin_two _).trans
      ((congrArg₂ (· - ·) (mul_zero z) (neg_one_mul 1)).trans
        ((zero_sub (-1)).trans (neg_neg 1)))⟩

/-- Standard affine chart map `ℂ → SL2C ⧸ BorelSL2` covering `z₀ ≠ 0`. -/
def chart0 (w : ℂ) : SL2C ⧸ BorelSL2 := QuotientGroup.mk (s := BorelSL2) (mat0 w)

/-- Standard affine chart map `ℂ → SL2C ⧸ BorelSL2` covering `z₁ ≠ 0`. -/
def chart1 (z : ℂ) : SL2C ⧸ BorelSL2 := QuotientGroup.mk (s := BorelSL2) (mat1 z)

/-- The local trivialization section of `G_L` over `chart0`. -/
def glLift0 (w : ℂ) : GLBundle := Quotient.mk glSetoid (mat0 w, 1)

/-- The local trivialization section of `G_L` over `chart1`. -/
def glLift1 (z : ℂ) : GLBundle := Quotient.mk glSetoid (mat1 z, 1)

/-- A global section of `ExtBundle φ` whose chart representations satisfy regularity `P`. -/
def HasRegularSection {H : Type} [Group H] (φ : ℂˣ →* H) (P : (ℂ → H) → Prop) : Prop :=
  ∃ (s : SL2C ⧸ BorelSL2 → ExtBundle φ) (h₀ h₁ : ℂ → H),
    (∀ x, extProj φ (s x) = x) ∧
    P h₀ ∧ P h₁ ∧
    (∀ w : ℂ, s (chart0 w) = Quotient.mk (extSetoid φ) (glLift0 w, h₀ w)) ∧
    (∀ z : ℂ, s (chart1 z) = Quotient.mk (extSetoid φ) (glLift1 z, h₁ z))

/-- A homomorphism `φ : ℂˣ →* H` into a complex Lie group is holomorphic. -/
def IsHolomorphicHom {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [ChartedSpace E H] [Group H] (φ : ℂˣ →* H) : Prop :=
  ∃ ψ : ℂ → H, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ ψ {z : ℂ | z ≠ 0} ∧
    ∀ u : ℂˣ, ψ (u : ℂ) = φ u

/-- The diagonal inclusion `ℂˣ →* SL2C`, `λ ↦ diag(λ, λ⁻¹)`. -/
def diagHom : ℂˣ →* SL2C where
  toFun u :=
    ⟨Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)],
      Matrix.det_diagonal.trans ((Fin.prod_univ_two _).trans u.mul_inv)⟩
  map_one' := Subtype.ext (Matrix.ext fun i j =>
    Fin.cases (Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) j)
      (fun i => Fin.cases (Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) j)
        (fun k => k.elim0) i) i)
  map_mul' u v := Subtype.ext (
    let du : Fin 2 → ℂ := ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)]
    let dv : Fin 2 → ℂ := ![(v : ℂ), ((v⁻¹ : ℂˣ) : ℂ)]
    let duv : Fin 2 → ℂ := ![((u * v : ℂˣ) : ℂ), (((u * v)⁻¹ : ℂˣ) : ℂ)]
    let hvec : (fun i => du i * dv i) = duv := funext fun i =>
      Fin.cases rfl (fun j => Fin.cases
        (calc ((u⁻¹ : ℂˣ) : ℂ) * ((v⁻¹ : ℂˣ) : ℂ)
            = ((v⁻¹ : ℂˣ) : ℂ) * ((u⁻¹ : ℂˣ) : ℂ) := mul_comm _ _
          _ = ((v⁻¹ * u⁻¹ : ℂˣ) : ℂ) := (Units.val_mul v⁻¹ u⁻¹).symm
          _ = (((u * v)⁻¹ : ℂˣ) : ℂ) := congrArg Units.val (mul_inv_rev u v).symm)
        (fun k => k.elim0) j) i
    ((Matrix.diagonal_mul_diagonal du dv).trans (congrArg Matrix.diagonal hvec)).symm)

/-- Smoothness of a map `ℂ → SL2C` (all four matrix entries are `C^∞` over `ℝ`). -/
def IsSmoothSL2Map (h : ℂ → SL2C) : Prop :=
  ∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (h z).1 i j)

/-- Main theorem resolving MO 407382:
1. (Holomorphic, hence algebraic) For every finite-dimensional complex Lie group `H` and every
   injective holomorphic homomorphism `φ : ℂˣ →* H`, the extended principal `H`-bundle
   `ExtBundle φ = (G_L × H) / ℂˣ` over `SL₂(ℂ) / B ≅ ℂP¹` admits no holomorphic global section.
2. (Smooth, hence continuous) Extending `G_L` along the injective holomorphic inclusion
   `diagHom : ℂˣ →* SL₂(ℂ)` yields a principal `SL₂(ℂ)`-bundle admitting a global smooth
   section. -/
theorem main :
    (∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [TopologicalSpace H] [ChartedSpace E H] [Group H] [LieGroup 𝓘(ℂ, E) ∞ H]
      (φ : ℂˣ →* H), Function.Injective φ → IsHolomorphicHom (E := E) φ →
      ¬ HasRegularSection φ (fun h => ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ h)) ∧
    Function.Injective diagHom ∧
    HasRegularSection diagHom IsSmoothSL2Map := by
  sorry

end OMA.S_mo_407382
