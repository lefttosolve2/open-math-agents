import Mathlib

/-!
# Ext^1_A(D(A), A) for hereditary algebras

Source: https://mathoverflow.net/questions/265604

Let `A` be a finite-dimensional non-semisimple hereditary algebra over a field `K`, let
`D(A) = Hom_K(A, K)` be its `K`-dual bimodule, and let `M = Ext^1_A(D(A), A)` viewed as a
right module over the enveloping algebra `A^e = Aᵐᵒᵖ ⊗_K A` (equivalently, an `A`-bimodule).

Formalizes both questions of MathOverflow 265604:
1. Decomposition of `M` into indecomposable right `A^e`-modules: decomposing `A ≃ₐ[K] ∏ i, B i`
   into connected finite-dimensional `K`-algebra blocks `B i` with central idempotents
   `e i = iso.symm (Pi.single i 1)`, the summand `e i • M` vanishes for every semisimple block
   `B i`, is a nonzero indecomposable right `A^e`-module for every non-semisimple block `B i`,
   and `M` is the internal direct sum of the summands `e i • M` over the non-semisimple blocks.
2. Endomorphism ring `End_{A^e}(M)`: the canonical `K`-algebra map `Z(A) → End_{A^e}(M)` is
   surjective with kernel `{z ∈ Z(A) | ∀ i non-semisimple, iso z i = 0}`, and `End_{A^e}(M)` is
   `K`-algebra isomorphic to the product `∏_{i non-semisimple} Z(B i)` of the centers of the
   non-semisimple blocks (in particular, when `A` is connected, `M` is indecomposable and
   `Z(A) ≃ₐ[K] End_{A^e}(M)` is a field).
-/

open scoped TensorProduct

namespace OMA.S_mo_265604

/-- A ring is (left) hereditary if every left ideal is a projective left module. -/
def IsLeftHereditary (A : Type*) [Ring A] : Prop :=
  ∀ I : Ideal A, Module.Projective A I

/-- A ring is connected if it is nontrivial and has only `0` and `1` as central idempotents. -/
def IsConnectedRing (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ e : R, (∀ x : R, e * x = x * e) → e * e = e → e = 0 ∨ e = 1

/-- A module is indecomposable if it is nontrivial and has no nontrivial direct-sum splitting. -/
def IsIndecomposable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ U V : Submodule R M, U ⊓ V = ⊥ → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥

/-- The enveloping algebra `A^e = Aᵐᵒᵖ ⊗_K A`. -/
abbrev EnvelopingAlgebra (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  Aᵐᵒᵖ ⊗[K] A

/-- Left `A`-action on `D(A) = A →ₗ[K] K`: `(a • φ)(x) = φ(x * a)`. -/
def dualLAct (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    A →ₗ[K] (A →ₗ[K] K) →ₗ[K] (A →ₗ[K] K) :=
  (LinearMap.llcomp K A A K).flip.comp (LinearMap.mul K A).flip

/-- Right `A`-action on `D(A) = A →ₗ[K] K`: `(φ • b)(x) = φ(b * x)`. -/
def dualRAct (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    A →ₗ[K] (A →ₗ[K] K) →ₗ[K] (A →ₗ[K] K) :=
  (LinearMap.llcomp K A A K).flip.comp (LinearMap.mul K A)

/-- Degree-0 bar cochains `Hom_K(D(A), A) ≃ Hom_A(A ⊗_K D(A), A)`. -/
abbrev BarC0 (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  (A →ₗ[K] K) →ₗ[K] A

/-- Degree-1 bar cochains `Hom_K(A ⊗_K D(A), A) ≃ Hom_A(A ⊗_K A ⊗_K D(A), A)`. -/
abbrev BarC1 (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  (A ⊗[K] (A →ₗ[K] K)) →ₗ[K] A

/-- Degree-2 bar cochains `Hom_K((A ⊗_K A) ⊗_K D(A), A)`. -/
abbrev BarC2 (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  ((A ⊗[K] A) ⊗[K] (A →ₗ[K] K)) →ₗ[K] A

/-- Bar coboundary `d0 : C^0 → C^1`, `(d0 f)(b ⊗ φ) = b * f(φ) - f(b • φ)`. -/
def barD0 (K A : Type*) [Field K] [Ring A] [Algebra K A] : BarC0 K A →ₗ[K] BarC1 K A :=
  { toFun := fun f =>
      TensorProduct.lift
        ((LinearMap.llcomp K (A →ₗ[K] K) A A).flip f |>.comp (LinearMap.mul K A)) -
      f.comp (TensorProduct.lift (dualLAct K A))
    map_add' := fun f₁ f₂ => TensorProduct.ext' fun b φ =>
      (congrArg (· - (f₁ (dualLAct K A b φ) + f₂ (dualLAct K A b φ)))
        (mul_add b (f₁ φ) (f₂ φ))).trans
        (sub_add_sub_comm (b * f₁ φ) (f₁ (dualLAct K A b φ))
          (b * f₂ φ) (f₂ (dualLAct K A b φ))).symm
    map_smul' := fun r f => TensorProduct.ext' fun b φ =>
      (congrArg (· - r • f (dualLAct K A b φ)) (mul_smul_comm r b (f φ))).trans
        (smul_sub r (b * f φ) (f (dualLAct K A b φ))).symm }

/-- Bar coboundary `d1 : C^1 → C^2`,
`(d1 g)((a ⊗ b) ⊗ φ) = a * g(b ⊗ φ) - g((a * b) ⊗ φ) + g(a ⊗ (b • φ))`. -/
def barD1 (K A : Type*) [Field K] [Ring A] [Algebra K A] : BarC1 K A →ₗ[K] BarC2 K A :=
  { toFun := fun g =>
      let m1 : (A ⊗[K] (A ⊗[K] (A →ₗ[K] K))) →ₗ[K] A :=
        TensorProduct.lift
          ((LinearMap.llcomp K (A ⊗[K] (A →ₗ[K] K)) A A).flip g |>.comp (LinearMap.mul K A))
      let t1 : BarC2 K A := m1.comp (TensorProduct.assoc K A A (A →ₗ[K] K)).toLinearMap
      let t2 : BarC2 K A :=
        g.comp (TensorProduct.map (TensorProduct.lift (LinearMap.mul K A)) LinearMap.id)
      let t3 : BarC2 K A :=
        (g.comp (TensorProduct.map LinearMap.id (TensorProduct.lift (dualLAct K A)))).comp
          (TensorProduct.assoc K A A (A →ₗ[K] K)).toLinearMap
      t1 - t2 + t3
    map_add' := fun g₁ g₂ => TensorProduct.ext_threefold fun a b φ =>
      (congrArg (fun x =>
          x - (g₁ ((a * b) ⊗ₜ φ) + g₂ ((a * b) ⊗ₜ φ)) +
            (g₁ (a ⊗ₜ dualLAct K A b φ) + g₂ (a ⊗ₜ dualLAct K A b φ)))
          (mul_add a (g₁ (b ⊗ₜ φ)) (g₂ (b ⊗ₜ φ)))).trans
        ((congrArg (fun x =>
            x + (g₁ (a ⊗ₜ dualLAct K A b φ) + g₂ (a ⊗ₜ dualLAct K A b φ)))
            (sub_add_sub_comm (a * g₁ (b ⊗ₜ φ)) (g₁ ((a * b) ⊗ₜ φ))
              (a * g₂ (b ⊗ₜ φ)) (g₂ ((a * b) ⊗ₜ φ))).symm).trans
          (add_add_add_comm _ _ _ _))
    map_smul' := fun r g => TensorProduct.ext_threefold fun a b φ =>
      (congrArg (fun x =>
          x - r • g ((a * b) ⊗ₜ φ) + r • g (a ⊗ₜ dualLAct K A b φ))
          (mul_smul_comm r a (g (b ⊗ₜ φ)))).trans
        ((congrArg (fun x => x + r • g (a ⊗ₜ dualLAct K A b φ))
            (smul_sub r (a * g (b ⊗ₜ φ)) (g ((a * b) ⊗ₜ φ))).symm).trans
          (smul_add r (a * g (b ⊗ₜ φ) - g ((a * b) ⊗ₜ φ))
            (g (a ⊗ₜ dualLAct K A b φ))).symm) }

/-- Quotient of degree-1 bar cochains by coboundaries `C^1 / im(d0)`. -/
abbrev BarC1ModB1 (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  BarC1 K A ⧸ LinearMap.range (barD0 K A)

/-- `Ext^1_A(D(A), A) = ker(d1) / im(d0)` realized as the submodule `im(ker(d1) → C^1 / im(d0))`. -/
abbrev Ext1DA (K A : Type*) [Field K] [Ring A] [Algebra K A] : Type _ :=
  Submodule.map (LinearMap.range (barD0 K A)).mkQ (LinearMap.ker (barD1 K A))

/-- Left `A`-action on degree-1 bar cochains: `(a • g)(b ⊗ φ) = g(b ⊗ (φ • a))`. -/
def c1LAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (a : A) :
    BarC1 K A →ₗ[K] BarC1 K A :=
  (LinearMap.llcomp K (A ⊗[K] (A →ₗ[K] K)) (A ⊗[K] (A →ₗ[K] K)) A).flip
    (TensorProduct.map LinearMap.id (dualRAct K A a))

/-- Right `A`-action on degree-1 bar cochains: `(g • c)(b ⊗ φ) = g(b ⊗ φ) * c`. -/
def c1RAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (c : A) :
    BarC1 K A →ₗ[K] BarC1 K A :=
  LinearMap.llcomp K (A ⊗[K] (A →ₗ[K] K)) A A (LinearMap.mulRight K c)

/-- Left `A`-action on `C^1 / im(d0)`. -/
def c1ModB1LAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (a : A) :
    Module.End K (BarC1ModB1 K A) :=
  Submodule.mapQ (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1LAct a)
    (fun _ hmem =>
      let ⟨f, hf⟩ := hmem
      ⟨f.comp (dualRAct K A a),
       TensorProduct.ext' fun b φ =>
         (congrArg (fun (ψ : A →ₗ[K] K) => b * f (dualRAct K A a φ) - f ψ)
           (LinearMap.ext fun z => congrArg φ (mul_assoc a z b) :
             dualRAct K A a (dualLAct K A b φ) = dualLAct K A b (dualRAct K A a φ))).trans
           (congrArg (fun h => h (b ⊗ₜ dualRAct K A a φ)) hf)⟩)

/-- Right `A`-action on `C^1 / im(d0)`. -/
def c1ModB1RAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (c : A) :
    Module.End K (BarC1ModB1 K A) :=
  Submodule.mapQ (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1RAct c)
    (fun _ hmem =>
      let ⟨f, hf⟩ := hmem
      ⟨(LinearMap.mulRight K c).comp f,
       TensorProduct.ext' fun b φ =>
         (congrArg (fun z => z - f (dualLAct K A b φ) * c) (mul_assoc b (f φ) c).symm).trans
           ((sub_mul (b * f φ) (f (dualLAct K A b φ)) c).symm.trans
             (congrArg (fun h => h (b ⊗ₜ φ) * c) hf))⟩)

/-- Left `A`-action on `Ext1DA K A` induced by the right `A`-action on `D(A)`. -/
def ext1LAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (a : A) :
    Module.End K (Ext1DA K A) :=
  (c1ModB1LAct a).restrict fun _ hm =>
    let ⟨g, hg, hmk⟩ := hm
    ⟨c1LAct a g,
     LinearMap.mem_ker.mpr (TensorProduct.ext_threefold fun x y φ =>
       (congrArg (fun (ψ : A →ₗ[K] K) =>
           x * g (y ⊗ₜ dualRAct K A a φ) - g ((x * y) ⊗ₜ dualRAct K A a φ) + g (x ⊗ₜ ψ))
         (LinearMap.ext fun z => congrArg φ (mul_assoc a z y) :
           dualRAct K A a (dualLAct K A y φ) = dualLAct K A y (dualRAct K A a φ))).trans
         (congrArg (fun h => h ((x ⊗ₜ y) ⊗ₜ dualRAct K A a φ)) (LinearMap.mem_ker.mp hg))),
     hmk ▸ (Submodule.mapQ_apply (LinearMap.range (barD0 K A))
       (LinearMap.range (barD0 K A)) (c1LAct a) g).symm⟩

/-- Right `A`-action on `Ext1DA K A` induced by right multiplication on `A`. -/
def ext1RAct {K A : Type*} [Field K] [Ring A] [Algebra K A] (c : A) :
    Module.End K (Ext1DA K A) :=
  (c1ModB1RAct c).restrict fun _ hm =>
    let ⟨g, hg, hmk⟩ := hm
    ⟨c1RAct c g,
     LinearMap.mem_ker.mpr (TensorProduct.ext_threefold fun x y φ =>
       (congrArg (fun z => z - g ((x * y) ⊗ₜ φ) * c + g (x ⊗ₜ dualLAct K A y φ) * c)
           (mul_assoc x (g (y ⊗ₜ φ)) c).symm).trans
         ((congrArg (fun z => z + g (x ⊗ₜ dualLAct K A y φ) * c)
             (sub_mul (x * g (y ⊗ₜ φ)) (g ((x * y) ⊗ₜ φ)) c).symm).trans
           ((add_mul (x * g (y ⊗ₜ φ) - g ((x * y) ⊗ₜ φ))
               (g (x ⊗ₜ dualLAct K A y φ)) c).symm.trans
             ((congrArg (fun z => z * c)
                 (congrArg (fun h => h ((x ⊗ₜ y) ⊗ₜ φ)) (LinearMap.mem_ker.mp hg))).trans
               (zero_mul c))))),
     hmk ▸ (Submodule.mapQ_apply (LinearMap.range (barD0 K A))
       (LinearMap.range (barD0 K A)) (c1RAct c) g).symm⟩

/-- Algebra map `A^e → (End_K(Ext1DA K A))ᵐᵒᵖ` giving the right `A^e`-module structure on `M`. -/
def ext1EnvAlgHom (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    EnvelopingAlgebra K A →ₐ[K] (Module.End K (Ext1DA K A))ᵐᵒᵖ :=
  let c1ModB1LAct_mkQ (a : A) (g : BarC1 K A) :
      c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ g) =
        (LinearMap.range (barD0 K A)).mkQ (c1LAct a g) :=
    Submodule.mapQ_apply (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1LAct a) g
  let c1ModB1RAct_mkQ (c : A) (g : BarC1 K A) :
      c1ModB1RAct c ((LinearMap.range (barD0 K A)).mkQ g) =
        (LinearMap.range (barD0 K A)).mkQ (c1RAct c g) :=
    Submodule.mapQ_apply (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1RAct c) g
  Algebra.TensorProduct.lift
    { toFun := fun x => MulOpposite.op (ext1LAct x.unop)
      map_one' := congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ ((c1ModB1LAct_mkQ (1 : A) g).trans
          (congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            congrArg (fun (ψ : A →ₗ[K] K) => g (b ⊗ₜ ψ))
              (LinearMap.ext fun z => congrArg φ (one_mul z) :
                dualRAct K A 1 φ = φ))) :
          c1ModB1LAct (1 : A) ((LinearMap.range (barD0 K A)).mkQ g) =
            (LinearMap.range (barD0 K A)).mkQ g)))
      map_mul' := fun x y => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1LAct_mkQ (y.unop * x.unop) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ
            (TensorProduct.ext' (fun b φ =>
              congrArg (fun (ψ : A →ₗ[K] K) => g (b ⊗ₜ ψ))
                (LinearMap.ext fun z => congrArg φ (mul_assoc y.unop x.unop z) :
                  dualRAct K A (y.unop * x.unop) φ =
                    dualRAct K A x.unop (dualRAct K A y.unop φ))) :
              c1LAct (y.unop * x.unop) g = c1LAct y.unop (c1LAct x.unop g))).trans
            ((c1ModB1LAct_mkQ y.unop (c1LAct x.unop g)).symm.trans
              (congrArg (c1ModB1LAct y.unop) (c1ModB1LAct_mkQ x.unop g).symm)))) :
          c1ModB1LAct (y.unop * x.unop) ((LinearMap.range (barD0 K A)).mkQ g) =
            c1ModB1LAct y.unop (c1ModB1LAct x.unop ((LinearMap.range (barD0 K A)).mkQ g)))))
      map_zero' := congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1LAct_mkQ (0 : A) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            (congrArg (fun (ψ : A →ₗ[K] K) => g (b ⊗ₜ ψ))
              (LinearMap.ext fun z => (congrArg φ (zero_mul z)).trans φ.map_zero :
                dualRAct K A 0 φ = 0)).trans
              ((congrArg g (TensorProduct.tmul_zero (A →ₗ[K] K) b)).trans g.map_zero))).trans
            (LinearMap.range (barD0 K A)).mkQ.map_zero)) :
          c1ModB1LAct (0 : A) ((LinearMap.range (barD0 K A)).mkQ g) = 0)))
      map_add' := fun x y => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1LAct_mkQ (x.unop + y.unop) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            (congrArg (fun (ψ : A →ₗ[K] K) => g (b ⊗ₜ ψ))
              (LinearMap.ext fun z => (congrArg φ (add_mul x.unop y.unop z)).trans
                (φ.map_add _ _) :
                dualRAct K A (x.unop + y.unop) φ =
                  dualRAct K A x.unop φ + dualRAct K A y.unop φ)).trans
              ((congrArg g (TensorProduct.tmul_add b _ _)).trans (g.map_add _ _)))).trans
            (((LinearMap.range (barD0 K A)).mkQ.map_add _ _).trans
              (congrArg₂ (· + ·) (c1ModB1LAct_mkQ x.unop g).symm
                (c1ModB1LAct_mkQ y.unop g).symm)))) :
          c1ModB1LAct (x.unop + y.unop) ((LinearMap.range (barD0 K A)).mkQ g) =
            c1ModB1LAct x.unop ((LinearMap.range (barD0 K A)).mkQ g) +
              c1ModB1LAct y.unop ((LinearMap.range (barD0 K A)).mkQ g))))
      commutes' := fun r => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1LAct_mkQ (algebraMap K A r) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            (congrArg (fun (ψ : A →ₗ[K] K) => g (b ⊗ₜ ψ))
              (LinearMap.ext fun z => (congrArg φ (Algebra.smul_def r z).symm).trans
                (φ.map_smul r z) :
                dualRAct K A (algebraMap K A r) φ = r • φ)).trans
              ((congrArg g (TensorProduct.tmul_smul r b φ)).trans (g.map_smul r (b ⊗ₜ φ))))).trans
            ((LinearMap.range (barD0 K A)).mkQ.map_smul r g))) :
          c1ModB1LAct (algebraMap K A r) ((LinearMap.range (barD0 K A)).mkQ g) =
            r • (LinearMap.range (barD0 K A)).mkQ g))) }
    { toFun := fun c => MulOpposite.op (ext1RAct c)
      map_one' := congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1RAct_mkQ (1 : A) g).trans
          (congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            mul_one (g (b ⊗ₜ φ))))) :
          c1ModB1RAct (1 : A) ((LinearMap.range (barD0 K A)).mkQ g) =
            (LinearMap.range (barD0 K A)).mkQ g)))
      map_mul' := fun c₁ c₂ => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1RAct_mkQ (c₁ * c₂) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            (mul_assoc (g (b ⊗ₜ φ)) c₁ c₂).symm)).trans
            ((c1ModB1RAct_mkQ c₂ (c1RAct c₁ g)).symm.trans
              (congrArg (c1ModB1RAct c₂) (c1ModB1RAct_mkQ c₁ g).symm)))) :
          c1ModB1RAct (c₁ * c₂) ((LinearMap.range (barD0 K A)).mkQ g) =
            c1ModB1RAct c₂ (c1ModB1RAct c₁ ((LinearMap.range (barD0 K A)).mkQ g)))))
      map_zero' := congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1RAct_mkQ (0 : A) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            mul_zero (g (b ⊗ₜ φ)))).trans (LinearMap.range (barD0 K A)).mkQ.map_zero)) :
          c1ModB1RAct (0 : A) ((LinearMap.range (barD0 K A)).mkQ g) = 0)))
      map_add' := fun c₁ c₂ => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1RAct_mkQ (c₁ + c₂) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            mul_add (g (b ⊗ₜ φ)) c₁ c₂)).trans
            (((LinearMap.range (barD0 K A)).mkQ.map_add _ _).trans
              (congrArg₂ (· + ·) (c1ModB1RAct_mkQ c₁ g).symm
                (c1ModB1RAct_mkQ c₂ g).symm)))) :
          c1ModB1RAct (c₁ + c₂) ((LinearMap.range (barD0 K A)).mkQ g) =
            c1ModB1RAct c₁ ((LinearMap.range (barD0 K A)).mkQ g) +
              c1ModB1RAct c₂ ((LinearMap.range (barD0 K A)).mkQ g))))
      commutes' := fun r => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
        let ⟨g, _, hmk⟩ := hm
        Subtype.ext (hmk ▸ (((c1ModB1RAct_mkQ (algebraMap K A r) g).trans
          ((congrArg (LinearMap.range (barD0 K A)).mkQ (TensorProduct.ext' fun b φ =>
            ((Algebra.commutes r (g (b ⊗ₜ φ))).symm.trans
              (Algebra.smul_def r (g (b ⊗ₜ φ))).symm))).trans
            ((LinearMap.range (barD0 K A)).mkQ.map_smul r g))) :
          c1ModB1RAct (algebraMap K A r) ((LinearMap.range (barD0 K A)).mkQ g) =
            r • (LinearMap.range (barD0 K A)).mkQ g))) }
    (fun x y => congrArg MulOpposite.op (LinearMap.ext fun ⟨m, hm⟩ =>
      let ⟨g, _, hmk⟩ := hm
      Subtype.ext (hmk ▸
        (((congrArg (c1ModB1RAct y) (c1ModB1LAct_mkQ x.unop g)).trans
          ((c1ModB1RAct_mkQ y (c1LAct x.unop g)).trans
            ((c1ModB1LAct_mkQ x.unop (c1RAct y g)).symm.trans
              (congrArg (c1ModB1LAct x.unop) (c1ModB1RAct_mkQ y g).symm)))) :
          c1ModB1RAct y (c1ModB1LAct x.unop ((LinearMap.range (barD0 K A)).mkQ g)) =
            c1ModB1LAct x.unop (c1ModB1RAct y ((LinearMap.range (barD0 K A)).mkQ g))))))

/-- Ring hom `(A^e)ᵐᵒᵖ →+* End_K(Ext1DA K A)` for the right `A^e`-module structure. -/
def ext1EnvOpRingHom (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    (EnvelopingAlgebra K A)ᵐᵒᵖ →+* Module.End K (Ext1DA K A) :=
  { toFun := fun t => (ext1EnvAlgHom K A t.unop).unop
    map_one' := congrArg MulOpposite.unop (ext1EnvAlgHom K A).map_one
    map_mul' := fun t₁ t₂ => congrArg MulOpposite.unop ((ext1EnvAlgHom K A).map_mul t₂.unop t₁.unop)
    map_zero' := congrArg MulOpposite.unop (ext1EnvAlgHom K A).map_zero
    map_add' := fun t₁ t₂ =>
      congrArg MulOpposite.unop ((ext1EnvAlgHom K A).map_add t₁.unop t₂.unop) }

/-- Right `A^e`-module structure on `Ext1DA K A` (modeled as a left `(A^e)ᵐᵒᵖ`-module). -/
instance instModuleEnvOpExt1DA (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Module (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) :=
  Module.compHom (Ext1DA K A) (ext1EnvOpRingHom K A)

/-- Compatibility of the `(A^e)ᵐᵒᵖ`-action and `K`-action on `Ext1DA K A`. -/
instance instSMulCommEnvOpKExt1DA (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    SMulCommClass (EnvelopingAlgebra K A)ᵐᵒᵖ K (Ext1DA K A) :=
  ⟨fun t r m => (ext1EnvOpRingHom K A t).map_smul r m⟩

/-- Scalar tower `K → (A^e)ᵐᵒᵖ → Ext1DA K A`. -/
instance instIsScalarTowerKEnvOpExt1DA (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsScalarTower K (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) :=
  ⟨fun r t m =>
    (congrArg (fun f => f m)
      ((congrArg MulOpposite.unop
        ((congrArg (ext1EnvAlgHom K A) (Algebra.smul_def r t.unop)).trans
          ((ext1EnvAlgHom K A).map_mul _ t.unop))).trans
        (congrArg (fun f => ext1EnvOpRingHom K A t * f)
          (congrArg MulOpposite.unop ((ext1EnvAlgHom K A).commutes r))))).trans
      ((ext1EnvOpRingHom K A t).map_smul r m)⟩

/-- `K`-algebra structure on `End_{A^e}(Ext1DA K A)`. -/
instance instAlgebraEndExt1DA (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Algebra K (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) :=
  Module.End.instAlgebra K (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)

/-- Canonical `K`-algebra map `Z(A) → End_{A^e}(Ext1DA K A)` sending `z` to `m ↦ z • m`. -/
def centerToEnd (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Subalgebra.center K A →ₐ[K] Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) :=
  { toFun := fun z =>
      { toFun := fun m => MulOpposite.op (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A)) • m
        map_add' := fun m₁ m₂ => smul_add _ m₁ m₂
        map_smul' := fun t m =>
          (smul_smul (MulOpposite.op (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A))) t m).trans
            ((congrArg (· • m)
              ((MulOpposite.op_mul t.unop (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A))).symm.trans
                ((congrArg MulOpposite.op
                  (TensorProduct.induction_on
                    (motive := fun u : EnvelopingAlgebra K A =>
                      u * (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A)) =
                        (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A)) * u)
                    t.unop
                    ((zero_mul _).trans (mul_zero _).symm)
                    (fun a b =>
                      (Algebra.TensorProduct.tmul_mul_tmul
                        a (MulOpposite.op (z : A)) b (1 : A)).trans
                        ((congrArg₂ (· ⊗ₜ[K] ·)
                          ((MulOpposite.op_mul (z : A) a.unop).symm.trans
                            ((congrArg MulOpposite.op
                                (Subalgebra.mem_center_iff.mp z.2 a.unop).symm).trans
                              (MulOpposite.op_mul a.unop (z : A))))
                          ((mul_one b).trans (one_mul b).symm)).trans
                          (Algebra.TensorProduct.tmul_mul_tmul
                            (MulOpposite.op (z : A)) a (1 : A) b).symm))
                    (fun x y hx hy =>
                      (add_mul x y _).trans
                        ((congrArg₂ (· + ·) hx hy).trans (mul_add _ x y).symm)))).trans
                  (MulOpposite.op_mul (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A)) t.unop)))).trans
              (smul_smul t (MulOpposite.op (MulOpposite.op (z : A) ⊗ₜ[K] (1 : A))) m).symm) }
    map_one' := LinearMap.ext fun m =>
      (congrArg (· • m)
        ((congrArg MulOpposite.op
          ((congrArg (· ⊗ₜ[K] (1 : A)) MulOpposite.op_one).trans
            Algebra.TensorProduct.one_def.symm)).trans
          MulOpposite.op_one)).trans
        (one_smul (EnvelopingAlgebra K A)ᵐᵒᵖ m)
    map_mul' := fun z₁ z₂ => LinearMap.ext fun m =>
      (congrArg (· • m)
        ((congrArg MulOpposite.op
          ((congrArg₂ (· ⊗ₜ[K] ·)
              (MulOpposite.op_mul z₁.1 z₂.1)
              (one_mul (1 : A)).symm).trans
            (Algebra.TensorProduct.tmul_mul_tmul
              (MulOpposite.op z₂.1) (MulOpposite.op z₁.1) (1 : A) (1 : A)).symm)).trans
          (MulOpposite.op_mul
            (MulOpposite.op z₂.1 ⊗ₜ[K] (1 : A))
            (MulOpposite.op z₁.1 ⊗ₜ[K] (1 : A))))).trans
        (mul_smul (MulOpposite.op (MulOpposite.op z₁.1 ⊗ₜ[K] (1 : A)))
          (MulOpposite.op (MulOpposite.op z₂.1 ⊗ₜ[K] (1 : A))) m)
    map_zero' := LinearMap.ext fun m =>
      (congrArg (· • m)
        ((congrArg MulOpposite.op
          ((congrArg (· ⊗ₜ[K] (1 : A)) MulOpposite.op_zero).trans
            (TensorProduct.zero_tmul (R := K) (M := Aᵐᵒᵖ) (1 : A)))).trans
          MulOpposite.op_zero)).trans
        (zero_smul (EnvelopingAlgebra K A)ᵐᵒᵖ m)
    map_add' := fun z₁ z₂ => LinearMap.ext fun m =>
      (congrArg (· • m)
        ((congrArg MulOpposite.op
          ((congrArg (· ⊗ₜ[K] (1 : A)) (MulOpposite.op_add z₁.1 z₂.1)).trans
            (TensorProduct.add_tmul (MulOpposite.op z₁.1) (MulOpposite.op z₂.1) (1 : A)))).trans
          (MulOpposite.op_add _ _))).trans
        (add_smul (MulOpposite.op (MulOpposite.op z₁.1 ⊗ₜ[K] (1 : A)))
          (MulOpposite.op (MulOpposite.op z₂.1 ⊗ₜ[K] (1 : A))) m)
    commutes' := fun r => LinearMap.ext fun m =>
      (congrArg (· • m)
        (congrArg MulOpposite.op
          (Algebra.TensorProduct.algebraMap_apply
            (R := K) (S := K) (A := Aᵐᵒᵖ) (B := A) r).symm)).trans
        (algebraMap_smul (EnvelopingAlgebra K A)ᵐᵒᵖ r m) }

/-- The central idempotent in `Z(A)` corresponding to factor `i` of a product decomposition
`iso : A ≃ₐ[K] ∀ i : Fin r, B i`. -/
def blockIdem {K A : Type*} [Field K] [Ring A] [Algebra K A] {r : ℕ} {B : Fin r → Type*}
    [∀ i, Ring (B i)] [∀ i, Algebra K (B i)] (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r) :
    Subalgebra.center K A :=
  ⟨iso.symm (Pi.single i (1 : B i)),
    Subalgebra.mem_center_iff.mpr fun a =>
      iso.injective ((iso.map_mul a _).trans
        ((funext fun j =>
          dite (j = i)
            (fun hj => hj ▸ ((congrArg (iso a i * ·)
                ((congrFun (iso.apply_symm_apply _) i).trans (Pi.single_eq_same i 1))).trans
              ((mul_one (iso a i)).trans
                ((one_mul (iso a i)).symm.trans
                  (congrArg (· * iso a i)
                    ((congrFun (iso.apply_symm_apply _) i).trans (Pi.single_eq_same i 1)).symm)))))
            (fun hj => (congrArg (iso a j * ·)
                ((congrFun (iso.apply_symm_apply _) j).trans (Pi.single_eq_of_ne hj 1))).trans
              ((mul_zero (iso a j)).trans
                ((zero_mul (iso a j)).symm.trans
                  (congrArg (· * iso a j)
                    ((congrFun (iso.apply_symm_apply _) j).trans
                      (Pi.single_eq_of_ne hj 1)).symm))))).trans
          (iso.map_mul _ a).symm))⟩

/-- Complete answer to MathOverflow 265604 for every finite-dimensional non-semisimple
hereditary `K`-algebra `A`:
1. `A` decomposes as a `K`-algebra product `iso : A ≃ₐ[K] ∀ i : Fin r, B i` of connected
   finite-dimensional `K`-algebras `B i`.
2. Let `nonSS = {i : Fin r | ¬ IsSemisimpleRing (B i)}` be the set of non-semisimple blocks
   and `e i = blockIdem iso i ∈ Z(A)`. As a right `A^e`-module, `M = Ext^1_A(D(A), A)` has
   `e i • M = ⊥` for `i ∉ nonSS`, `e i • M` nonzero and indecomposable for `i ∈ nonSS`, and
   `M` is the internal direct sum of `{e i • M | i ∈ nonSS}`.
3. The canonical `K`-algebra map `centerToEnd K A : Z(A) → End_{A^e}(M)` is surjective with
   kernel `{z ∈ Z(A) | ∀ i ∈ nonSS, iso z i = 0}`, and `End_{A^e}(M)` is `K`-algebra
   isomorphic to `∀ i : nonSS, Z(B i)` (where each `Z(B i)` is a field). -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      IsLeftHereditary A →
      ¬ IsSemisimpleRing A →
      ∃ (r : ℕ) (B : Fin r → Type) (_ : ∀ i, Ring (B i)) (_ : ∀ i, Algebra K (B i))
        (_ : ∀ i, Module.Finite K (B i)) (iso : A ≃ₐ[K] ∀ i : Fin r, B i),
        (∀ i, IsConnectedRing (B i)) ∧
        let nonSS : Set (Fin r) := {i | ¬ IsSemisimpleRing (B i)}
        (∀ i, i ∉ nonSS → LinearMap.range (centerToEnd K A (blockIdem iso i)) = ⊥) ∧
        (∀ i, i ∈ nonSS →
          IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ
            (LinearMap.range (centerToEnd K A (blockIdem iso i)))) ∧
        DirectSum.IsInternal
          (fun i : nonSS => LinearMap.range (centerToEnd K A (blockIdem iso i.1))) ∧
        Function.Surjective (centerToEnd K A) ∧
        (∀ z : Subalgebra.center K A,
          centerToEnd K A z = 0 ↔ ∀ i ∈ nonSS, iso z.1 i = 0) ∧
        Nonempty
          (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) ≃ₐ[K]
            (∀ i : nonSS, Subalgebra.center K (B i.1))) := by
  sorry

end OMA.S_mo_265604
