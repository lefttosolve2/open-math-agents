import Mathlib

/-!
# What is the colimit of the punctured $k$-cube?

Source: https://mathoverflow.net/questions/454344

For a stably monoidal $\infty$-category $\mathcal{C}$ and a fiber sequence
$I \xrightarrow{f} X \to Y$ with $I$ the monoidal unit, let $D_k(f)$ be the punctured $k$-cube
diagram $(\epsilon_1, \dots, \epsilon_k) \mapsto X^{\epsilon_1} \otimes \dotsb \otimes
X^{\epsilon_k}$ on $[1]^k \setminus \{(1, \dots, 1)\}$. The question asks whether for arbitrary
$k \in \mathbb{N}$ the colimit $\varinjlim D_k(f)$ decomposes as a direct sum of terms of the form
$X^i \otimes Y^j$.

Here we state the universal decomposition claim in the symmetric monoidal derived category
$\mathcal{D}(R)$ of every commutative ring $R$ for bounded complexes of finite free $R$-modules
$X$ (where the derived tensor product $-\otimes_R^{\mathbb{L}}-$ coincides with the tensor product
of cochain complexes, $Y = \operatorname{Cone}(f)$ is the cofiber of $f : I \to X$, and the
homotopy colimit $\operatorname{hocolim} D_{k+1}(f)$ is constructed inductively as the iterated
homotopy pushout of the $k$-faces of the punctured $(k+1)$-cube: $P_1 = I$,
$P_2 = X \cup_I^h X$, $P_{k+1} = (X^{\otimes k} \otimes I) \cup^h_{P_k \otimes I} (P_k \otimes X)$).
-/

namespace OMA.S_mo_454344

open CategoryTheory Limits MonoidalCategory CochainComplex

/-- The `n`-fold tensor power of a cochain complex of `R`-modules. -/
noncomputable def tensorPow {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) : ℕ → CochainComplex (ModuleCat.{0} R) ℤ
  | 0 => 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ)
  | n + 1 => tensorPow K n ⊗ K

/-- The inductive homotopy colimit `P_{k+1} = hocolim D_{k+1}(f)` of the punctured `(k + 1)`-cube
`[1]^{k+1} \ {(1,...,1)}` together with its canonical morphism `u_{k+1} : P_{k+1} ⟶ X^{⊗(k+1)}`.
For `k = 0`, `P_1 = I` with `u_1 : I ⟶ I ⊗ X`. For `k + 1`, splitting the `(k + 2)`-cube along
its last coordinate exhibits `hocolim D_{k+2}(f)` as the homotopy pushout (mapping cone) of
`X^{⊗(k+1)} ⊗ I ⟵ P_{k+1} ⊗ I ⟶ P_{k+1} ⊗ X`. -/
noncomputable def puncturedCubeData {R : Type} [CommRing R]
    (X : CochainComplex (ModuleCat.{0} R) ℤ)
    (f : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ X) :
    (k : ℕ) → Σ P : CochainComplex (ModuleCat.{0} R) ℤ, P ⟶ tensorPow X (k + 1)
  | 0 => ⟨𝟙_ _, (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ f)⟩
  | k + 1 =>
    let Pk := (puncturedCubeData X f k).1
    let uk := (puncturedCubeData X f k).2
    let φ : Pk ⊗ 𝟙_ _ ⟶ (tensorPow X (k + 1) ⊗ 𝟙_ _) ⊞ (Pk ⊗ X) :=
      biprod.lift (uk ⊗ₘ 𝟙 _) (-(𝟙 Pk ⊗ₘ f))
    let β : (tensorPow X (k + 1) ⊗ 𝟙_ _) ⊞ (Pk ⊗ X) ⟶ tensorPow X (k + 1) ⊗ X :=
      biprod.desc (𝟙 _ ⊗ₘ f) (uk ⊗ₘ 𝟙 X)
    ⟨CochainComplex.mappingCone φ,
      CochainComplex.mappingCone.desc φ 0 β
        (Eq.trans (HomComplex.δ_zero (n := -1) (m := 0))
          (Eq.trans (Eq.symm (HomComplex.Cochain.ofHom_zero _ _))
            (congrArg HomComplex.Cochain.ofHom
              (Eq.symm
                (Eq.trans biprod.lift_desc
                  (Eq.trans
                    (congrArg₂ (· + ·)
                      (Eq.trans (tensorHom_comp_tensorHom uk (𝟙 _) (𝟙 _) f)
                        (congrArg₂ tensorHom (Category.comp_id uk) (Category.id_comp f)))
                      (Eq.trans (Preadditive.neg_comp (𝟙 Pk ⊗ₘ f) (uk ⊗ₘ 𝟙 X))
                        (congrArg Neg.neg
                          (Eq.trans (tensorHom_comp_tensorHom (𝟙 Pk) f uk (𝟙 X))
                            (congrArg₂ tensorHom (Category.id_comp uk) (Category.comp_id f))))))
                    (add_neg_cancel (uk ⊗ₘ f))))))))⟩

/-- The homotopy colimit of the punctured `(k + 1)`-cube `D_{k+1}(f)`. -/
noncomputable def puncturedCubeColim {R : Type} [CommRing R]
    (X : CochainComplex (ModuleCat.{0} R) ℤ)
    (f : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ X) (k : ℕ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  (puncturedCubeData X f k).1

/-- A cochain complex is bounded and degreewise finite free over `R`. -/
def IsBoundedFiniteFree {R : Type} [CommRing R]
    (X : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (X.X n)) ∧
    ∀ n : ℤ, ∃ d : ℕ, Nonempty (X.X n ≅ ModuleCat.of R (Fin d → R))

/-- Two cochain complexes are isomorphic in the derived category `D(R)`. -/
def IsDerivedEquiv {R : Type} [CommRing R]
    (A B : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  Nonempty ((DerivedCategory.Q (C := ModuleCat.{0} R)).obj A ≅
    (DerivedCategory.Q (C := ModuleCat.{0} R)).obj B)

/-- Universal decomposition question from MO 454344 instantiated in the symmetric monoidal
derived category `D(R)` for every commutative ring `R`, every bounded finite-free complex `X`,
every morphism `f : I ⟶ X` (with cofiber `Y = Cone(f)`), and every `k ≥ 1`: does
`hocolim D_k(f)` decompose in `D(R)` as a finite direct sum of terms `X^{⊗ i} ⊗ Y^{⊗ j}`? -/
theorem main :
    ∀ (R : Type) [CommRing R] (X : CochainComplex (ModuleCat.{0} R) ℤ)
      (_ : IsBoundedFiniteFree X)
      (f : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ X) (k : ℕ),
      ∃ (m : ℕ) (ij : Fin m → ℕ × ℕ),
        IsDerivedEquiv (puncturedCubeColim X f k)
          (∐ fun r : Fin m =>
            tensorPow X (ij r).1 ⊗ tensorPow (CochainComplex.mappingCone f) (ij r).2) := by
  sorry

end OMA.S_mo_454344
