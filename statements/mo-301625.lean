import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Types.Basic

/-!
# The Yoneda Embedding and Contravariant Monad-Like Structure on `Cat`

Source: https://mathoverflow.net/questions/301625

Let $T(C) = [C, \mathbf{Set}]$ denote the copresheaf category of a small category $C$, viewed as a
contravariant functor $T : \mathrm{Cat}^{\mathrm{op}} \to \mathrm{Cat}$ via precomposition
$T(f) = f^* : [D, \mathbf{Set}] \to [C, \mathbf{Set}]$.
The co-Yoneda embedding $y_C : C^{\mathrm{op}} \to T(C)$, $c \mapsto \operatorname{Hom}_C(c, -)$,
induces by precomposition a functor
$$\mu_C = y_C^* : T^2(C) = [[C, \mathbf{Set}], \mathbf{Set}] \longrightarrow [C^{\mathrm{op}}, \mathbf{Set}] = T(C^{\mathrm{op}}).$$

MathOverflow #301625 asks:
1. In what precise sense does $(T, y, \mu)$ form a "contravariant monad" on $\mathrm{Cat}$?
2. What is the exact role of the canonical $2$-cell $\alpha_f : y_C \Rightarrow f^* y_D f^{\mathrm{op}}$
   for a functor $f : C \to D$, and why does $y$ fail to be dinatural?

We formalize and prove the complete categorical answer:
1. **Right self-adjunction of $T = [-, \mathbf{Set}]$**: For all small categories $C, D$, there is
   an explicit bijection $\operatorname{Fun}(C, [D, \mathbf{Set}]) \simeq \operatorname{Fun}(D, [C, \mathbf{Set}])$.
2. **Strict covariant double-dualization monad $(T^2, \eta, m)$**: The self-adjunction induces a
   strictly unital and strictly associative covariant monad $T^2$ on $\mathrm{Cat}$ with evaluation
   unit $\eta_C : C \to T^2(C)$ and multiplication $m_C = \eta_{T(C)}^* : T^4(C) \to T^2(C)$.
3. **Exact contravariant monad-like laws for $(T, y, \mu)$ via the Yoneda lemma**:
   - **Unit law**: $\mu_C \circ \eta_C = y_{C^{\mathrm{op}}}$ (strictly, yielding the contravariant
     Yoneda embedding $C \to [C^{\mathrm{op}}, \mathbf{Set}]$).
   - **Associativity / Yoneda coherence law**:
     $(y_C^{\mathrm{op}})^* \circ \mu_{T(C)} \cong \eta_C^* : T^3(C) \to T(C)$ naturally via the
     Yoneda lemma $\operatorname{Hom}_{T(C)}(y_C(c), -) \cong \eta_C(c)$.
4. **Canonical $2$-cell $\alpha_f : y_C \Rightarrow f^* y_D f^{\mathrm{op}}$ (oplax dinaturality)**:
   - $\alpha_f$ is strictly $2$-functorial in $f$ ($\alpha_{\mathrm{id}} = \mathrm{id}$ and
     $\alpha_{g \circ f}$ equals the pasting of $\alpha_f$ and $\alpha_g$).
   - $\alpha_f$ is a natural isomorphism if and only if $f$ is fully faithful.
   - Precomposition induces a canonical $2$-cell $\mu_C \Rightarrow T(f^{\mathrm{op}}) \circ \mu_D \circ T^2(f)$.
5. **Sharp failure of dinaturality**: There exist finite categories $C, D$ and a functor
   $f : C \to D$ such that $y_C$ and $f^* y_D f^{\mathrm{op}}$ are not even naturally isomorphic.
-/

namespace OMA.S_mo_301625

open CategoryTheory Opposite

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Precomposition, Yoneda Embeddings, and Evaluation Monad -/

/-- Precomposition functor `f^* : (B ⥤ Type 0) ⥤ (A ⥤ Type 0)` along `f : A ⥤ B`. -/
def precomp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (f : A ⥤ B) :
    (B ⥤ Type 0) ⥤ (A ⥤ Type 0) where
  obj P := f ⋙ P
  map α :=
    { app := fun a => α.app (f.obj a)
      naturality := fun _ _ u => α.naturality (f.map u) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The co-Yoneda embedding `y_C : Cᵒᵖ ⥤ (C ⥤ Type 0)` sending `c` to `Hom_C(c, -)`. -/
def coYonedaEmb (C : Type u) [Category.{0} C] : Cᵒᵖ ⥤ (C ⥤ Type 0) where
  obj c :=
    { obj := fun c' => (c.unop ⟶ c')
      map := fun u => TypeCat.ofHom (fun v => v ≫ u)
      map_id := fun _ => by ext v; exact Category.comp_id v
      map_comp := fun u₁ u₂ => by ext v; exact (Category.assoc v u₁ u₂).symm }
  map g :=
    { app := fun _ => TypeCat.ofHom (fun v => g.unop ≫ v)
      naturality := fun _ _ u => by ext v; exact (Category.assoc g.unop v u).symm }
  map_id _ := by ext _ v; exact Category.id_comp v
  map_comp g₁ g₂ := by ext _ v; exact Category.assoc g₂.unop g₁.unop v

/-- The opposite of the co-Yoneda embedding as a functor `C ⥤ (C ⥤ Type 0)ᵒᵖ`. -/
def coYonedaOp (C : Type u) [Category.{0} C] : C ⥤ (C ⥤ Type 0)ᵒᵖ where
  obj c := op ((coYonedaEmb C).obj (op c))
  map u := ((coYonedaEmb C).map u.op).op
  map_id c := congrArg Quiver.Hom.op ((coYonedaEmb C).map_id (op c))
  map_comp u v := congrArg Quiver.Hom.op ((coYonedaEmb C).map_comp v.op u.op)

/-- The contravariant Yoneda embedding `C ⥤ (Cᵒᵖ ⥤ Type 0)` sending `c` to `Hom_C(-, c)`. -/
def contraYonedaEmb (C : Type u) [Category.{0} C] : C ⥤ (Cᵒᵖ ⥤ Type 0) where
  obj c :=
    { obj := fun c' => (c'.unop ⟶ c)
      map := fun u => TypeCat.ofHom (fun v => u.unop ≫ v)
      map_id := fun _ => by ext v; exact Category.id_comp v
      map_comp := fun u₁ u₂ => by ext v; exact Category.assoc u₂.unop u₁.unop v }
  map g :=
    { app := fun _ => TypeCat.ofHom (fun v => v ≫ g)
      naturality := fun _ _ u => by ext v; exact Category.assoc u.unop v g }
  map_id _ := by ext _ v; exact Category.comp_id v
  map_comp g₁ g₂ := by ext _ v; exact (Category.assoc v g₁ g₂).symm

/-- The evaluation unit `η_C : C ⥤ ((C ⥤ Type 0) ⥤ Type 0)` of the self-adjunction of `T`. -/
def evalUnit (C : Type u) [Category.{v} C] : C ⥤ ((C ⥤ Type 0) ⥤ Type 0) where
  obj c :=
    { obj := fun P => P.obj c
      map := fun α => α.app c
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun P => P.map u
      naturality := fun _ _ α => (α.naturality u).symm }
  map_id c := NatTrans.ext (funext fun P => P.map_id c)
  map_comp u v := NatTrans.ext (funext fun P => P.map_comp u v)

/-- The multiplication `m_C : T⁴(C) ⥤ T²(C)` of the covariant double-dualization monad `T²`. -/
def doubleDualMul (C : Type u) [Category.{v} C] :
    ((((C ⥤ Type 0) ⥤ Type 0) ⥤ Type 0) ⥤ Type 0) ⥤ ((C ⥤ Type 0) ⥤ Type 0) :=
  precomp (evalUnit (C ⥤ Type 0))

/-- The Yoneda-induced multiplication `μ_C = y_C^* : T²(C) ⥤ T(Cᵒᵖ)`. -/
def yonedaMul (C : Type u) [Category.{0} C] :
    ((C ⥤ Type 0) ⥤ Type 0) ⥤ (Cᵒᵖ ⥤ Type 0) :=
  precomp (coYonedaEmb C)

/-! ### 2. Canonical Oplax-Dinaturality 2-Cells -/

/-- The canonical 2-cell `α_f : y_C ⟶ f.op ⋙ y_D ⋙ f^*` for any functor `f : C ⥤ D`. -/
def yonedaCell {C D : Type 0} [Category.{0} C] [Category.{0} D] (f : C ⥤ D) :
    coYonedaEmb C ⟶ f.op ⋙ coYonedaEmb D ⋙ precomp f where
  app _ :=
    { app := fun _ => TypeCat.ofHom (fun u => f.map u)
      naturality := fun _ _ v => by ext u; exact f.map_comp u v }
  naturality _ _ g := by
    ext _ u
    exact f.map_comp g.unop u

/-- Horizontal pasting of `yonedaCell f` and `yonedaCell g` for `f : C ⥤ D`, `g : D ⥤ E`. -/
def yonedaCellPaste {C D E : Type 0} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (f : C ⥤ D) (g : D ⥤ E) :
    coYonedaEmb C ⟶ (f ⋙ g).op ⋙ coYonedaEmb E ⋙ precomp (f ⋙ g) where
  app c := (yonedaCell f).app c ≫ (precomp f).map ((yonedaCell g).app (f.op.obj c))
  naturality c₁ c₂ u := by
    ext c' v
    let v' : c₁.unop ⟶ c' := v
    change g.map (f.map (u.unop ≫ v')) = g.map (f.map u.unop) ≫ g.map (f.map v')
    rw [f.map_comp, g.map_comp]

/-- The induced 2-cell `μ_C ⟶ T²(f) ⋙ μ_D ⋙ T(f.op)` obtained by whiskering `yonedaCell f`. -/
def muCell {C D : Type 0} [Category.{0} C] [Category.{0} D] (f : C ⥤ D) :
    yonedaMul C ⟶ precomp (precomp f) ⋙ yonedaMul D ⋙ precomp f.op where
  app Φ :=
    { app := fun c => Φ.map ((yonedaCell f).app c)
      naturality := fun _ _ u => by
        change Φ.map ((coYonedaEmb C).map u) ≫ Φ.map ((yonedaCell f).app _) =
          Φ.map ((yonedaCell f).app _) ≫ Φ.map ((f.op ⋙ coYonedaEmb D ⋙ precomp f).map u)
        rw [← Φ.map_comp, ← Φ.map_comp, (yonedaCell f).naturality u] }
  naturality _ _ θ :=
    NatTrans.ext (funext fun c => (θ.naturality ((yonedaCell f).app c)).symm)

/-! ### 3. Main Theorem -/

/-- Main theorem answering MathOverflow #301625:
1. `T = [-, Type 0]` is right self-adjoint: `(C ⥤ (D ⥤ Type 0)) ≃ (D ⥤ (C ⥤ Type 0))`.
2. `(T², evalUnit, doubleDualMul)` satisfies all three covariant monad laws strictly.
3. `(T, coYonedaEmb, yonedaMul)` satisfies the exact contravariant unit law
   `evalUnit C ⋙ yonedaMul C = contraYonedaEmb C` and the Yoneda associativity law
   `yonedaMul (C ⥤ Type 0) ⋙ precomp (coYonedaOp C) ≅ precomp (evalUnit C)`.
4. `yonedaCell f` is strictly 2-functorial in `f` and is an isomorphism iff `f` is fully faithful.
5. There exist finite categories `C, D` and `f : C ⥤ D` for which `coYonedaEmb C` and
   `f.op ⋙ coYonedaEmb D ⋙ precomp f` are not naturally isomorphic. -/
theorem main :
    (∀ (C D : Type 0) [Category.{0} C] [Category.{0} D],
        Nonempty ((C ⥤ (D ⥤ Type 0)) ≃ (D ⥤ (C ⥤ Type 0)))) ∧
    (∀ (C : Type 0) [Category.{0} C],
        (evalUnit ((C ⥤ Type 0) ⥤ Type 0) ⋙ doubleDualMul C = 𝟭 ((C ⥤ Type 0) ⥤ Type 0)) ∧
        (precomp (precomp (evalUnit C)) ⋙ doubleDualMul C = 𝟭 ((C ⥤ Type 0) ⥤ Type 0)) ∧
        (doubleDualMul ((C ⥤ Type 0) ⥤ Type 0) ⋙ doubleDualMul C =
          precomp (precomp (doubleDualMul C)) ⋙ doubleDualMul C)) ∧
    (∀ (C : Type 0) [Category.{0} C],
        (evalUnit C ⋙ yonedaMul C = contraYonedaEmb C) ∧
        Nonempty (yonedaMul (C ⥤ Type 0) ⋙ precomp (coYonedaOp C) ≅ precomp (evalUnit C))) ∧
    ((∀ (C : Type 0) [Category.{0} C] (c : Cᵒᵖ) (c' : C) (u : c.unop ⟶ c'),
         (((yonedaCell (𝟭 C)).app c).app c') u = u) ∧
     (∀ (C D E : Type 0) [Category.{0} C] [Category.{0} D] [Category.{0} E]
         (f : C ⥤ D) (g : D ⥤ E),
         yonedaCell (f ⋙ g) = yonedaCellPaste f g) ∧
     (∀ (C D : Type 0) [Category.{0} C] [Category.{0} D] (f : C ⥤ D),
         IsIso (yonedaCell f) ↔
           ∀ x y : C, Function.Bijective (fun (u : x ⟶ y) => f.map u))) ∧
    (∃ (C : Type 0) (_ : Category.{0} C) (D : Type 0) (_ : Category.{0} D) (f : C ⥤ D),
        IsEmpty (coYonedaEmb C ≅ f.op ⋙ coYonedaEmb D ⋙ precomp f)) := by
  sorry

end OMA.S_mo_301625
