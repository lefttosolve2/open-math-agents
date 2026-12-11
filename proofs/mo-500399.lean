import OMAStatements.S_mo_500399

/-!
# Proof of mo-500399: Pseudo-codescent objects of discrete opfibrations in Cat

Given a cartesian natural transformation `γ : D' ⟶ D` of 3-truncated simplicial diagrams in `Cat`
whose components are discrete opfibrations, we construct the fiber functor
`fiberF0 : D₀ ⥤ SmallSetObj (D'₀)` together with its descent isomorphism
`psiIso : d₁ ⋙ fiberF0 ≅ d₀ ⋙ fiberF0` inside the small category `SmallSetObj (D'₀)` of subsets
of `Ob(D'₀)`. By the universal property of the pseudo-codescent object `(C, c)` of `D`,
`(fiberF0, psiIso)` descends to `Fbar : C ⥤ SmallSetObj (D'₀)`. We prove that its Grothendieck
category `GrothObj Fbar` (whose projection `grothProj Fbar : GrothObj Fbar ⥤ C` is a discrete
opfibration) satisfies the universal property of a pseudo-codescent object of `D'`, via the
forgetful functor `projFam : SmallFamObj (D'₀) X ⥤ SmallSetObj (D'₀)`. Hence `C'` is strictly
isomorphic over `C` to `GrothObj Fbar`, so the induced functor `u : C' ⥤ C` is a discrete
opfibration.
-/

namespace OMA.P_mo_500399

open CategoryTheory Simplicial OMA.S_mo_500399

universe u

/-! ## Section 1: Basic extensionality and simplicial identities -/

@[simp]
private lemma eqToHom_comp_eqToHom_comp {C : Type u} [Category.{u} C] {a b c d : C}
    (h₁ : a = b) (h₂ : b = c) (f : c ⟶ d) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f = eqToHom (h₁.trans h₂) ≫ f := by
  cases h₁; cases h₂; simp

private lemma eqToHom_sandwich2 {C : Type u} [Category.{u} C] {a b₁ b₂ d₁ d₂ e : C}
    (f : b₂ ⟶ d₁) (p : a = b₂) (p₁ : a = b₁) (p₂ : b₁ = b₂)
    (q : d₁ = e) (q₁ : d₁ = d₂) (q₂ : d₂ = e) :
    eqToHom p ≫ f ≫ eqToHom q = eqToHom p₁ ≫ eqToHom p₂ ≫ f ≫ eqToHom q₁ ≫ eqToHom q₂ := by
  cases p₁; cases p₂; cases q₁; cases q₂; simp

private lemma eqToHom_sandwich22 {C : Type u} [Category.{u} C] {a b₁ b₂ d₁ d₂ d₃ e : C}
    (f : b₂ ⟶ d₁) (p : a = b₂) (p₁ : a = b₁) (p₂ : b₁ = b₂)
    (q₁ : d₁ = d₂) (q₂ : d₂ = e) (r₁ : d₁ = d₃) (r₂ : d₃ = e) :
    eqToHom p ≫ f ≫ eqToHom q₁ ≫ eqToHom q₂ =
      eqToHom p₁ ≫ eqToHom p₂ ≫ f ≫ eqToHom r₁ ≫ eqToHom r₂ := by
  cases p₁; cases p₂; cases q₁; cases q₂; cases r₁; cases r₂; simp

private lemma eqToHom_sandwich32 {C : Type u} [Category.{u} C] {a b₁ b₂ b₃ d₁ d₂ d₃ e : C}
    (f : b₃ ⟶ d₁) (p : a = b₃) (p₁ : a = b₁) (p₂ : b₁ = b₂) (p₃ : b₂ = b₃)
    (q₁ : d₁ = d₂) (q₂ : d₂ = e) (r₁ : d₁ = d₃) (r₂ : d₃ = e) :
    eqToHom p ≫ f ≫ eqToHom q₁ ≫ eqToHom q₂ =
      eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃ ≫ f ≫ eqToHom r₁ ≫ eqToHom r₂ := by
  cases p₁; cases p₂; cases p₃; cases q₁; cases q₂; cases r₁; cases r₂; simp

private lemma eqToHom_r2_eq_l {C : Type u} [Category.{u} C] {a b c : C}
    (f : a ⟶ b) (p₁ : b = c) (p₂ : c = b) (q : a = a) :
    f ≫ eqToHom p₁ ≫ eqToHom p₂ = eqToHom q ≫ f := by
  cases p₁; cases p₂; simp

private lemma eqToHom_nat_sandwich {C : Type u} [Category.{u} C]
    {a₁ a₂ b₁ b₂ c₀ c₁ c₂ d₁ d₂ : C}
    {m₁ : a₂ ⟶ b₂} {m₂ : d₂ ⟶ c₀} {h₁ : b₂ ⟶ c₀} {h₂ : a₂ ⟶ d₂}
    (hsq : m₁ ≫ h₁ = h₂ ≫ m₂)
    (p₁ : a₁ = a₂) (p₂ : b₂ = b₁) (p₃ : b₁ = b₂) (p₄ : c₀ = c₁) (p₅ : c₁ = c₂)
    (q₁ : a₁ = a₂) (q₂ : d₂ = d₁) (q₃ : d₁ = d₂) (q₄ : c₀ = c₂) :
    ((eqToHom p₁ ≫ m₁ ≫ eqToHom p₂) ≫ (eqToHom p₃ ≫ h₁ ≫ eqToHom p₄)) ≫ eqToHom p₅ =
      (eqToHom q₁ ≫ h₂ ≫ eqToHom q₂) ≫ (eqToHom q₃ ≫ m₂ ≫ eqToHom q₄) := by
  cases p₁; cases p₂; cases p₄; cases p₅; cases q₂; simpa [Category.assoc] using hsq

private lemma eqToHom_sandwich_self {C : Type u} [Category.{u} C] {a b₁ b₂ c₁ c₂ d : C}
    (f : a ⟶ d) (p₁ : a = b₁) (p₂ : b₁ = b₂) (p₃ : b₂ = a)
    (q₁ : d = c₁) (q₂ : c₁ = c₂) (q₃ : c₂ = d) :
    f = eqToHom p₁ ≫ (eqToHom p₂ ≫ (eqToHom p₃ ≫ f ≫ eqToHom q₁) ≫ eqToHom q₂) ≫ eqToHom q₃ := by
  cases p₁; cases p₂; cases q₁; cases q₂; simp

private lemma functor_map_comp3 {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) {a b c d : A} (p : a = b) (g : b ⟶ c) (q : c = d) :
    F.map (eqToHom p ≫ g ≫ eqToHom q) =
      eqToHom (congrArg F.obj p) ≫ F.map g ≫ eqToHom (congrArg F.obj q) := by
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]

private lemma eqToHom_conjugate {C : Type u} [Category.{u} C] {a b c c' d e e' : C}
    {f : b ⟶ c} {g : d ⟶ e} {hc : c = c'} {hc' : c' = e} {hb : b = d}
    (hfg : f ≫ eqToHom hc ≫ eqToHom hc' = eqToHom hb ≫ g)
    (p : a = b) (q : c' = e') (r : a = d) (s : e = e') :
    eqToHom p ≫ f ≫ eqToHom hc ≫ eqToHom q = eqToHom r ≫ g ≫ eqToHom s := by
  subst p; subst hc; subst hc'; subst hb; subst q; simpa using hfg

private lemma eqToHom_cocycle_sandwich {C : Type u} [Category.{u} C]
    {a b₁ b₂ c₁ c₂ c₃ c₄ d e₁ e₂ : C}
    (f : b₂ ⟶ c₁) (g : c₄ ⟶ d)
    (p : a = b₂) (p₁ : a = b₁) (p₂ : b₁ = b₂)
    (r : c₁ = c₄) (r₁ : c₁ = c₂) (r₂ : c₂ = c₃) (r₃ : c₃ = c₄)
    (q : d = e₂) (q₁ : d = e₁) (q₂ : e₁ = e₂) :
    eqToHom p ≫ f ≫ eqToHom r ≫ g ≫ eqToHom q =
      eqToHom p₁ ≫ eqToHom p₂ ≫ f ≫ eqToHom r₁ ≫ eqToHom r₂ ≫ eqToHom r₃ ≫ g ≫
        eqToHom q₁ ≫ eqToHom q₂ := by
  cases p₁; cases p₂; cases r₁; cases r₂; cases r₃; cases q₁; cases q₂; simp

private lemma psCodescentCone_ext {D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}}
    {Y : Cat.{u, u}} {c₁ c₂ : PsCodescentCone D Y}
    (hq : c₁.q = c₂.q)
    (hθ : ∀ y : D.obj obj1,
      c₁.θ.hom.app y =
        eqToHom (Functor.congr_obj hq ((d1 D).obj y)) ≫
        c₂.θ.hom.app y ≫
        eqToHom (Functor.congr_obj hq ((d0 D).obj y)).symm) :
    c₁ = c₂ := by
  cases c₁ with | mk q₁ θ₁ u₁ co₁ =>
  cases c₂ with | mk q₂ θ₂ u₂ co₂ =>
  dsimp at hq hθ
  subst hq
  have hθ_eq : θ₁ = θ₂ := by
    apply Iso.ext; apply NatTrans.ext; funext y; simpa using hθ y
  subst hθ_eq
  rfl

private lemma whiskerCone_comp {D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}}
    {C Y Z : Cat.{u, u}} (c : PsCodescentCone D C) (H : C ⥤ Y) (K : Y ⥤ Z) :
    whiskerCone (whiskerCone c H) K = whiskerCone c (H ⋙ K) := by
  apply psCodescentCone_ext rfl
  intro y
  change K.map (H.map (c.θ.hom.app y)) =
    eqToHom rfl ≫ K.map (H.map (c.θ.hom.app y)) ≫ eqToHom rfl
  simp

private lemma whiskerCone_id {D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}}
    {C : Cat.{u, u}} (c : PsCodescentCone D C) :
    whiskerCone c (𝟭 C) = c := by
  apply psCodescentCone_ext rfl
  intro y
  change c.θ.hom.app y = eqToHom rfl ≫ c.θ.hom.app y ≫ eqToHom rfl
  simp

private abbrev tr0 : SimplexCategory.Truncated 3 := ⟨⦋0⦌, Nat.zero_le 3⟩
private abbrev tr1 : SimplexCategory.Truncated 3 := ⟨⦋1⦌, Nat.succ_le_succ (Nat.zero_le 2)⟩
private abbrev tr2 : SimplexCategory.Truncated 3 := ⟨⦋2⦌, Nat.le_succ 2⟩

private abbrev fd0 : tr0 ⟶ tr1 :=
  SimplexCategory.Truncated.δ 3 (0 : Fin 2) (Nat.zero_le 3) (Nat.succ_le_succ (Nat.zero_le 2))
private abbrev fd1 : tr0 ⟶ tr1 :=
  SimplexCategory.Truncated.δ 3 (1 : Fin 2) (Nat.zero_le 3) (Nat.succ_le_succ (Nat.zero_le 2))
private abbrev fs0 : tr1 ⟶ tr0 :=
  SimplexCategory.Truncated.σ 3 (0 : Fin 1) (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.zero_le 3)
private abbrev fd20 : tr1 ⟶ tr2 :=
  SimplexCategory.Truncated.δ 3 (0 : Fin 3) (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)
private abbrev fd21 : tr1 ⟶ tr2 :=
  SimplexCategory.Truncated.δ 3 (1 : Fin 3) (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)
private abbrev fd22 : tr1 ⟶ tr2 :=
  SimplexCategory.Truncated.δ 3 (2 : Fin 3) (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_succ 2)

private lemma fd0_comp_fs0 : fd0 ≫ fs0 = 𝟙 tr0 := by decide
private lemma fd1_comp_fs0 : fd1 ≫ fs0 = 𝟙 tr0 := by decide
private lemma fd0_comp_fd21 : fd0 ≫ fd21 = fd0 ≫ fd20 := by decide
private lemma fd0_comp_fd22 : fd0 ≫ fd22 = fd1 ≫ fd20 := by decide
private lemma fd1_comp_fd22 : fd1 ≫ fd22 = fd1 ≫ fd21 := by decide

private lemma d0_s0_obj (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (x : D.obj obj0) :
    (d0 D).obj ((s0 D).obj x) = x := by
  have h : (D.map fs0.op ≫ D.map fd0.op).toFunctor = 𝟭 (D.obj obj0) := by
    rw [← D.map_comp, ← op_comp, fd0_comp_fs0, op_id, D.map_id]; rfl
  exact Functor.congr_obj h x

private lemma d1_s0_obj (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (x : D.obj obj0) :
    (d1 D).obj ((s0 D).obj x) = x := by
  have h : (D.map fs0.op ≫ D.map fd1.op).toFunctor = 𝟭 (D.obj obj0) := by
    rw [← D.map_comp, ← op_comp, fd1_comp_fs0, op_id, D.map_id]; rfl
  exact Functor.congr_obj h x

private lemma d0_d21_obj (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (w : D.obj obj2) :
    (d0 D).obj ((d21 D).obj w) = (d0 D).obj ((d20 D).obj w) := by
  have h : (D.map fd21.op ≫ D.map fd0.op).toFunctor =
      (D.map fd20.op ≫ D.map fd0.op).toFunctor := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, fd0_comp_fd21]
  exact Functor.congr_obj h w

private lemma d0_d22_obj (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (w : D.obj obj2) :
    (d0 D).obj ((d22 D).obj w) = (d1 D).obj ((d20 D).obj w) := by
  have h : (D.map fd22.op ≫ D.map fd0.op).toFunctor =
      (D.map fd20.op ≫ D.map fd1.op).toFunctor := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, fd0_comp_fd22]
  exact Functor.congr_obj h w

private lemma d1_d22_obj (D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) (w : D.obj obj2) :
    (d1 D).obj ((d22 D).obj w) = (d1 D).obj ((d21 D).obj w) := by
  have h : (D.map fd22.op ≫ D.map fd1.op).toFunctor =
      (D.map fd21.op ≫ D.map fd1.op).toFunctor := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, fd1_comp_fd22]
  exact Functor.congr_obj h w

private lemma nat_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    {i j : (SimplexCategory.Truncated 3)ᵒᵖ} (f : i ⟶ j) (z : D'.obj i) :
    (γ.app j).toFunctor.obj ((D'.map f).toFunctor.obj z) =
      (D.map f).toFunctor.obj ((γ.app i).toFunctor.obj z) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (γ.naturality f)) z

private lemma nat_map {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    {i j : (SimplexCategory.Truncated 3)ᵒᵖ} (f : i ⟶ j) {z₁ z₂ : D'.obj i} (g : z₁ ⟶ z₂) :
    (γ.app j).toFunctor.map ((D'.map f).toFunctor.map g) =
      eqToHom (nat_obj γ f z₁) ≫
      (D.map f).toFunctor.map ((γ.app i).toFunctor.map g) ≫
      eqToHom (nat_obj γ f z₂).symm :=
  Functor.congr_hom (congrArg Cat.Hom.toFunctor (γ.naturality f)) g

private lemma nat_d0_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (z : D'.obj obj1) :
    (γ.app obj0).toFunctor.obj ((d0 D').obj z) = (d0 D).obj ((γ.app obj1).toFunctor.obj z) :=
  nat_obj γ fd0.op z

private lemma nat_d1_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (z : D'.obj obj1) :
    (γ.app obj0).toFunctor.obj ((d1 D').obj z) = (d1 D).obj ((γ.app obj1).toFunctor.obj z) :=
  nat_obj γ fd1.op z

private lemma nat_s0_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (e : D'.obj obj0) :
    (γ.app obj1).toFunctor.obj ((s0 D').obj e) = (s0 D).obj ((γ.app obj0).toFunctor.obj e) :=
  nat_obj γ fs0.op e

private lemma nat_d20_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (t : D'.obj obj2) :
    (γ.app obj1).toFunctor.obj ((d20 D').obj t) = (d20 D).obj ((γ.app obj2).toFunctor.obj t) :=
  nat_obj γ fd20.op t

private lemma nat_d21_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (t : D'.obj obj2) :
    (γ.app obj1).toFunctor.obj ((d21 D').obj t) = (d21 D).obj ((γ.app obj2).toFunctor.obj t) :=
  nat_obj γ fd21.op t

private lemma nat_d22_obj {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    (t : D'.obj obj2) :
    (γ.app obj1).toFunctor.obj ((d22 D').obj t) = (d22 D).obj ((γ.app obj2).toFunctor.obj t) :=
  nat_obj γ fd22.op t

private lemma nat_d0_map {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    {z₁ z₂ : D'.obj obj1} (g : z₁ ⟶ z₂) :
    (γ.app obj0).toFunctor.map ((d0 D').map g) =
      eqToHom (nat_d0_obj γ z₁) ≫
      (d0 D).map ((γ.app obj1).toFunctor.map g) ≫
      eqToHom (nat_d0_obj γ z₂).symm :=
  nat_map γ fd0.op g

private lemma nat_d1_map {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} (γ : D' ⟶ D)
    {z₁ z₂ : D'.obj obj1} (g : z₁ ⟶ z₂) :
    (γ.app obj0).toFunctor.map ((d1 D').map g) =
      eqToHom (nat_d1_obj γ z₁) ≫
      (d1 D).map ((γ.app obj1).toFunctor.map g) ≫
      eqToHom (nat_d1_obj γ z₂).symm :=
  nat_map γ fd1.op g

/-! ## Section 2: Discrete opfibration lifting API -/

private noncomputable def liftObj {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b : B} (f : p.obj e ⟶ b) : E :=
  (hp e b f).choose

private noncomputable def liftHom {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b : B} (f : p.obj e ⟶ b) :
    e ⟶ liftObj hp e f :=
  (hp e b f).choose_spec.choose

private lemma liftObj_eq {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b : B} (f : p.obj e ⟶ b) :
    p.obj (liftObj hp e f) = b :=
  (hp e b f).choose_spec.choose_spec.choose

private lemma liftHom_map {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b : B} (f : p.obj e ⟶ b) :
    p.map (liftHom hp e f) ≫ eqToHom (liftObj_eq hp e f) = f :=
  (hp e b f).choose_spec.choose_spec.choose_spec.1

private lemma lift_unique {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b : B} (f : p.obj e ⟶ b)
    (e'' : E) (g' : e ⟶ e'') (h' : p.obj e'' = b)
    (hmap : p.map g' ≫ eqToHom h' = f) :
    ∃ he : e'' = liftObj hp e f, g' ≫ eqToHom he = liftHom hp e f :=
  (hp e b f).choose_spec.choose_spec.choose_spec.2 e'' g' h' hmap

private lemma liftObj_eq_of_hom {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) {e e' : E} (g : e ⟶ e')
    {b : B} (h' : p.obj e' = b) (f : p.obj e ⟶ b) (hmap : p.map g ≫ eqToHom h' = f) :
    e' = liftObj hp e f :=
  (lift_unique hp e f e' g h' hmap).choose

private lemma liftHom_eq_of_hom {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) {e e' : E} (g : e ⟶ e')
    {b : B} (h' : p.obj e' = b) (f : p.obj e ⟶ b) (hmap : p.map g ≫ eqToHom h' = f) :
    g ≫ eqToHom (liftObj_eq_of_hom hp g h' f hmap) = liftHom hp e f :=
  (lift_unique hp e f e' g h' hmap).choose_spec

private lemma liftObj_id {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) :
    liftObj hp e (𝟙 (p.obj e)) = e :=
  (liftObj_eq_of_hom hp (𝟙 e) rfl (𝟙 (p.obj e)) (by simp)).symm

private lemma liftHom_id {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) :
    liftHom hp e (𝟙 (p.obj e)) = eqToHom (liftObj_id hp e).symm := by
  have h := liftHom_eq_of_hom hp (𝟙 e) rfl (𝟙 (p.obj e)) (by simp)
  simpa using h.symm

private lemma liftObj_comp {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b₁ b₂ : B}
    (f₁ : p.obj e ⟶ b₁) (f₂ : b₁ ⟶ b₂) :
    liftObj hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂) =
      liftObj hp e (f₁ ≫ f₂) := by
  apply liftObj_eq_of_hom hp
    (liftHom hp e f₁ ≫ liftHom hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂))
    (liftObj_eq hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂))
  rw [Functor.map_comp, Category.assoc, liftHom_map, ← Category.assoc, liftHom_map]

private lemma liftHom_comp {E B : Type u} [Category.{u} E] [Category.{u} B]
    {p : E ⥤ B} (hp : IsDiscreteOpfibration p) (e : E) {b₁ b₂ : B}
    (f₁ : p.obj e ⟶ b₁) (f₂ : b₁ ⟶ b₂) :
    liftHom hp e f₁ ≫
      liftHom hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂) ≫
      eqToHom (liftObj_comp hp e f₁ f₂) = liftHom hp e (f₁ ≫ f₂) := by
  have h := liftHom_eq_of_hom hp
    (liftHom hp e f₁ ≫ liftHom hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂))
    (liftObj_eq hp (liftObj hp e f₁) (eqToHom (liftObj_eq hp e f₁) ≫ f₂))
    (f₁ ≫ f₂)
    (by rw [Functor.map_comp, Category.assoc, liftHom_map, ← Category.assoc, liftHom_map])
  simpa [Category.assoc] using h

private lemma isDiscreteOpfibration_comp_iso {C' E C : Type u}
    [Category.{u} C'] [Category.{u} E] [Category.{u} C]
    {k : C' ⥤ E} {kInv : E ⥤ C'} {p : E ⥤ C}
    (hk₁ : k ⋙ kInv = 𝟭 C') (hk₂ : kInv ⋙ k = 𝟭 E)
    (hp : IsDiscreteOpfibration p) :
    IsDiscreteOpfibration (k ⋙ p) := by
  intro c' b f
  rcases hp (k.obj c') b f with ⟨e', g, hpe', hmap, huniq⟩
  have hke' : k.obj (kInv.obj e') = e' := Functor.congr_obj hk₂ e'
  have hkc' : kInv.obj (k.obj c') = c' := Functor.congr_obj hk₁ c'
  refine ⟨kInv.obj e', eqToHom hkc'.symm ≫ kInv.map g, (congrArg p.obj hke').trans hpe', ?_, ?_⟩
  · have hcomp : k.map (eqToHom hkc'.symm ≫ kInv.map g) ≫ eqToHom hke' = g := by
      have hkmap := Functor.congr_hom hk₂ g
      dsimp at hkmap
      rw [Functor.map_comp, Category.assoc, hkmap, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id, ← Category.assoc, eqToHom_map,
        eqToHom_trans, eqToHom_refl, Category.id_comp]
    dsimp [Functor.comp_obj, Functor.comp_map]
    rw [← eqToHom_trans (congrArg p.obj hke') hpe', ← Category.assoc,
      ← eqToHom_map p hke', ← p.map_comp, hcomp, hmap]
  · intro c'' g' h' hmap'
    rcases huniq (k.obj c'') (k.map g') h' hmap' with ⟨he, hkeq⟩
    have hc'' : c'' = kInv.obj e' :=
      (Functor.congr_obj hk₁ c'').symm.trans (congrArg kInv.obj he)
    refine ⟨hc'', ?_⟩
    have hg1 := Functor.congr_hom hk₁ g'
    dsimp at hg1
    have hkinv : kInv.map (k.map g') ≫ eqToHom (congrArg kInv.obj he) = kInv.map g := by
      rw [← eqToHom_map kInv he, ← kInv.map_comp, hkeq]
    calc g' ≫ eqToHom hc''
        = eqToHom hkc'.symm ≫ kInv.map (k.map g') ≫
          eqToHom (Functor.congr_obj hk₁ c'') ≫ eqToHom hc'' := by
            rw [hg1]; simp [Category.assoc]
      _ = eqToHom hkc'.symm ≫ kInv.map (k.map g') ≫
          eqToHom (congrArg kInv.obj he) := by rw [eqToHom_trans]
      _ = eqToHom hkc'.symm ≫ kInv.map g := by rw [hkinv]

/-! ## Section 3: Pullback fiber bijection in `Cat` via `Discrete PUnit` -/

private def constCatHom (C : Cat.{u, u}) (x : C) :
    Cat.of (Discrete PUnit.{u + 1}) ⟶ C :=
  ((Functor.const (Discrete PUnit.{u + 1})).obj x).toCatHom

private lemma constCatHom_comp {C D : Cat.{u, u}} (F : C ⟶ D) (x : C) :
    constCatHom C x ≫ F = constCatHom D (F.toFunctor.obj x) := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (by intro ⟨⟨⟩⟩; rfl) ?_
  intro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
  have hf : f = 𝟙 _ := by rcases f with ⟨⟨_⟩⟩; rfl
  subst hf
  change F.toFunctor.map (𝟙 x) = eqToHom rfl ≫ 𝟙 (F.toFunctor.obj x) ≫ eqToHom rfl
  simp

private lemma pullback_fiber_exists_unique
    {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}} {γ : D' ⟶ D}
    (hcart : IsCartesianNatTrans γ)
    {i j : (SimplexCategory.Truncated 3)ᵒᵖ} (f : i ⟶ j)
    (x : D.obj i) (e : D'.obj j)
    (he : (γ.app j).toFunctor.obj e = (D.map f).toFunctor.obj x) :
    ∃! z : D'.obj i, (D'.map f).toFunctor.obj z = e ∧ (γ.app i).toFunctor.obj z = x := by
  have hP := hcart f
  have hw : constCatHom (D'.obj j) e ≫ γ.app j = constCatHom (D.obj i) x ≫ D.map f := by
    rw [constCatHom_comp, constCatHom_comp, he]
  let l := hP.lift (constCatHom (D'.obj j) e) (constCatHom (D.obj i) x) hw
  refine ⟨l.toFunctor.obj ⟨PUnit.unit⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (hP.lift_fst _ _ hw)) ⟨PUnit.unit⟩
  · exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (hP.lift_snd _ _ hw)) ⟨PUnit.unit⟩
  · intro z' ⟨hz1, hz2⟩
    have hl' : constCatHom (D'.obj i) z' = l := by
      apply hP.hom_ext
      · rw [constCatHom_comp, hz1, hP.lift_fst]
      · rw [constCatHom_comp, hz2, hP.lift_snd]
    exact Functor.congr_obj (congrArg Cat.Hom.toFunctor hl') ⟨PUnit.unit⟩

/-! ## Section 4: Small categories `SmallSetObj` and `SmallFamObj` -/

private abbrev castMem {U : Type u} {A B : Set U} (h : A = B) (s : A) : B :=
  ⟨s.1, h ▸ s.2⟩

private structure SmallSetObj (U : Type u) where
  carrier : Set U

private instance smallSetCategory (U : Type u) : Category.{u} (SmallSetObj U) where
  Hom A B := A.carrier → B.carrier
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private abbrev SmallSetCat (U : Type u) : Cat.{u, u} :=
  Cat.of (SmallSetObj U)

@[simp]
private lemma smallSet_id_apply {U : Type u} (A : SmallSetObj U) (s : A.carrier) :
    (𝟙 A : A ⟶ A) s = s := rfl

@[simp]
private lemma smallSet_comp_apply {U : Type u} {A B C : SmallSetObj U}
    (f : A ⟶ B) (g : B ⟶ C) (s : A.carrier) :
    (f ≫ g) s = g (f s) := rfl

private structure SmallFamObj (U X : Type u) where
  carrier : Set U
  val : carrier → X

private structure SmallFamHom {U X : Type u} [Category.{u} X] (a b : SmallFamObj U X) where
  map : a.carrier → b.carrier
  hom : ∀ s : a.carrier, a.val s ⟶ b.val (map s)

private lemma smallFamHom_ext {U X : Type u} [Category.{u} X] {a b : SmallFamObj U X}
    {f g : SmallFamHom a b} (hmap : f.map = g.map)
    (hhom : ∀ s : a.carrier, f.hom s ≫ eqToHom (congrArg b.val (congrFun hmap s)) = g.hom s) :
    f = g := by
  cases f with | mk mf hf =>
  cases g with | mk mg hg =>
  dsimp at hmap hhom
  subst hmap
  have h : hf = hg := by funext s; simpa using hhom s
  subst h
  rfl

private lemma smallFam_id_comp {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (f : SmallFamHom a b) :
    SmallFamHom.mk (f.map ∘ id) (fun s => 𝟙 (a.val s) ≫ f.hom s) = f := by
  apply smallFamHom_ext (by rfl)
  intro s; simp

private lemma smallFam_comp_id {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (f : SmallFamHom a b) :
    SmallFamHom.mk (id ∘ f.map) (fun s => f.hom s ≫ 𝟙 (b.val (f.map s))) = f := by
  apply smallFamHom_ext (by rfl)
  intro s; simp

private lemma smallFam_assoc {U X : Type u} [Category.{u} X]
    {a b c d : SmallFamObj U X}
    (f : SmallFamHom a b) (g : SmallFamHom b c) (h : SmallFamHom c d) :
    SmallFamHom.mk (h.map ∘ (g.map ∘ f.map))
      (fun s => (f.hom s ≫ g.hom (f.map s)) ≫ h.hom (g.map (f.map s))) =
    SmallFamHom.mk ((h.map ∘ g.map) ∘ f.map)
      (fun s => f.hom s ≫ g.hom (f.map s) ≫ h.hom (g.map (f.map s))) := by
  apply smallFamHom_ext (by rfl)
  intro s; simp [Category.assoc]

private instance smallFamCategory (U X : Type u) [Category.{u} X] :
    Category.{u} (SmallFamObj U X) where
  Hom := SmallFamHom
  id a := ⟨id, fun s => 𝟙 (a.val s)⟩
  comp f g := ⟨g.map ∘ f.map, fun s => f.hom s ≫ g.hom (f.map s)⟩
  id_comp := smallFam_id_comp
  comp_id := smallFam_comp_id
  assoc := smallFam_assoc

private abbrev SmallFamCat (U : Type u) (X : Cat.{u, u}) : Cat.{u, u} :=
  Cat.of (SmallFamObj U X)

@[simp]
private lemma smallFam_id_map {U X : Type u} [Category.{u} X] (a : SmallFamObj U X) :
    (𝟙 a : a ⟶ a).map = id := rfl

@[simp]
private lemma smallFam_id_hom {U X : Type u} [Category.{u} X] (a : SmallFamObj U X)
    (s : a.carrier) : (𝟙 a : a ⟶ a).hom s = 𝟙 (a.val s) := rfl

@[simp]
private lemma smallFam_comp_map {U X : Type u} [Category.{u} X]
    {a b c : SmallFamObj U X} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).map = g.map ∘ f.map := rfl

@[simp]
private lemma smallFam_comp_hom {U X : Type u} [Category.{u} X]
    {a b c : SmallFamObj U X} (f : a ⟶ b) (g : b ⟶ c) (s : a.carrier) :
    (f ≫ g).hom s = f.hom s ≫ g.hom (f.map s) := rfl

private def projFam (U : Type u) (X : Cat.{u, u}) :
    SmallFamObj U X ⥤ SmallSetObj U where
  obj a := ⟨a.carrier⟩
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl

private def projFamCat (U : Type u) (X : Cat.{u, u}) :
    SmallFamCat U X ⥤ SmallSetCat U :=
  projFam U X

private lemma projFam_carrier {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}}
    {Gtilde : C ⥤ SmallFamObj U X} (hπ : Gtilde ⋙ projFam U X = Fbar) (c : C) :
    (Gtilde.obj c).carrier = (Fbar.obj c).carrier :=
  congrArg SmallSetObj.carrier (Functor.congr_obj hπ c)

private lemma smallSetObj_eqToHom {U : Type u} {A B : SmallSetObj U} (h : A = B) (s : A.carrier) :
    (eqToHom h : A ⟶ B) s = castMem (congrArg SmallSetObj.carrier h) s := by
  cases h; rfl

private lemma smallFamObj_eqToHom_map {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (h : a = b) (s : a.carrier) :
    (eqToHom h : a ⟶ b).map s = castMem (congrArg SmallFamObj.carrier h) s := by
  cases h; rfl

private lemma smallFamObj_eqToHom_map_eq {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (h : a = b) :
    (eqToHom h : a ⟶ b).map =
      (eqToHom (congrArg (projFam U (Cat.of X)).obj h) :
        (projFam U (Cat.of X)).obj a ⟶ (projFam U (Cat.of X)).obj b) := by
  cases h; rfl

private lemma smallFamObj_eqToHom_hom {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (h : a = b) (s : a.carrier)
    (hv : a.val s = b.val ((eqToHom h : a ⟶ b).map s)) :
    (eqToHom h : a ⟶ b).hom s = eqToHom hv := by
  cases h; rfl

private lemma smallFamHom_eq_hom {U X : Type u} [Category.{u} X] {a b : SmallFamObj U X}
    {f g : a ⟶ b} (h : f = g) (s : a.carrier) :
    f.hom s ≫ eqToHom (congrArg b.val (congrFun (congrArg SmallFamHom.map h) s)) = g.hom s := by
  subst h; simp

private lemma smallFamObj_ext {U X : Type u} {a b : SmallFamObj U X}
    (hc : a.carrier = b.carrier)
    (hv : ∀ s : a.carrier, a.val s = b.val (castMem hc s)) : a = b := by
  cases a; cases b; dsimp at hc hv; subst hc; congr 1; funext s; exact hv s

private lemma smallFam_hom_congr {U X : Type u} [Category.{u} X]
    {a b : SmallFamObj U X} (f : a ⟶ b) {s₁ s₂ : a.carrier} (hs : s₁ = s₂) :
    f.hom s₁ = eqToHom (congrArg a.val hs) ≫ f.hom s₂ ≫
      eqToHom (congrArg b.val (congrArg f.map hs)).symm := by
  subst hs; simp

/-! ## Section 5: The Grothendieck category of `Fbar : C ⥤ SmallSetObj U` -/

private structure GrothObj {C : Type u} [Category.{u} C] {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) where
  base : C
  fiber : (Fbar.obj base).carrier

private structure GrothHom {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} (p₁ p₂ : GrothObj Fbar) where
  hom : p₁.base ⟶ p₂.base
  eq : Fbar.map hom p₁.fiber = p₂.fiber

private lemma grothHom_ext {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {p₁ p₂ : GrothObj Fbar}
    {f g : GrothHom p₁ p₂} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private lemma groth_id_eq {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} (p : GrothObj Fbar) :
    Fbar.map (𝟙 p.base) p.fiber = p.fiber := by
  rw [Fbar.map_id]; rfl

private lemma groth_comp_eq {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {p₁ p₂ p₃ : GrothObj Fbar}
    (f : GrothHom p₁ p₂) (g : GrothHom p₂ p₃) :
    Fbar.map (f.hom ≫ g.hom) p₁.fiber = p₃.fiber := by
  rw [Fbar.map_comp]
  change Fbar.map g.hom (Fbar.map f.hom p₁.fiber) = p₃.fiber
  rw [f.eq, g.eq]

private instance grothCategory {C : Type u} [Category.{u} C] {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) : Category.{u} (GrothObj Fbar) where
  Hom := GrothHom
  id p := ⟨𝟙 p.base, groth_id_eq p⟩
  comp f g := ⟨f.hom ≫ g.hom, groth_comp_eq f g⟩
  id_comp f := grothHom_ext (Category.id_comp f.hom)
  comp_id f := grothHom_ext (Category.comp_id f.hom)
  assoc f g h := grothHom_ext (Category.assoc f.hom g.hom h.hom)

@[simp]
private lemma groth_id_hom {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} (p : GrothObj Fbar) :
    (𝟙 p : p ⟶ p).hom = 𝟙 p.base := rfl

@[simp]
private lemma groth_comp_hom {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {p₁ p₂ p₃ : GrothObj Fbar} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private abbrev GrothCat {C : Type u} [Category.{u} C] {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) : Cat.{u, u} :=
  Cat.of (GrothObj Fbar)

private def grothProj {C : Type u} [Category.{u} C] {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) : GrothObj Fbar ⥤ C where
  obj p := p.base
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

private def grothProjCat {C : Cat.{u, u}} {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) : GrothCat Fbar ⥤ C :=
  grothProj Fbar

private lemma grothHom_comp3_hom {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {p₁ p₂ p₃ p₄ : GrothObj Fbar}
    (h₁ : p₁ = p₂) (f : p₂ ⟶ p₃) (h₂ : p₃ = p₄) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).hom =
      eqToHom (congrArg GrothObj.base h₁) ≫ f.hom ≫ eqToHom (congrArg GrothObj.base h₂) := by
  subst h₁; subst h₂; simp

private lemma grothObj_eqToHom {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {p₁ p₂ : GrothObj Fbar} (h : p₁ = p₂) :
    (eqToHom h : p₁ ⟶ p₂).hom = eqToHom (congrArg GrothObj.base h) := by
  cases h; rfl

private lemma grothProj_isDiscreteOpfibration {C : Type u} [Category.{u} C] {U : Type u}
    (Fbar : C ⥤ SmallSetObj U) : IsDiscreteOpfibration (grothProj Fbar) := by
  intro p b f
  change p.base ⟶ b at f
  refine ⟨⟨b, Fbar.map f p.fiber⟩, ⟨f, rfl⟩, rfl, ?_, ?_⟩
  · change f ≫ eqToHom rfl = f; simp
  · intro p'' g' h' hmap
    change p''.base = b at h'
    change g'.hom ≫ eqToHom h' = f at hmap
    have hp'' : p'' = ⟨b, Fbar.map f p.fiber⟩ := by
      cases p'' with | mk b'' s'' =>
      dsimp at h' g' hmap
      subst h'
      have hg : g'.hom = f := by simpa [eqToHom_refl] using hmap
      have hs : s'' = Fbar.map f p.fiber := by
        have heq := g'.eq; dsimp at heq; rw [← heq, hg]
      subst hs; rfl
    refine ⟨hp'', ?_⟩
    apply grothHom_ext
    change g'.hom ≫ (eqToHom hp'').hom = f
    rw [grothObj_eqToHom hp'']; exact hmap

/-! ## Section 6: Bijection between `GrothObj Fbar ⥤ X` and lifts to `SmallFamObj U X` -/

private def grothToFamObj {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X) (c : C) :
    SmallFamObj U X :=
  ⟨(Fbar.obj c).carrier, fun s => G.obj ⟨c, s⟩⟩

private def grothToFamMap {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X)
    {c₁ c₂ : C} (f : c₁ ⟶ c₂) : grothToFamObj G c₁ ⟶ grothToFamObj G c₂ :=
  ⟨Fbar.map f, fun _ => G.map ⟨f, rfl⟩⟩

private lemma grothToFam_map_id {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X) (c : C) :
    grothToFamMap G (𝟙 c) = 𝟙 (grothToFamObj G c) := by
  apply smallFamHom_ext (Fbar.map_id c)
  intro s
  have heq : (⟨c, Fbar.map (𝟙 c) s⟩ : GrothObj Fbar) = ⟨c, s⟩ := by
    congr 1; exact groth_id_eq ⟨c, s⟩
  have h1 : (⟨𝟙 c, rfl⟩ : (⟨c, s⟩ : GrothObj Fbar) ⟶ ⟨c, Fbar.map (𝟙 c) s⟩) ≫ eqToHom heq =
      𝟙 (⟨c, s⟩ : GrothObj Fbar) := by
    apply grothHom_ext; change 𝟙 c ≫ (eqToHom heq).hom = 𝟙 c; rw [grothObj_eqToHom heq]; simp
  dsimp [grothToFamObj, grothToFamMap]
  calc G.map (⟨𝟙 c, rfl⟩ : (⟨c, s⟩ : GrothObj Fbar) ⟶ ⟨c, Fbar.map (𝟙 c) s⟩) ≫
        eqToHom (congrArg (fun t => G.obj ⟨c, t⟩) (congrFun (Fbar.map_id c) s))
      = G.map (⟨𝟙 c, rfl⟩ : (⟨c, s⟩ : GrothObj Fbar) ⟶ ⟨c, Fbar.map (𝟙 c) s⟩) ≫
        G.map (eqToHom heq) := by rw [eqToHom_map]
    _ = G.map ((⟨𝟙 c, rfl⟩ : (⟨c, s⟩ : GrothObj Fbar) ⟶ ⟨c, Fbar.map (𝟙 c) s⟩) ≫ eqToHom heq) :=
        (G.map_comp _ _).symm
    _ = G.map (𝟙 (⟨c, s⟩ : GrothObj Fbar)) := by rw [h1]
    _ = 𝟙 (G.obj ⟨c, s⟩) := G.map_id _

private lemma grothToFam_map_comp {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X)
    {c₁ c₂ c₃ : C} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    grothToFamMap G (f ≫ g) = grothToFamMap G f ≫ grothToFamMap G g := by
  apply smallFamHom_ext (Fbar.map_comp f g)
  intro s
  have heq : (⟨c₃, Fbar.map (f ≫ g) s⟩ : GrothObj Fbar) =
      ⟨c₃, Fbar.map g (Fbar.map f s)⟩ := by
    congr 1; exact congrFun (Fbar.map_comp f g) s
  have h1 : (⟨f ≫ g, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₃, Fbar.map (f ≫ g) s⟩) ≫ eqToHom heq =
      (⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩) ≫
      (⟨g, rfl⟩ : (⟨c₂, Fbar.map f s⟩ : GrothObj Fbar) ⟶ ⟨c₃, Fbar.map g (Fbar.map f s)⟩) := by
    apply grothHom_ext; change (f ≫ g) ≫ (eqToHom heq).hom = f ≫ g; rw [grothObj_eqToHom heq]; simp
  dsimp [grothToFamObj, grothToFamMap]
  calc G.map (⟨f ≫ g, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₃, Fbar.map (f ≫ g) s⟩) ≫
        eqToHom (congrArg (fun t => G.obj ⟨c₃, t⟩) (congrFun (Fbar.map_comp f g) s))
      = G.map (⟨f ≫ g, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₃, Fbar.map (f ≫ g) s⟩) ≫
        G.map (eqToHom heq) := by rw [eqToHom_map]
    _ = G.map ((⟨f ≫ g, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₃, Fbar.map (f ≫ g) s⟩) ≫
          eqToHom heq) := (G.map_comp _ _).symm
    _ = G.map ((⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩) ≫
          (⟨g, rfl⟩ : (⟨c₂, Fbar.map f s⟩ : GrothObj Fbar) ⟶
            ⟨c₃, Fbar.map g (Fbar.map f s)⟩)) := by rw [h1]
    _ = G.map (⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩) ≫
        G.map (⟨g, rfl⟩ : (⟨c₂, Fbar.map f s⟩ : GrothObj Fbar) ⟶
          ⟨c₃, Fbar.map g (Fbar.map f s)⟩) := G.map_comp _ _

private def grothToFam {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X) :
    C ⥤ SmallFamObj U X where
  obj := grothToFamObj G
  map := grothToFamMap G
  map_id := grothToFam_map_id G
  map_comp := grothToFam_map_comp G

private lemma famProj_map_eq {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}}
    (Gtilde : C ⥤ SmallFamObj U X) (hπ : Gtilde ⋙ projFam U X = Fbar)
    {c₁ c₂ : C} (f : c₁ ⟶ c₂) (s : (Fbar.obj c₁).carrier) :
    (Gtilde.map f).map (castMem (projFam_carrier hπ c₁).symm s) =
      castMem (projFam_carrier hπ c₂).symm (Fbar.map f s) := by
  have hm := Functor.congr_hom hπ f
  have h1 := congrFun hm (castMem (projFam_carrier hπ c₁).symm s)
  change (Gtilde.map f).map (castMem (projFam_carrier hπ c₁).symm s) =
    (eqToHom (Functor.congr_obj hπ c₂).symm : _ ⟶ _)
      (Fbar.map f ((eqToHom (Functor.congr_obj hπ c₁) : _ ⟶ _)
        (castMem (projFam_carrier hπ c₁).symm s))) at h1
  rw [h1, smallSetObj_eqToHom, smallSetObj_eqToHom]
  rfl

private lemma famToGroth_map_id {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}}
    (Gtilde : C ⥤ SmallFamObj U X) (hπ : Gtilde ⋙ projFam U X = Fbar)
    (p : GrothObj Fbar) :
    (Gtilde.map (𝟙 p.base)).hom (castMem (projFam_carrier hπ p.base).symm p.fiber) ≫
      eqToHom (congrArg (Gtilde.obj p.base).val
        ((famProj_map_eq Gtilde hπ (𝟙 p.base) p.fiber).trans
          (congrArg (castMem (projFam_carrier hπ p.base).symm) (groth_id_eq p)))) =
    𝟙 ((Gtilde.obj p.base).val (castMem (projFam_carrier hπ p.base).symm p.fiber)) := by
  have h1 : ∀ (s0 : (Gtilde.obj p.base).carrier)
      (k : Gtilde.obj p.base ⟶ Gtilde.obj p.base) (hk : k = 𝟙 _) (he : k.map s0 = s0),
      k.hom s0 ≫ eqToHom (congrArg (Gtilde.obj p.base).val he) = 𝟙 _ := by
    intro s0 k hk he; subst hk; simp
  exact h1 _ (Gtilde.map (𝟙 p.base)) (Gtilde.map_id p.base)
    ((famProj_map_eq Gtilde hπ (𝟙 p.base) p.fiber).trans
      (congrArg (castMem (projFam_carrier hπ p.base).symm) (groth_id_eq p)))

private lemma famToGroth_map_comp {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}}
    (Gtilde : C ⥤ SmallFamObj U X) (hπ : Gtilde ⋙ projFam U X = Fbar)
    {p₁ p₂ p₃ : GrothObj Fbar} (f : GrothHom p₁ p₂) (g : GrothHom p₂ p₃) :
    (Gtilde.map (f.hom ≫ g.hom)).hom (castMem (projFam_carrier hπ p₁.base).symm p₁.fiber) ≫
      eqToHom (congrArg (Gtilde.obj p₃.base).val
        ((famProj_map_eq Gtilde hπ (f.hom ≫ g.hom) p₁.fiber).trans
          (congrArg (castMem (projFam_carrier hπ p₃.base).symm) (groth_comp_eq f g)))) =
    ((Gtilde.map f.hom).hom (castMem (projFam_carrier hπ p₁.base).symm p₁.fiber) ≫
      eqToHom (congrArg (Gtilde.obj p₂.base).val
        ((famProj_map_eq Gtilde hπ f.hom p₁.fiber).trans
          (congrArg (castMem (projFam_carrier hπ p₂.base).symm) f.eq)))) ≫
    ((Gtilde.map g.hom).hom (castMem (projFam_carrier hπ p₂.base).symm p₂.fiber) ≫
      eqToHom (congrArg (Gtilde.obj p₃.base).val
        ((famProj_map_eq Gtilde hπ g.hom p₂.fiber).trans
          (congrArg (castMem (projFam_carrier hπ p₃.base).symm) g.eq)))) := by
  have h1 : ∀ (s1 : (Gtilde.obj p₁.base).carrier) (s2 : (Gtilde.obj p₂.base).carrier)
      (s3 : (Gtilde.obj p₃.base).carrier)
      (k : Gtilde.obj p₁.base ⟶ Gtilde.obj p₃.base)
      (a : Gtilde.obj p₁.base ⟶ Gtilde.obj p₂.base)
      (b : Gtilde.obj p₂.base ⟶ Gtilde.obj p₃.base)
      (hk : k = a ≫ b) (he1 : a.map s1 = s2) (he2 : b.map s2 = s3) (he3 : k.map s1 = s3),
      k.hom s1 ≫ eqToHom (congrArg (Gtilde.obj p₃.base).val he3) =
      (a.hom s1 ≫ eqToHom (congrArg (Gtilde.obj p₂.base).val he1)) ≫
      (b.hom s2 ≫ eqToHom (congrArg (Gtilde.obj p₃.base).val he2)) := by
    intro s1 s2 s3 k a b hk he1 he2 he3
    subst hk; subst he1; simp [Category.assoc]
  exact h1 _ _ _ (Gtilde.map (f.hom ≫ g.hom)) (Gtilde.map f.hom) (Gtilde.map g.hom)
    (Gtilde.map_comp f.hom g.hom)
    ((famProj_map_eq Gtilde hπ f.hom p₁.fiber).trans
      (congrArg (castMem (projFam_carrier hπ p₂.base).symm) f.eq))
    ((famProj_map_eq Gtilde hπ g.hom p₂.fiber).trans
      (congrArg (castMem (projFam_carrier hπ p₃.base).symm) g.eq))
    ((famProj_map_eq Gtilde hπ (f.hom ≫ g.hom) p₁.fiber).trans
      (congrArg (castMem (projFam_carrier hπ p₃.base).symm) (groth_comp_eq f g)))

private def famToGroth {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}}
    (Gtilde : C ⥤ SmallFamObj U X) (hπ : Gtilde ⋙ projFam U X = Fbar) :
    GrothObj Fbar ⥤ X where
  obj p :=
    (Gtilde.obj p.base).val (castMem (projFam_carrier hπ p.base).symm p.fiber)
  map f :=
    (Gtilde.map f.hom).hom (castMem (projFam_carrier hπ _).symm _) ≫
      eqToHom (congrArg (Gtilde.obj _).val
        ((famProj_map_eq Gtilde hπ f.hom _).trans
          (congrArg (castMem (projFam_carrier hπ _).symm) f.eq)))
  map_id := famToGroth_map_id Gtilde hπ
  map_comp := famToGroth_map_comp Gtilde hπ

private lemma famToGroth_grothToFam {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} (G : GrothObj Fbar ⥤ X) :
    famToGroth (grothToFam G) rfl = G := by
  refine CategoryTheory.Functor.ext (by intro _; rfl) ?_
  intro p₁ p₂ f
  change GrothObj Fbar at p₁ p₂
  change p₁ ⟶ p₂ at f
  have heq : (⟨p₂.base, Fbar.map f.hom p₁.fiber⟩ : GrothObj Fbar) = p₂ := by
    cases p₂; dsimp at f ⊢; congr 1; exact f.eq
  have h1 : (⟨f.hom, rfl⟩ : p₁ ⟶ ⟨p₂.base, Fbar.map f.hom p₁.fiber⟩) ≫ eqToHom heq = f := by
    apply grothHom_ext; change f.hom ≫ (eqToHom heq).hom = f.hom; rw [grothObj_eqToHom heq]; simp
  change G.map (⟨f.hom, rfl⟩ : p₁ ⟶ ⟨p₂.base, Fbar.map f.hom p₁.fiber⟩) ≫
      eqToHom (congrArg (fun t => G.obj ⟨p₂.base, t⟩) f.eq) =
    eqToHom rfl ≫ G.map f ≫ eqToHom rfl
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  calc G.map (⟨f.hom, rfl⟩ : p₁ ⟶ ⟨p₂.base, Fbar.map f.hom p₁.fiber⟩) ≫
        eqToHom (congrArg (fun t => G.obj ⟨p₂.base, t⟩) f.eq)
      = G.map (⟨f.hom, rfl⟩ : p₁ ⟶ ⟨p₂.base, Fbar.map f.hom p₁.fiber⟩) ≫
        G.map (eqToHom heq) := by rw [eqToHom_map]
    _ = G.map ((⟨f.hom, rfl⟩ : p₁ ⟶ ⟨p₂.base, Fbar.map f.hom p₁.fiber⟩) ≫ eqToHom heq) :=
        (G.map_comp _ _).symm
    _ = G.map f := by rw [h1]

private lemma grothNatToFam_nat {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} {G₁ G₂ : GrothObj Fbar ⥤ X}
    (α : G₁ ⟶ G₂) {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    (grothToFam G₁).map f ≫
      (⟨id, fun s => α.app ⟨c₂, s⟩⟩ : (grothToFam G₁).obj c₂ ⟶ (grothToFam G₂).obj c₂) =
    (⟨id, fun s => α.app ⟨c₁, s⟩⟩ : (grothToFam G₁).obj c₁ ⟶ (grothToFam G₂).obj c₁) ≫
      (grothToFam G₂).map f := by
  apply smallFamHom_ext (by rfl)
  intro s
  dsimp only [grothToFam, grothToFamObj, grothToFamMap] at s ⊢
  simp only [smallFam_comp_hom]
  change (G₁.map (⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩) ≫
      α.app ⟨c₂, Fbar.map f s⟩) ≫ eqToHom rfl =
    α.app ⟨c₁, s⟩ ≫ G₂.map (⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩)
  rw [eqToHom_refl, Category.comp_id]
  exact α.naturality (⟨f, rfl⟩ : (⟨c₁, s⟩ : GrothObj Fbar) ⟶ ⟨c₂, Fbar.map f s⟩)

private def grothNatToFam {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} {G₁ G₂ : GrothObj Fbar ⥤ X}
    (α : G₁ ⟶ G₂) : grothToFam G₁ ⟶ grothToFam G₂ where
  app c := ⟨id, fun s => α.app ⟨c, s⟩⟩
  naturality _ _ f := grothNatToFam_nat α f

private lemma famNatToGroth_nat {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} {G₁ G₂ : GrothObj Fbar ⥤ X}
    (αtilde : grothToFam G₁ ⟶ grothToFam G₂)
    (hπ : Functor.whiskerRight αtilde (projFam U X) = 𝟙 Fbar)
    {p₁ p₂ : GrothObj Fbar} (f : GrothHom p₁ p₂) :
    G₁.map f ≫ (αtilde.app p₂.base).hom p₂.fiber ≫
      eqToHom (congrArg (fun t => G₂.obj ⟨p₂.base, t⟩)
        (congrFun (NatTrans.congr_app hπ p₂.base) p₂.fiber)) =
    ((αtilde.app p₁.base).hom p₁.fiber ≫
      eqToHom (congrArg (fun t => G₂.obj ⟨p₁.base, t⟩)
        (congrFun (NatTrans.congr_app hπ p₁.base) p₁.fiber))) ≫ G₂.map f := by
  rcases p₂ with ⟨b₂, s₂⟩
  rcases f with ⟨fh, hfeq⟩
  dsimp at fh hfeq ⊢
  subst hfeq
  have hmap1 : (αtilde.app p₁.base).map p₁.fiber = p₁.fiber :=
    congrFun (NatTrans.congr_app hπ p₁.base) p₁.fiber
  have h0 : (G₁.map (⟨fh, rfl⟩ : p₁ ⟶ ⟨b₂, Fbar.map fh p₁.fiber⟩) ≫
      (αtilde.app b₂).hom (Fbar.map fh p₁.fiber)) ≫
      eqToHom (congrArg (fun t => G₂.obj ⟨b₂, t⟩)
        (congrFun (congrArg SmallFamHom.map (αtilde.naturality fh)) p₁.fiber)) =
      (αtilde.app p₁.base).hom p₁.fiber ≫
        G₂.map (⟨fh, rfl⟩ : (⟨p₁.base, (αtilde.app p₁.base).map p₁.fiber⟩ : GrothObj Fbar) ⟶
          ⟨b₂, Fbar.map fh ((αtilde.app p₁.base).map p₁.fiber)⟩) :=
    smallFamHom_eq_hom (αtilde.naturality fh) p₁.fiber
  have hmid_aux : ∀ (s0 : (Fbar.obj p₁.base).carrier) (hs0 : s0 = p₁.fiber),
      eqToHom (congrArg (fun t => G₂.obj ⟨p₁.base, t⟩) hs0) ≫
        G₂.map (⟨fh, rfl⟩ : p₁ ⟶ ⟨b₂, Fbar.map fh p₁.fiber⟩) =
      G₂.map (⟨fh, rfl⟩ : (⟨p₁.base, s0⟩ : GrothObj Fbar) ⟶ ⟨b₂, Fbar.map fh s0⟩) ≫
        eqToHom (congrArg (fun t => G₂.obj ⟨b₂, t⟩) (congrArg (Fbar.map fh) hs0)) := by
    intro s0 hs0; subst hs0; simp
  have hmid := hmid_aux _ hmap1
  have hgoal : ∀ {a b c d e : X} (u : a ⟶ b) (v : b ⟶ c) (w : a ⟶ d)
      (p₁ : c = d) (p₂ : c = e) (p₃ : d = e),
      (u ≫ v) ≫ eqToHom p₁ = w → u ≫ v ≫ eqToHom p₂ = w ≫ eqToHom p₃ := by
    intro a b c d e u v w p₁ p₂ p₃ h; subst p₁; subst p₂; simpa [Category.assoc] using h
  exact (hgoal _ _ _ _ _ _ h0).trans
    ((Category.assoc _ _ _).trans
      ((congrArg ((αtilde.app p₁.base).hom p₁.fiber ≫ ·) hmid.symm).trans
        (Category.assoc _ _ _).symm))

private def famNatToGroth {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} {G₁ G₂ : GrothObj Fbar ⥤ X}
    (αtilde : grothToFam G₁ ⟶ grothToFam G₂)
    (hπ : Functor.whiskerRight αtilde (projFam U X) = 𝟙 Fbar) :
    G₁ ⟶ G₂ where
  app p := (αtilde.app p.base).hom p.fiber ≫
    eqToHom (congrArg (fun t => G₂.obj ⟨p.base, t⟩)
      (congrFun (NatTrans.congr_app hπ p.base) p.fiber))
  naturality _ _ f := famNatToGroth_nat αtilde hπ f

private lemma famNatToGroth_grothNatToFam {C : Type u} [Category.{u} C] {U : Type u}
    {Fbar : C ⥤ SmallSetObj U} {X : Cat.{u, u}} {G₁ G₂ : GrothObj Fbar ⥤ X}
    (α : G₁ ⟶ G₂) :
    famNatToGroth (grothNatToFam α) rfl = α := by
  apply NatTrans.ext
  funext p
  change α.app ⟨p.base, p.fiber⟩ ≫ eqToHom rfl = α.app p
  simp

/-! ## Section 7: The fiber pseudo-codescent cone `(F₀, ψ)` -/

section MainConstruction

variable {D' D : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}}
variable (γ : D' ⟶ D)
variable (hcart : IsCartesianNatTrans γ)
variable (hfib : ∀ i : (SimplexCategory.Truncated 3)ᵒᵖ, IsDiscreteOpfibration (γ.app i).toFunctor)

private abbrev U0 (D' : (SimplexCategory.Truncated 3)ᵒᵖ ⥤ Cat.{u, u}) : Type u :=
  D'.obj obj0

private lemma fiberF0_map_id (x : D.obj obj0) :
    (fun s : { e : U0 D' // (γ.app obj0).toFunctor.obj e = x } =>
      (⟨liftObj (hfib obj0) s.1 (eqToHom s.2 ≫ 𝟙 x),
        liftObj_eq (hfib obj0) s.1 (eqToHom s.2 ≫ 𝟙 x)⟩ :
        { e : U0 D' // (γ.app obj0).toFunctor.obj e = x })) = id := by
  funext ⟨e, he⟩; apply Subtype.ext; dsimp; cases he; simpa using liftObj_id (hfib obj0) e

private lemma fiberF0_map_comp {x₁ x₂ x₃ : D.obj obj0} (f : x₁ ⟶ x₂) (g : x₂ ⟶ x₃) :
    (fun s : { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₁ } =>
      (⟨liftObj (hfib obj0) s.1 (eqToHom s.2 ≫ f ≫ g),
        liftObj_eq (hfib obj0) s.1 (eqToHom s.2 ≫ f ≫ g)⟩ :
        { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₃ })) =
    (fun s : { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₂ } =>
      (⟨liftObj (hfib obj0) s.1 (eqToHom s.2 ≫ g),
        liftObj_eq (hfib obj0) s.1 (eqToHom s.2 ≫ g)⟩ :
        { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₃ })) ∘
    (fun s : { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₁ } =>
      (⟨liftObj (hfib obj0) s.1 (eqToHom s.2 ≫ f),
        liftObj_eq (hfib obj0) s.1 (eqToHom s.2 ≫ f)⟩ :
        { e : U0 D' // (γ.app obj0).toFunctor.obj e = x₂ })) := by
  funext ⟨e, he⟩; apply Subtype.ext; dsimp
  rw [← Category.assoc]
  exact (liftObj_comp (hfib obj0) e (eqToHom he ≫ f) g).symm

private noncomputable def fiberF0 : D.obj obj0 ⥤ SmallSetObj (U0 D') where
  obj x := ⟨(fun e : U0 D' => (γ.app obj0).toFunctor.obj e = x : Set (U0 D'))⟩
  map f s := ⟨liftObj (hfib obj0) s.1 (eqToHom s.2 ≫ f),
    liftObj_eq (hfib obj0) s.1 (eqToHom s.2 ≫ f)⟩
  map_id := fiberF0_map_id γ hfib
  map_comp := fiberF0_map_comp γ hfib

private noncomputable def lift1 (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj y) : D'.obj obj1 :=
  (pullback_fiber_exists_unique hcart fd1.op y e he).choose

private lemma lift1_d1 (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj y) :
    (d1 D').obj (lift1 γ hcart y e he) = e :=
  (pullback_fiber_exists_unique hcart fd1.op y e he).choose_spec.1.1

private lemma lift1_γ (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj y) :
    (γ.app obj1).toFunctor.obj (lift1 γ hcart y e he) = y :=
  (pullback_fiber_exists_unique hcart fd1.op y e he).choose_spec.1.2

private lemma lift1_unique (y : D.obj obj1) (z : D'.obj obj1)
    (hy : (γ.app obj1).toFunctor.obj z = y) :
    z = lift1 γ hcart y ((d1 D').obj z)
      ((nat_d1_obj γ z).trans (congrArg (d1 D).obj hy)) :=
  (pullback_fiber_exists_unique hcart fd1.op y ((d1 D').obj z)
    ((nat_d1_obj γ z).trans (congrArg (d1 D).obj hy))).choose_spec.2 z ⟨rfl, hy⟩

private lemma lift1_eq_of_d1_γ (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj y) (z : D'.obj obj1)
    (hd1 : (d1 D').obj z = e) (hγ : (γ.app obj1).toFunctor.obj z = y) :
    lift1 γ hcart y e he = z :=
  ((pullback_fiber_exists_unique hcart fd1.op y e he).choose_spec.2 z ⟨hd1, hγ⟩).symm

private noncomputable def lift0 (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d0 D).obj y) : D'.obj obj1 :=
  (pullback_fiber_exists_unique hcart fd0.op y e he).choose

private lemma lift0_d0 (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d0 D).obj y) :
    (d0 D').obj (lift0 γ hcart y e he) = e :=
  (pullback_fiber_exists_unique hcart fd0.op y e he).choose_spec.1.1

private lemma lift0_γ (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d0 D).obj y) :
    (γ.app obj1).toFunctor.obj (lift0 γ hcart y e he) = y :=
  (pullback_fiber_exists_unique hcart fd0.op y e he).choose_spec.1.2

private lemma lift0_eq_of_d0_γ (y : D.obj obj1) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d0 D).obj y) (z : D'.obj obj1)
    (hd0 : (d0 D').obj z = e) (hγ : (γ.app obj1).toFunctor.obj z = y) :
    lift0 γ hcart y e he = z :=
  ((pullback_fiber_exists_unique hcart fd0.op y e he).choose_spec.2 z ⟨hd0, hγ⟩).symm

private noncomputable def psiApp (y : D.obj obj1) :
    (fiberF0 γ hfib).obj ((d1 D).obj y) ⟶ (fiberF0 γ hfib).obj ((d0 D).obj y) :=
  fun s => ⟨(d0 D').obj (lift1 γ hcart y s.1 s.2),
    (nat_d0_obj γ _).trans (congrArg (d0 D).obj (lift1_γ γ hcart y s.1 s.2))⟩

private noncomputable def psiInvApp (y : D.obj obj1) :
    (fiberF0 γ hfib).obj ((d0 D).obj y) ⟶ (fiberF0 γ hfib).obj ((d1 D).obj y) :=
  fun s => ⟨(d1 D').obj (lift0 γ hcart y s.1 s.2),
    (nat_d1_obj γ _).trans (congrArg (d1 D).obj (lift0_γ γ hcart y s.1 s.2))⟩

private lemma psi_hom_inv (y : D.obj obj1) :
    psiApp γ hcart hfib y ≫ psiInvApp γ hcart hfib y = 𝟙 _ := by
  funext ⟨e, he⟩; apply Subtype.ext
  exact (congrArg (d1 D').obj
    (lift0_eq_of_d0_γ γ hcart y _ _ (lift1 γ hcart y e he) rfl (lift1_γ γ hcart y e he))).trans
    (lift1_d1 γ hcart y e he)

private lemma psi_inv_hom (y : D.obj obj1) :
    psiInvApp γ hcart hfib y ≫ psiApp γ hcart hfib y = 𝟙 _ := by
  funext ⟨e, he⟩; apply Subtype.ext
  exact (congrArg (d0 D').obj
    (lift1_eq_of_d1_γ γ hcart y _ _ (lift0 γ hcart y e he) rfl (lift0_γ γ hcart y e he))).trans
    (lift0_d0 γ hcart y e he)

private lemma psi_lift_step {y₁ y₂ : D.obj obj1} (v : y₁ ⟶ y₂) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj y₁) :
    let z := lift1 γ hcart y₁ e he
    let hγz := lift1_γ γ hcart y₁ e he
    let z' := liftObj (hfib obj1) z (eqToHom hγz ≫ v)
    let g := liftHom (hfib obj1) z (eqToHom hγz ≫ v)
    ((d1 D').obj z' = liftObj (hfib obj0) e (eqToHom he ≫ (d1 D).map v)) ∧
    ((d0 D').obj z' = liftObj (hfib obj0) ((d0 D').obj z)
      (eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v)) ∧
    (∃ hd1 : (d1 D').obj z' = liftObj (hfib obj0) e (eqToHom he ≫ (d1 D).map v),
      eqToHom (lift1_d1 γ hcart y₁ e he).symm ≫ (d1 D').map g ≫ eqToHom hd1 =
        liftHom (hfib obj0) e (eqToHom he ≫ (d1 D).map v)) ∧
    (∃ hd0 : (d0 D').obj z' = liftObj (hfib obj0) ((d0 D').obj z)
      (eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v),
      (d0 D').map g ≫ eqToHom hd0 =
        liftHom (hfib obj0) ((d0 D').obj z)
          (eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v)) := by
  intro z hγz z' g
  have hγz' : (γ.app obj1).toFunctor.obj z' = y₂ := liftObj_eq (hfib obj1) z (eqToHom hγz ≫ v)
  have hmapg : (γ.app obj1).toFunctor.map g ≫ eqToHom hγz' = eqToHom hγz ≫ v :=
    liftHom_map (hfib obj1) z (eqToHom hγz ≫ v)
  have hd1z : (d1 D').obj z = e := lift1_d1 γ hcart y₁ e he
  have hm1 : (γ.app obj0).toFunctor.map (eqToHom hd1z.symm ≫ (d1 D').map g) ≫
      eqToHom ((nat_d1_obj γ z').trans (congrArg (d1 D).obj hγz')) =
      eqToHom he ≫ (d1 D).map v := by
    have hstep1 : eqToHom (nat_d1_obj γ z').symm ≫
        eqToHom ((nat_d1_obj γ z').trans (congrArg (d1 D).obj hγz')) =
        (d1 D).map (eqToHom hγz') := by rw [eqToHom_map, eqToHom_trans]
    rw [Functor.map_comp, nat_d1_map γ g, Category.assoc, Category.assoc, Category.assoc,
      hstep1, ← (d1 D).map_comp, hmapg, (d1 D).map_comp,
      ← Category.assoc, ← Category.assoc, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
  have hm0 : (γ.app obj0).toFunctor.map ((d0 D').map g) ≫
      eqToHom ((nat_d0_obj γ z').trans (congrArg (d0 D).obj hγz')) =
      eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v := by
    have hstep0 : eqToHom (nat_d0_obj γ z').symm ≫
        eqToHom ((nat_d0_obj γ z').trans (congrArg (d0 D).obj hγz')) =
        (d0 D).map (eqToHom hγz') := by rw [eqToHom_map, eqToHom_trans]
    rw [nat_d0_map γ g, Category.assoc, Category.assoc, hstep0,
      ← (d0 D).map_comp, hmapg, (d0 D).map_comp, ← Category.assoc, eqToHom_map, eqToHom_trans]
  have hd1_obj := liftObj_eq_of_hom (hfib obj0) (eqToHom hd1z.symm ≫ (d1 D').map g) _ _ hm1
  have hd0_obj := liftObj_eq_of_hom (hfib obj0) ((d0 D').map g) _ _ hm0
  refine ⟨hd1_obj, hd0_obj,
    ⟨hd1_obj, by simpa [Category.assoc] using
      liftHom_eq_of_hom (hfib obj0) (eqToHom hd1z.symm ≫ (d1 D').map g) _ _ hm1⟩,
    ⟨hd0_obj, liftHom_eq_of_hom (hfib obj0) ((d0 D').map g) _ _ hm0⟩⟩

private lemma psi_naturality {y₁ y₂ : D.obj obj1} (v : y₁ ⟶ y₂) :
    (fiberF0 γ hfib).map ((d1 D).map v) ≫ psiApp γ hcart hfib y₂ =
      psiApp γ hcart hfib y₁ ≫ (fiberF0 γ hfib).map ((d0 D).map v) := by
  funext ⟨e, he⟩; apply Subtype.ext
  obtain ⟨hd1, hd0, _, _⟩ := psi_lift_step γ hcart hfib v e he
  have hγz' := liftObj_eq (hfib obj1) (lift1 γ hcart y₁ e he)
    (eqToHom (lift1_γ γ hcart y₁ e he) ≫ v)
  exact (congrArg (d0 D').obj (lift1_eq_of_d1_γ γ hcart y₂ _ _ _ hd1 hγz')).trans hd0

private lemma psiInv_naturality {y₁ y₂ : D.obj obj1} (v : y₁ ⟶ y₂) :
    (fiberF0 γ hfib).map ((d0 D).map v) ≫ psiInvApp γ hcart hfib y₂ =
      psiInvApp γ hcart hfib y₁ ≫ (fiberF0 γ hfib).map ((d1 D).map v) := by
  have h := psi_naturality γ hcart hfib v
  calc (fiberF0 γ hfib).map ((d0 D).map v) ≫ psiInvApp γ hcart hfib y₂
      = (psiInvApp γ hcart hfib y₁ ≫ psiApp γ hcart hfib y₁) ≫
        (fiberF0 γ hfib).map ((d0 D).map v) ≫ psiInvApp γ hcart hfib y₂ := by
          rw [psi_inv_hom, Category.id_comp]
    _ = psiInvApp γ hcart hfib y₁ ≫
        (psiApp γ hcart hfib y₁ ≫ (fiberF0 γ hfib).map ((d0 D).map v)) ≫
        psiInvApp γ hcart hfib y₂ := by simp only [Category.assoc]
    _ = psiInvApp γ hcart hfib y₁ ≫
        ((fiberF0 γ hfib).map ((d1 D).map v) ≫ psiApp γ hcart hfib y₂) ≫
        psiInvApp γ hcart hfib y₂ := by rw [← h]
    _ = psiInvApp γ hcart hfib y₁ ≫ (fiberF0 γ hfib).map ((d1 D).map v) := by
          rw [Category.assoc, psi_hom_inv, Category.comp_id]

private noncomputable def psiHom : d1 D ⋙ fiberF0 γ hfib ⟶ d0 D ⋙ fiberF0 γ hfib where
  app := psiApp γ hcart hfib
  naturality _ _ v := psi_naturality γ hcart hfib v

private noncomputable def psiInv : d0 D ⋙ fiberF0 γ hfib ⟶ d1 D ⋙ fiberF0 γ hfib where
  app := psiInvApp γ hcart hfib
  naturality _ _ v := psiInv_naturality γ hcart hfib v

private lemma psi_hom_inv_id : psiHom γ hcart hfib ≫ psiInv γ hcart hfib = 𝟙 _ := by
  apply NatTrans.ext; funext y; exact psi_hom_inv γ hcart hfib y

private lemma psi_inv_hom_id : psiInv γ hcart hfib ≫ psiHom γ hcart hfib = 𝟙 _ := by
  apply NatTrans.ext; funext y; exact psi_inv_hom γ hcart hfib y

private noncomputable def psiIso : d1 D ⋙ fiberF0 γ hfib ≅ d0 D ⋙ fiberF0 γ hfib where
  hom := psiHom γ hcart hfib
  inv := psiInv γ hcart hfib
  hom_inv_id := psi_hom_inv_id γ hcart hfib
  inv_hom_id := psi_inv_hom_id γ hcart hfib

private lemma coneF_unit (x : D.obj obj0)
    (h : (d1 D).obj ((s0 D).obj x) = (d0 D).obj ((s0 D).obj x)) :
    (psiIso γ hcart hfib).hom.app ((s0 D).obj x) =
      eqToHom (congrArg (fiberF0 γ hfib).obj h) := by
  funext ⟨e, he⟩; apply Subtype.ext
  rw [smallSetObj_eqToHom]
  change (d0 D').obj (lift1 γ hcart ((s0 D).obj x) e he) = e
  have hγs : (γ.app obj1).toFunctor.obj ((s0 D').obj e) = (s0 D).obj x :=
    (nat_s0_obj γ e).trans (congrArg (s0 D).obj (he.trans (d1_s0_obj D x)))
  rw [lift1_eq_of_d1_γ γ hcart ((s0 D).obj x) e he ((s0 D').obj e) (d1_s0_obj D' e) hγs,
    d0_s0_obj]

include hcart in
private lemma cocycle_lift2 (w : D.obj obj2) (e : U0 D')
    (he : (γ.app obj0).toFunctor.obj e = (d1 D).obj ((d21 D).obj w)) :
    ∃ t : D'.obj obj2, (d1 D').obj ((d21 D').obj t) = e ∧
      (γ.app obj2).toFunctor.obj t = w := by
  have hcomp_d : (D.map (fd1 ≫ fd21).op).toFunctor.obj w = (d1 D).obj ((d21 D).obj w) := by
    have hm : (D.map (fd1 ≫ fd21).op).toFunctor = d21 D ⋙ d1 D := by
      rw [op_comp, D.map_comp]; rfl
    exact Functor.congr_obj hm w
  obtain ⟨t, ⟨ht1, htγ⟩, _⟩ :=
    pullback_fiber_exists_unique hcart (fd1 ≫ fd21).op w e (he.trans hcomp_d.symm)
  have htd1 : (d1 D').obj ((d21 D').obj t) = e := by
    have hm : (D'.map (fd1 ≫ fd21).op).toFunctor = d21 D' ⋙ d1 D' := by
      rw [op_comp, D'.map_comp]; rfl
    exact (Functor.congr_obj hm t).symm.trans ht1
  exact ⟨t, htd1, htγ⟩

private lemma coneF_cocycle (w : D.obj obj2)
    (h₁ : (d1 D).obj ((d21 D).obj w) = (d1 D).obj ((d22 D).obj w))
    (h₂ : (d0 D).obj ((d22 D).obj w) = (d1 D).obj ((d20 D).obj w))
    (h₃ : (d0 D).obj ((d20 D).obj w) = (d0 D).obj ((d21 D).obj w)) :
    (psiIso γ hcart hfib).hom.app ((d21 D).obj w) =
      eqToHom (congrArg (fiberF0 γ hfib).obj h₁) ≫
      (psiIso γ hcart hfib).hom.app ((d22 D).obj w) ≫
      eqToHom (congrArg (fiberF0 γ hfib).obj h₂) ≫
      (psiIso γ hcart hfib).hom.app ((d20 D).obj w) ≫
      eqToHom (congrArg (fiberF0 γ hfib).obj h₃) := by
  funext ⟨e, he⟩; apply Subtype.ext
  obtain ⟨t, htd1, htγ⟩ := cocycle_lift2 γ hcart w e he
  have hγ21 : (γ.app obj1).toFunctor.obj ((d21 D').obj t) = (d21 D).obj w :=
    (nat_d21_obj γ t).trans (congrArg (d21 D).obj htγ)
  have hγ22 : (γ.app obj1).toFunctor.obj ((d22 D').obj t) = (d22 D).obj w :=
    (nat_d22_obj γ t).trans (congrArg (d22 D).obj htγ)
  have hγ20 : (γ.app obj1).toFunctor.obj ((d20 D').obj t) = (d20 D).obj w :=
    (nat_d20_obj γ t).trans (congrArg (d20 D).obj htγ)
  have hz1 : lift1 γ hcart ((d21 D).obj w) e he = (d21 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ htd1 hγ21
  have hz2 : lift1 γ hcart ((d22 D).obj w) e (he.trans h₁) = (d22 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ ((d1_d22_obj D' t).trans htd1) hγ22
  let s2 := (eqToHom (congrArg (fiberF0 γ hfib).obj h₂) : _ ⟶ _)
      (psiApp γ hcart hfib ((d22 D).obj w)
        ((eqToHom (congrArg (fiberF0 γ hfib).obj h₁) : _ ⟶ _) ⟨e, he⟩))
  have hs2 : s2.1 = (d0 D').obj ((d22 D').obj t) := by
    dsimp only [s2]
    rw [smallSetObj_eqToHom, smallSetObj_eqToHom]
    change (d0 D').obj (lift1 γ hcart ((d22 D).obj w) e (he.trans h₁)) = _
    rw [hz2]
  have hz0 : lift1 γ hcart ((d20 D).obj w) s2.1 s2.2 = (d20 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ ((d0_d22_obj D' t).symm.trans hs2.symm) hγ20
  change (d0 D').obj (lift1 γ hcart ((d21 D).obj w) e he) =
    ((eqToHom (congrArg (fiberF0 γ hfib).obj h₃) : _ ⟶ _)
      (psiApp γ hcart hfib ((d20 D).obj w) s2)).1
  rw [smallSetObj_eqToHom]
  change (d0 D').obj (lift1 γ hcart ((d21 D).obj w) e he) =
    (d0 D').obj (lift1 γ hcart ((d20 D).obj w) s2.1 s2.2)
  rw [hz1, hz0]
  exact d0_d21_obj D' t

private noncomputable def coneF : PsCodescentCone D (SmallSetCat (U0 D')) where
  q := fiberF0 γ hfib
  θ := psiIso γ hcart hfib
  unit := coneF_unit γ hcart hfib
  cocycle := coneF_cocycle γ hcart hfib

/-! ## Section 8: Lifting a `D'`-cone to `SmallFamCat (U0 D') X` -/

private noncomputable def liftConeQObj {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    (x : D.obj obj0) : SmallFamObj (U0 D') X :=
  ⟨((fiberF0 γ hfib).obj x).carrier, fun s => d'.q.obj s.1⟩

private noncomputable def liftConeQMap {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    {x₁ x₂ : D.obj obj0} (f : x₁ ⟶ x₂) :
    liftConeQObj γ hfib d' x₁ ⟶ liftConeQObj γ hfib d' x₂ :=
  ⟨(fiberF0 γ hfib).map f, fun s => d'.q.map (liftHom (hfib obj0) s.1 (eqToHom s.2 ≫ f))⟩

private lemma liftConeQ_map_id {X : Cat.{u, u}} (d' : PsCodescentCone D' X) (x : D.obj obj0) :
    liftConeQMap γ hfib d' (𝟙 x) = 𝟙 (liftConeQObj γ hfib d' x) := by
  apply smallFamHom_ext ((fiberF0 γ hfib).map_id x)
  intro ⟨e, he⟩
  change (γ.app obj0).toFunctor.obj e = x at he
  cases he
  change d'.q.map (liftHom (hfib obj0) e (eqToHom rfl ≫ 𝟙 _)) ≫ eqToHom _ = 𝟙 (d'.q.obj e)
  have h : ∀ (f : (γ.app obj0).toFunctor.obj e ⟶ (γ.app obj0).toFunctor.obj e)
      (hf : f = 𝟙 _) (hl : d'.q.obj (liftObj (hfib obj0) e f) = d'.q.obj e),
      d'.q.map (liftHom (hfib obj0) e f) ≫ eqToHom hl = 𝟙 (d'.q.obj e) := by
    intro f hf hl; subst hf; rw [liftHom_id, eqToHom_map, eqToHom_trans, eqToHom_refl]
  exact h _ (by simp) _

private lemma liftConeQ_map_comp {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    {x₁ x₂ x₃ : D.obj obj0} (f : x₁ ⟶ x₂) (g : x₂ ⟶ x₃) :
    liftConeQMap γ hfib d' (f ≫ g) = liftConeQMap γ hfib d' f ≫ liftConeQMap γ hfib d' g := by
  apply smallFamHom_ext ((fiberF0 γ hfib).map_comp f g)
  intro ⟨e, he⟩
  change (γ.app obj0).toFunctor.obj e = x₁ at he
  change d'.q.map (liftHom (hfib obj0) e (eqToHom he ≫ f ≫ g)) ≫ eqToHom _ =
    d'.q.map (liftHom (hfib obj0) e (eqToHom he ≫ f)) ≫
    d'.q.map (liftHom (hfib obj0) (liftObj (hfib obj0) e (eqToHom he ≫ f))
      (eqToHom (liftObj_eq (hfib obj0) e (eqToHom he ≫ f)) ≫ g))
  have h : ∀ (fg : (γ.app obj0).toFunctor.obj e ⟶ x₃)
      (hfg : fg = (eqToHom he ≫ f) ≫ g)
      (hl : d'.q.obj (liftObj (hfib obj0) e fg) =
        d'.q.obj (liftObj (hfib obj0) (liftObj (hfib obj0) e (eqToHom he ≫ f))
          (eqToHom (liftObj_eq (hfib obj0) e (eqToHom he ≫ f)) ≫ g))),
      d'.q.map (liftHom (hfib obj0) e fg) ≫ eqToHom hl =
      d'.q.map (liftHom (hfib obj0) e (eqToHom he ≫ f)) ≫
      d'.q.map (liftHom (hfib obj0) (liftObj (hfib obj0) e (eqToHom he ≫ f))
        (eqToHom (liftObj_eq (hfib obj0) e (eqToHom he ≫ f)) ≫ g)) := by
    intro fg hfg hl; subst hfg
    rw [← liftHom_comp (hfib obj0) e (eqToHom he ≫ f) g, d'.q.map_comp, d'.q.map_comp,
      Category.assoc, Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h _ (Category.assoc (eqToHom he) f g).symm _

private noncomputable def liftConeQ {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    D.obj obj0 ⥤ SmallFamObj (U0 D') X where
  obj := liftConeQObj γ hfib d'
  map := liftConeQMap γ hfib d'
  map_id := liftConeQ_map_id γ hfib d'
  map_comp := liftConeQ_map_comp γ hfib d'

private noncomputable def liftConeThetaApp {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    (y : D.obj obj1) :
    (liftConeQ γ hfib d').obj ((d1 D).obj y) ⟶ (liftConeQ γ hfib d').obj ((d0 D).obj y) where
  map := psiApp γ hcart hfib y
  hom s := d'.q.map (eqToHom (lift1_d1 γ hcart y s.1 s.2).symm) ≫
    d'.θ.hom.app (lift1 γ hcart y s.1 s.2)

private noncomputable def liftConeThetaInvApp {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    (y : D.obj obj1) :
    (liftConeQ γ hfib d').obj ((d0 D).obj y) ⟶ (liftConeQ γ hfib d').obj ((d1 D).obj y) where
  map := psiInvApp γ hcart hfib y
  hom s := d'.q.map (eqToHom (lift0_d0 γ hcart y s.1 s.2).symm) ≫
    d'.θ.inv.app (lift0 γ hcart y s.1 s.2)

private lemma liftConeTheta_hom_inv {X : Cat.{u, u}} (d' : PsCodescentCone D' X) (y : D.obj obj1) :
    liftConeThetaApp γ hcart hfib d' y ≫ liftConeThetaInvApp γ hcart hfib d' y = 𝟙 _ := by
  apply smallFamHom_ext (psi_hom_inv γ hcart hfib y)
  intro ⟨e, he⟩
  change (γ.app obj0).toFunctor.obj e = (d1 D).obj y at he
  set z := lift1 γ hcart y e he
  have h0e : (γ.app obj0).toFunctor.obj ((d0 D').obj z) = (d0 D).obj y :=
    (nat_d0_obj γ z).trans (congrArg (d0 D).obj (lift1_γ γ hcart y e he))
  have hz : lift0 γ hcart y ((d0 D').obj z) h0e = z :=
    lift0_eq_of_d0_γ γ hcart y _ h0e z rfl (lift1_γ γ hcart y e he)
  change ((d'.q.map (eqToHom (lift1_d1 γ hcart y e he).symm) ≫ d'.θ.hom.app z) ≫
    (d'.q.map (eqToHom (lift0_d0 γ hcart y ((d0 D').obj z) h0e).symm) ≫
      d'.θ.inv.app (lift0 γ hcart y ((d0 D').obj z) h0e))) ≫ eqToHom _ = 𝟙 (d'.q.obj e)
  have hinv : ∀ (z0 : D'.obj obj1) (hz0 : z0 = z) (hd0 : (d0 D').obj z0 = (d0 D').obj z)
      (hd1 : (d1 D').obj z0 = e),
      d'.q.map (eqToHom hd0.symm) ≫ d'.θ.inv.app z0 ≫ eqToHom (congrArg d'.q.obj hd1) =
      d'.θ.inv.app z ≫ eqToHom (congrArg d'.q.obj (lift1_d1 γ hcart y e he)) := by
    intro z0 hz0 hd0 hd1; subst hz0; simp
  rw [Category.assoc, Category.assoc, Category.assoc,
    hinv _ hz (lift0_d0 γ hcart y ((d0 D').obj z) h0e) (by rw [hz]; exact lift1_d1 γ hcart y e he),
    ← Category.assoc (d'.θ.hom.app z), Iso.hom_inv_id_app, Category.id_comp, eqToHom_map,
    eqToHom_trans, eqToHom_refl]

private lemma liftConeTheta_inv_hom {X : Cat.{u, u}} (d' : PsCodescentCone D' X) (y : D.obj obj1) :
    liftConeThetaInvApp γ hcart hfib d' y ≫ liftConeThetaApp γ hcart hfib d' y = 𝟙 _ := by
  apply smallFamHom_ext (psi_inv_hom γ hcart hfib y)
  intro ⟨e, he⟩
  change (γ.app obj0).toFunctor.obj e = (d0 D).obj y at he
  set z := lift0 γ hcart y e he
  have h1e : (γ.app obj0).toFunctor.obj ((d1 D').obj z) = (d1 D).obj y :=
    (nat_d1_obj γ z).trans (congrArg (d1 D).obj (lift0_γ γ hcart y e he))
  have hz : lift1 γ hcart y ((d1 D').obj z) h1e = z :=
    lift1_eq_of_d1_γ γ hcart y _ h1e z rfl (lift0_γ γ hcart y e he)
  change ((d'.q.map (eqToHom (lift0_d0 γ hcart y e he).symm) ≫ d'.θ.inv.app z) ≫
    (d'.q.map (eqToHom (lift1_d1 γ hcart y ((d1 D').obj z) h1e).symm) ≫
      d'.θ.hom.app (lift1 γ hcart y ((d1 D').obj z) h1e))) ≫ eqToHom _ = 𝟙 (d'.q.obj e)
  have hhom : ∀ (z1 : D'.obj obj1) (hz1 : z1 = z) (hd1 : (d1 D').obj z1 = (d1 D').obj z)
      (hd0 : (d0 D').obj z1 = e),
      d'.q.map (eqToHom hd1.symm) ≫ d'.θ.hom.app z1 ≫ eqToHom (congrArg d'.q.obj hd0) =
      d'.θ.hom.app z ≫ eqToHom (congrArg d'.q.obj (lift0_d0 γ hcart y e he)) := by
    intro z1 hz1 hd1 hd0; subst hz1; simp
  rw [Category.assoc, Category.assoc, Category.assoc,
    hhom _ hz (lift1_d1 γ hcart y ((d1 D').obj z) h1e) (by rw [hz]; exact lift0_d0 γ hcart y e he),
    ← Category.assoc (d'.θ.inv.app z), Iso.inv_hom_id_app, Category.id_comp, eqToHom_map,
    eqToHom_trans, eqToHom_refl]

private lemma liftConeTheta_nat {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    {y₁ y₂ : D.obj obj1} (v : y₁ ⟶ y₂) :
    (liftConeQ γ hfib d').map ((d1 D).map v) ≫ liftConeThetaApp γ hcart hfib d' y₂ =
      liftConeThetaApp γ hcart hfib d' y₁ ≫ (liftConeQ γ hfib d').map ((d0 D).map v) := by
  apply smallFamHom_ext (psi_naturality γ hcart hfib v)
  intro ⟨e, he⟩
  change (γ.app obj0).toFunctor.obj e = (d1 D).obj y₁ at he
  set z := lift1 γ hcart y₁ e he
  have hγz := lift1_γ γ hcart y₁ e he
  set z' := liftObj (hfib obj1) z (eqToHom hγz ≫ v)
  set g := liftHom (hfib obj1) z (eqToHom hγz ≫ v)
  obtain ⟨_, _, ⟨hd1, hd1_hom⟩, ⟨hd0, hd0_hom⟩⟩ := psi_lift_step γ hcart hfib v e he
  have hγz' : (γ.app obj1).toFunctor.obj z' = y₂ := liftObj_eq (hfib obj1) z (eqToHom hγz ≫ v)
  set e1 := liftObj (hfib obj0) e (eqToHom he ≫ (d1 D).map v)
  have he1 : (γ.app obj0).toFunctor.obj e1 = (d1 D).obj y₂ :=
    liftObj_eq (hfib obj0) e (eqToHom he ≫ (d1 D).map v)
  have hz' : lift1 γ hcart y₂ e1 he1 = z' := lift1_eq_of_d1_γ γ hcart y₂ e1 he1 z' hd1 hγz'
  have hθ_nat := d'.θ.hom.naturality g
  dsimp at hθ_nat
  change (d'.q.map (liftHom (hfib obj0) e (eqToHom he ≫ (d1 D).map v)) ≫
      (d'.q.map (eqToHom (lift1_d1 γ hcart y₂ e1 he1).symm) ≫
        d'.θ.hom.app (lift1 γ hcart y₂ e1 he1))) ≫ eqToHom _ =
    (d'.q.map (eqToHom (lift1_d1 γ hcart y₁ e he).symm) ≫ d'.θ.hom.app z) ≫
      d'.q.map (liftHom (hfib obj0) ((d0 D').obj z)
        (eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v))
  have hstep : ∀ (z2 : D'.obj obj1) (hz2 : z2 = z') (h_d1 : (d1 D').obj z2 = e1)
      (h_d0 : (d0 D').obj z2 = liftObj (hfib obj0) ((d0 D').obj z)
        (eqToHom ((nat_d0_obj γ z).trans (congrArg (d0 D).obj hγz)) ≫ (d0 D).map v)),
      d'.q.map (eqToHom hd1) ≫ d'.q.map (eqToHom h_d1.symm) ≫ d'.θ.hom.app z2 ≫
        eqToHom (congrArg d'.q.obj h_d0) =
      d'.θ.hom.app z' ≫ d'.q.map (eqToHom hd0) := by
    intro z2 hz2 h_d1 h_d0; subst hz2; simp [eqToHom_map]
  rw [← hd1_hom, ← hd0_hom, d'.q.map_comp, d'.q.map_comp, d'.q.map_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    hstep _ hz' (lift1_d1 γ hcart y₂ e1 he1) (by rw [hz']; exact hd0),
    ← Category.assoc (d'.q.map ((d1 D').map g)), hθ_nat]
  simp only [Category.assoc]; rfl

private lemma liftConeThetaInv_nat {X : Cat.{u, u}} (d' : PsCodescentCone D' X)
    {y₁ y₂ : D.obj obj1} (v : y₁ ⟶ y₂) :
    (liftConeQ γ hfib d').map ((d0 D).map v) ≫ liftConeThetaInvApp γ hcart hfib d' y₂ =
      liftConeThetaInvApp γ hcart hfib d' y₁ ≫ (liftConeQ γ hfib d').map ((d1 D).map v) := by
  have h := liftConeTheta_nat γ hcart hfib d' v
  calc (liftConeQ γ hfib d').map ((d0 D).map v) ≫ liftConeThetaInvApp γ hcart hfib d' y₂
      = (liftConeThetaInvApp γ hcart hfib d' y₁ ≫ liftConeThetaApp γ hcart hfib d' y₁) ≫
        (liftConeQ γ hfib d').map ((d0 D).map v) ≫ liftConeThetaInvApp γ hcart hfib d' y₂ := by
          rw [liftConeTheta_inv_hom, Category.id_comp]
    _ = liftConeThetaInvApp γ hcart hfib d' y₁ ≫
        (liftConeThetaApp γ hcart hfib d' y₁ ≫ (liftConeQ γ hfib d').map ((d0 D).map v)) ≫
        liftConeThetaInvApp γ hcart hfib d' y₂ := by simp only [Category.assoc]
    _ = liftConeThetaInvApp γ hcart hfib d' y₁ ≫
        ((liftConeQ γ hfib d').map ((d1 D).map v) ≫ liftConeThetaApp γ hcart hfib d' y₂) ≫
        liftConeThetaInvApp γ hcart hfib d' y₂ := by rw [← h]
    _ = liftConeThetaInvApp γ hcart hfib d' y₁ ≫ (liftConeQ γ hfib d').map ((d1 D).map v) := by
          rw [Category.assoc, liftConeTheta_hom_inv, Category.comp_id]

private noncomputable def liftConeThetaHom {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    d1 D ⋙ liftConeQ γ hfib d' ⟶ d0 D ⋙ liftConeQ γ hfib d' where
  app := liftConeThetaApp γ hcart hfib d'
  naturality _ _ v := liftConeTheta_nat γ hcart hfib d' v

private noncomputable def liftConeThetaInv {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    d0 D ⋙ liftConeQ γ hfib d' ⟶ d1 D ⋙ liftConeQ γ hfib d' where
  app := liftConeThetaInvApp γ hcart hfib d'
  naturality _ _ v := liftConeThetaInv_nat γ hcart hfib d' v

private lemma liftConeTheta_hom_inv_id {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    liftConeThetaHom γ hcart hfib d' ≫ liftConeThetaInv γ hcart hfib d' = 𝟙 _ := by
  apply NatTrans.ext; funext y; exact liftConeTheta_hom_inv γ hcart hfib d' y

private lemma liftConeTheta_inv_hom_id {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    liftConeThetaInv γ hcart hfib d' ≫ liftConeThetaHom γ hcart hfib d' = 𝟙 _ := by
  apply NatTrans.ext; funext y; exact liftConeTheta_inv_hom γ hcart hfib d' y

private noncomputable def liftConeTheta {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    d1 D ⋙ liftConeQ γ hfib d' ≅ d0 D ⋙ liftConeQ γ hfib d' where
  hom := liftConeThetaHom γ hcart hfib d'
  inv := liftConeThetaInv γ hcart hfib d'
  hom_inv_id := liftConeTheta_hom_inv_id γ hcart hfib d'
  inv_hom_id := liftConeTheta_inv_hom_id γ hcart hfib d'

private lemma liftCone_unit {X : Cat.{u, u}} (d' : PsCodescentCone D' X) (x : D.obj obj0)
    (h : (d1 D).obj ((s0 D).obj x) = (d0 D).obj ((s0 D).obj x)) :
    (liftConeTheta γ hcart hfib d').hom.app ((s0 D).obj x) =
      eqToHom (congrArg (liftConeQ γ hfib d').obj h) := by
  have hmap : ((liftConeTheta γ hcart hfib d').hom.app ((s0 D).obj x)).map =
      (eqToHom (congrArg (liftConeQ γ hfib d').obj h)).map := by
    funext ⟨e, he⟩; apply Subtype.ext
    rw [smallFamObj_eqToHom_map]
    change (d0 D').obj (lift1 γ hcart ((s0 D).obj x) e he) = e
    have hγs : (γ.app obj1).toFunctor.obj ((s0 D').obj e) = (s0 D).obj x :=
      (nat_s0_obj γ e).trans (congrArg (s0 D).obj (he.trans (d1_s0_obj D x)))
    exact (congrArg (d0 D').obj
      (lift1_eq_of_d1_γ γ hcart ((s0 D).obj x) e he ((s0 D').obj e) (d1_s0_obj D' e) hγs)).trans
      (d0_s0_obj D' e)
  apply smallFamHom_ext hmap
  intro ⟨e, he⟩
  have hγs : (γ.app obj1).toFunctor.obj ((s0 D').obj e) = (s0 D).obj x :=
    (nat_s0_obj γ e).trans (congrArg (s0 D).obj (he.trans (d1_s0_obj D x)))
  have hz : lift1 γ hcart ((s0 D).obj x) e he = (s0 D').obj e :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ (d1_s0_obj D' e) hγs
  have he' : e = ((eqToHom (congrArg (liftConeQ γ hfib d').obj h) : _ ⟶ _).map ⟨e, he⟩).1 := by
    rw [smallFamObj_eqToHom_map]
  rw [smallFamObj_eqToHom_hom (congrArg (liftConeQ γ hfib d').obj h) ⟨e, he⟩
    (congrArg d'.q.obj he')]
  change (d'.q.map (eqToHom (lift1_d1 γ hcart ((s0 D).obj x) e he).symm) ≫
      d'.θ.hom.app (lift1 γ hcart ((s0 D).obj x) e he)) ≫ eqToHom _ =
    eqToHom (congrArg d'.q.obj he')
  have hstep : ∀ (z : D'.obj obj1) (hz' : z = (s0 D').obj e) (hd1 : (d1 D').obj z = e)
      (e' : U0 D') (heq' : e = e') (hfin : d'.q.obj ((d0 D').obj z) = d'.q.obj e'),
      (d'.q.map (eqToHom hd1.symm) ≫ d'.θ.hom.app z) ≫ eqToHom hfin =
        eqToHom (congrArg d'.q.obj heq') := by
    intro z hz' hd1 e' heq' hfin; subst hz'; subst heq'
    rw [d'.unit e ((d1_s0_obj D' e).trans (d0_s0_obj D' e).symm), eqToHom_map,
      Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl]
  exact hstep _ hz (lift1_d1 γ hcart ((s0 D).obj x) e he) _ he' _

private lemma liftCone_cocycle {X : Cat.{u, u}} (d' : PsCodescentCone D' X) (w : D.obj obj2)
    (h₁ : (d1 D).obj ((d21 D).obj w) = (d1 D).obj ((d22 D).obj w))
    (h₂ : (d0 D).obj ((d22 D).obj w) = (d1 D).obj ((d20 D).obj w))
    (h₃ : (d0 D).obj ((d20 D).obj w) = (d0 D).obj ((d21 D).obj w)) :
    (liftConeTheta γ hcart hfib d').hom.app ((d21 D).obj w) =
      eqToHom (congrArg (liftConeQ γ hfib d').obj h₁) ≫
      (liftConeTheta γ hcart hfib d').hom.app ((d22 D).obj w) ≫
      eqToHom (congrArg (liftConeQ γ hfib d').obj h₂) ≫
      (liftConeTheta γ hcart hfib d').hom.app ((d20 D).obj w) ≫
      eqToHom (congrArg (liftConeQ γ hfib d').obj h₃) := by
  have hmap : ((liftConeTheta γ hcart hfib d').hom.app ((d21 D).obj w)).map =
      (eqToHom (congrArg (liftConeQ γ hfib d').obj h₁) ≫
        (liftConeTheta γ hcart hfib d').hom.app ((d22 D).obj w) ≫
        eqToHom (congrArg (liftConeQ γ hfib d').obj h₂) ≫
        (liftConeTheta γ hcart hfib d').hom.app ((d20 D).obj w) ≫
        eqToHom (congrArg (liftConeQ γ hfib d').obj h₃)).map := by
    have h := coneF_cocycle γ hcart hfib w h₁ h₂ h₃
    simp only [smallFam_comp_map, smallFamObj_eqToHom_map_eq]
    exact h
  apply smallFamHom_ext hmap
  intro ⟨e, he⟩
  obtain ⟨t, htd1, htγ⟩ := cocycle_lift2 γ hcart w e he
  have hγ21 : (γ.app obj1).toFunctor.obj ((d21 D').obj t) = (d21 D).obj w :=
    (nat_d21_obj γ t).trans (congrArg (d21 D).obj htγ)
  have hγ22 : (γ.app obj1).toFunctor.obj ((d22 D').obj t) = (d22 D).obj w :=
    (nat_d22_obj γ t).trans (congrArg (d22 D).obj htγ)
  have hγ20 : (γ.app obj1).toFunctor.obj ((d20 D').obj t) = (d20 D).obj w :=
    (nat_d20_obj γ t).trans (congrArg (d20 D).obj htγ)
  have hz1 : lift1 γ hcart ((d21 D).obj w) e he = (d21 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ htd1 hγ21
  let s1 := (eqToHom (congrArg (liftConeQ γ hfib d').obj h₁) : _ ⟶ _).map ⟨e, he⟩
  have hs1 : s1.1 = e := by dsimp only [s1]; rw [smallFamObj_eqToHom_map]
  have hz2 : lift1 γ hcart ((d22 D).obj w) s1.1 s1.2 = (d22 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ ((d1_d22_obj D' t).trans (htd1.trans hs1.symm)) hγ22
  let s2 := (eqToHom (congrArg (liftConeQ γ hfib d').obj h₂) : _ ⟶ _).map
      (psiApp γ hcart hfib ((d22 D).obj w) s1)
  have hs2 : s2.1 = (d0 D').obj ((d22 D').obj t) :=
    (congrArg Subtype.val (smallFamObj_eqToHom_map (congrArg (liftConeQ γ hfib d').obj h₂)
      (psiApp γ hcart hfib ((d22 D).obj w) s1))).trans (congrArg (d0 D').obj hz2)
  have hz0 : lift1 γ hcart ((d20 D).obj w) s2.1 s2.2 = (d20 D').obj t :=
    lift1_eq_of_d1_γ γ hcart _ _ _ _ ((d0_d22_obj D' t).symm.trans hs2.symm) hγ20
  let s3 := (eqToHom (congrArg (liftConeQ γ hfib d').obj h₃) : _ ⟶ _).map
      (psiApp γ hcart hfib ((d20 D).obj w) s2)
  have hs3 : (d0 D').obj (lift1 γ hcart ((d20 D).obj w) s2.1 s2.2) = s3.1 :=
    (congrArg Subtype.val (smallFamObj_eqToHom_map (congrArg (liftConeQ γ hfib d').obj h₃)
      (psiApp γ hcart hfib ((d20 D).obj w) s2))).symm
  have hval_eq : ∀ {x₁ x₂ : D.obj obj0} (hx : x₁ = x₂)
      (s : ((liftConeQ γ hfib d').obj x₁).carrier),
      ((liftConeQ γ hfib d').obj x₁).val s =
        ((liftConeQ γ hfib d').obj x₂).val
          ((eqToHom (congrArg (liftConeQ γ hfib d').obj hx)).map s) := by
    intro x₁ x₂ hx s; cases hx; rfl
  simp only [smallFam_comp_hom]
  rw [smallFamObj_eqToHom_hom (congrArg (liftConeQ γ hfib d').obj h₁) ⟨e, he⟩ (hval_eq h₁ _),
    smallFamObj_eqToHom_hom (congrArg (liftConeQ γ hfib d').obj h₂) _ (hval_eq h₂ _),
    smallFamObj_eqToHom_hom (congrArg (liftConeQ γ hfib d').obj h₃) _ (hval_eq h₃ _)]
  have hcoc := d'.cocycle t (d1_d22_obj D' t).symm (d0_d22_obj D' t) (d0_d21_obj D' t).symm
  have hfin : ∀ (z1 z2 z0 : D'.obj obj1)
      (hz1' : z1 = (d21 D').obj t) (hz2' : z2 = (d22 D').obj t) (hz0' : z0 = (d20 D').obj t)
      {a1 a2 a3 a4 : U0 D'}
      (p0 : (d1 D').obj z1 = e) (p1 : e = a1) (p2 : (d1 D').obj z2 = a1)
      (p3 : (d0 D').obj z2 = a2) (p4 : (d1 D').obj z0 = a2)
      (p5 : (d0 D').obj z0 = a3) (p6 : (d0 D').obj z1 = a4) (p7 : a4 = a3),
      (d'.q.map (eqToHom p0.symm) ≫ d'.θ.hom.app z1) ≫
        eqToHom (congrArg d'.q.obj (p6.trans p7)) =
      eqToHom (congrArg d'.q.obj p1) ≫
        (d'.q.map (eqToHom p2.symm) ≫ d'.θ.hom.app z2) ≫
        eqToHom (congrArg d'.q.obj p3) ≫
        (d'.q.map (eqToHom p4.symm) ≫ d'.θ.hom.app z0) ≫
        eqToHom (congrArg d'.q.obj p5) := by
    intro z1 z2 z0 hz1' hz2' hz0' a1 a2 a3 a4 p0 p1 p2 p3 p4 p5 p6 p7
    subst hz1'; subst hz2'; subst hz0'
    simp only [eqToHom_map, Category.assoc]
    rw [hcoc]; simp [eqToHom_trans_assoc, Category.assoc]
  exact hfin _ _ _ hz1 hz2 hz0 (lift1_d1 γ hcart _ e he) hs1.symm
    (lift1_d1 γ hcart _ s1.1 s1.2)
    ((congrArg (d0 D').obj hz2).trans hs2.symm)
    (lift1_d1 γ hcart _ s2.1 s2.2) hs3 rfl
    ((congrArg (d0 D').obj hz1).trans ((d0_d21_obj D' t).trans
      ((congrArg (d0 D').obj hz0).symm.trans hs3)))

private noncomputable def liftCone {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    PsCodescentCone D (SmallFamCat (U0 D') X) where
  q := liftConeQ γ hfib d'
  θ := liftConeTheta γ hcart hfib d'
  unit := liftCone_unit γ hcart hfib d'
  cocycle := liftCone_cocycle γ hcart hfib d'

private lemma whiskerCone_liftCone_proj {X : Cat.{u, u}} (d' : PsCodescentCone D' X) :
    whiskerCone (liftCone γ hcart hfib d') (projFamCat (U0 D') X) = coneF γ hcart hfib := by
  apply psCodescentCone_ext rfl
  intro y
  change psiApp γ hcart hfib y = eqToHom rfl ≫ psiApp γ hcart hfib y ≫ eqToHom rfl
  simp

/-! ## Section 9: The canonical `D'`-cone into `GrothCat Fbar` and its universal property -/

section GrothCone

variable {C : Cat.{u, u}} (c : PsCodescentCone D C)
variable (Fbar : C ⥤ SmallSetObj (U0 D'))
variable (hFbar : whiskerCone c Fbar = coneF γ hcart hfib)

include hcart hFbar in
private lemma c_q_Fbar : c.q ⋙ Fbar = fiberF0 γ hfib :=
  congrArg PsCodescentCone.q hFbar

include hcart hFbar in
private lemma c_q_Fbar_carrier (x : D.obj obj0) :
    (Fbar.obj (c.q.obj x)).carrier = ((fiberF0 γ hfib).obj x).carrier :=
  congrArg SmallSetObj.carrier (Functor.congr_obj (c_q_Fbar γ hcart hfib c Fbar hFbar) x)

include hFbar in
private lemma c_θ_Fbar (y : D.obj obj1) :
    Fbar.map (c.θ.hom.app y) =
      eqToHom (Functor.congr_obj (c_q_Fbar γ hcart hfib c Fbar hFbar) ((d1 D).obj y)) ≫
      psiApp γ hcart hfib y ≫
      eqToHom (Functor.congr_obj (c_q_Fbar γ hcart hfib c Fbar hFbar) ((d0 D).obj y)).symm := by
  have h2 : ∀ (d₁ d₂ : PsCodescentCone D (SmallSetCat (U0 D'))) (hd : d₁ = d₂),
      d₁.θ.hom.app y =
        eqToHom (Functor.congr_obj (congrArg PsCodescentCone.q hd) ((d1 D).obj y)) ≫
        d₂.θ.hom.app y ≫
        eqToHom (Functor.congr_obj (congrArg PsCodescentCone.q hd) ((d0 D).obj y)).symm := by
    intro d₁ d₂ hd; subst hd; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h2 _ _ hFbar

private def coneEQObj (e : U0 D') : GrothObj Fbar :=
  ⟨c.q.obj ((γ.app obj0).toFunctor.obj e),
    castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((γ.app obj0).toFunctor.obj e)).symm
      ⟨e, rfl⟩⟩

private lemma coneEQ_map_eq {e₁ e₂ : U0 D'} (g : e₁ ⟶ e₂) :
    Fbar.map (c.q.map ((γ.app obj0).toFunctor.map g))
      (coneEQObj γ hcart hfib c Fbar hFbar e₁).fiber =
      (coneEQObj γ hcart hfib c Fbar hFbar e₂).fiber := by
  have hq := c_q_Fbar γ hcart hfib c Fbar hFbar
  have h1 := congrFun (Functor.congr_hom hq ((γ.app obj0).toFunctor.map g))
    (coneEQObj γ hcart hfib c Fbar hFbar e₁).fiber
  change Fbar.map (c.q.map ((γ.app obj0).toFunctor.map g)) _ =
    (eqToHom (Functor.congr_obj hq _) ≫
      (fiberF0 γ hfib).map ((γ.app obj0).toFunctor.map g) ≫
      eqToHom (Functor.congr_obj hq _).symm) _ at h1
  rw [h1]; apply Subtype.ext
  dsimp only [coneEQObj]
  simp only [smallSet_comp_apply, smallSetObj_eqToHom]
  change liftObj (hfib obj0) e₁ (eqToHom rfl ≫ (γ.app obj0).toFunctor.map g) = e₂
  exact (liftObj_eq_of_hom (hfib obj0) g rfl _ (by simp)).symm

private def coneEQMap {e₁ e₂ : U0 D'} (g : e₁ ⟶ e₂) :
    coneEQObj γ hcart hfib c Fbar hFbar e₁ ⟶ coneEQObj γ hcart hfib c Fbar hFbar e₂ :=
  ⟨c.q.map ((γ.app obj0).toFunctor.map g), coneEQ_map_eq γ hcart hfib c Fbar hFbar g⟩

private lemma coneEQ_map_id (e : U0 D') :
    coneEQMap γ hcart hfib c Fbar hFbar (𝟙 e) = 𝟙 (coneEQObj γ hcart hfib c Fbar hFbar e) := by
  apply grothHom_ext; dsimp [coneEQMap, coneEQObj]; simp

private lemma coneEQ_map_comp {e₁ e₂ e₃ : U0 D'} (g₁ : e₁ ⟶ e₂) (g₂ : e₂ ⟶ e₃) :
    coneEQMap γ hcart hfib c Fbar hFbar (g₁ ≫ g₂) =
      coneEQMap γ hcart hfib c Fbar hFbar g₁ ≫ coneEQMap γ hcart hfib c Fbar hFbar g₂ := by
  apply grothHom_ext; dsimp [coneEQMap, coneEQObj]; simp

private def coneEQ : D'.obj obj0 ⥤ GrothObj Fbar where
  obj := coneEQObj γ hcart hfib c Fbar hFbar
  map := coneEQMap γ hcart hfib c Fbar hFbar
  map_id := coneEQ_map_id γ hcart hfib c Fbar hFbar
  map_comp := coneEQ_map_comp γ hcart hfib c Fbar hFbar

private lemma coneETheta_eq (z : D'.obj obj1) :
    Fbar.map (eqToHom (congrArg c.q.obj (nat_d1_obj γ z)) ≫
        c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫
        eqToHom (congrArg c.q.obj (nat_d0_obj γ z).symm))
      ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z)).fiber =
    ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d0 D').obj z)).fiber := by
  dsimp only [coneEQ, coneEQObj]
  rw [Fbar.map_comp, Fbar.map_comp, eqToHom_map, eqToHom_map, c_θ_Fbar γ hcart hfib c Fbar hFbar]
  apply Subtype.ext
  simp only [smallSet_comp_apply, smallSetObj_eqToHom]
  change (d0 D').obj (lift1 γ hcart ((γ.app obj1).toFunctor.obj z) ((d1 D').obj z)
    (nat_d1_obj γ z)) = (d0 D').obj z
  rw [lift1_eq_of_d1_γ γ hcart _ _ _ z rfl rfl]

private lemma coneEThetaInv_eq (z : D'.obj obj1) :
    Fbar.map (eqToHom (congrArg c.q.obj (nat_d0_obj γ z)) ≫
        c.θ.inv.app ((γ.app obj1).toFunctor.obj z) ≫
        eqToHom (congrArg c.q.obj (nat_d1_obj γ z).symm))
      ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d0 D').obj z)).fiber =
    ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z)).fiber := by
  have h1 := coneETheta_eq γ hcart hfib c Fbar hFbar z
  let f1 := eqToHom (congrArg c.q.obj (nat_d1_obj γ z)) ≫
    c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫
    eqToHom (congrArg c.q.obj (nat_d0_obj γ z).symm)
  let f2 := eqToHom (congrArg c.q.obj (nat_d0_obj γ z)) ≫
    c.θ.inv.app ((γ.app obj1).toFunctor.obj z) ≫
    eqToHom (congrArg c.q.obj (nat_d1_obj γ z).symm)
  have hinv : f1 ≫ f2 = 𝟙 _ := by simp [f1, f2, Category.assoc]
  rw [← h1]
  have h2 := congrFun (Fbar.map_comp f1 f2).symm
    ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z)).fiber
  change Fbar.map f2 (Fbar.map f1 _) = Fbar.map (f1 ≫ f2) _ at h2
  exact h2.trans (by rw [hinv, Fbar.map_id]; rfl)

private def coneEThetaApp (z : D'.obj obj1) :
    (d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).obj z ⟶
      (d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).obj z :=
  ⟨eqToHom (congrArg c.q.obj (nat_d1_obj γ z)) ≫
    c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫
    eqToHom (congrArg c.q.obj (nat_d0_obj γ z).symm),
    coneETheta_eq γ hcart hfib c Fbar hFbar z⟩

private def coneEThetaInvApp (z : D'.obj obj1) :
    (d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).obj z ⟶
      (d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).obj z :=
  ⟨eqToHom (congrArg c.q.obj (nat_d0_obj γ z)) ≫
    c.θ.inv.app ((γ.app obj1).toFunctor.obj z) ≫
    eqToHom (congrArg c.q.obj (nat_d1_obj γ z).symm),
    coneEThetaInv_eq γ hcart hfib c Fbar hFbar z⟩

private lemma coneETheta_nat {z₁ z₂ : D'.obj obj1} (g : z₁ ⟶ z₂) :
    (d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).map g ≫
      coneEThetaApp γ hcart hfib c Fbar hFbar z₂ =
    coneEThetaApp γ hcart hfib c Fbar hFbar z₁ ≫
      (d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).map g := by
  apply grothHom_ext
  simp only [groth_comp_hom]
  dsimp only [Functor.comp_obj, Functor.comp_map, coneEQ, coneEQObj, coneEQMap, coneEThetaApp]
  rw [nat_d1_map γ g, nat_d0_map γ g, c.q.map_comp, c.q.map_comp, c.q.map_comp,
    c.q.map_comp, eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_comp_eqToHom_comp, eqToHom_refl, Category.id_comp]
  have hn := c.θ.hom.naturality ((γ.app obj1).toFunctor.map g)
  dsimp at hn
  rw [← Category.assoc (c.q.map ((d1 D).map _)), hn, Category.assoc]

private lemma coneEThetaInv_nat {z₁ z₂ : D'.obj obj1} (g : z₁ ⟶ z₂) :
    (d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).map g ≫
      coneEThetaInvApp γ hcart hfib c Fbar hFbar z₂ =
    coneEThetaInvApp γ hcart hfib c Fbar hFbar z₁ ≫
      (d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar).map g := by
  apply grothHom_ext
  simp only [groth_comp_hom]
  dsimp only [Functor.comp_obj, Functor.comp_map, coneEQ, coneEQObj, coneEQMap, coneEThetaInvApp]
  rw [nat_d0_map γ g, nat_d1_map γ g, c.q.map_comp, c.q.map_comp, c.q.map_comp,
    c.q.map_comp, eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_comp_eqToHom_comp, eqToHom_refl, Category.id_comp]
  have hn := c.θ.inv.naturality ((γ.app obj1).toFunctor.map g)
  dsimp at hn
  rw [← Category.assoc (c.q.map ((d0 D).map _)), hn, Category.assoc]

private def coneEThetaHom :
    d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar ⟶
      d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar where
  app := coneEThetaApp γ hcart hfib c Fbar hFbar
  naturality _ _ g := coneETheta_nat γ hcart hfib c Fbar hFbar g

private def coneEThetaInv :
    d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar ⟶
      d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar where
  app := coneEThetaInvApp γ hcart hfib c Fbar hFbar
  naturality _ _ g := coneEThetaInv_nat γ hcart hfib c Fbar hFbar g

private lemma coneETheta_hom_inv_id :
    coneEThetaHom γ hcart hfib c Fbar hFbar ≫ coneEThetaInv γ hcart hfib c Fbar hFbar = 𝟙 _ := by
  apply NatTrans.ext; funext z; apply grothHom_ext
  simp [coneEThetaHom, coneEThetaInv, coneEThetaApp, coneEThetaInvApp, coneEQ, coneEQObj,
    eqToHom_trans_assoc]

private lemma coneETheta_inv_hom_id :
    coneEThetaInv γ hcart hfib c Fbar hFbar ≫ coneEThetaHom γ hcart hfib c Fbar hFbar = 𝟙 _ := by
  apply NatTrans.ext; funext z; apply grothHom_ext
  simp [coneEThetaHom, coneEThetaInv, coneEThetaApp, coneEThetaInvApp, coneEQ, coneEQObj,
    eqToHom_trans_assoc]

private def coneETheta :
    d1 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar ≅ d0 D' ⋙ coneEQ γ hcart hfib c Fbar hFbar where
  hom := coneEThetaHom γ hcart hfib c Fbar hFbar
  inv := coneEThetaInv γ hcart hfib c Fbar hFbar
  hom_inv_id := coneETheta_hom_inv_id γ hcart hfib c Fbar hFbar
  inv_hom_id := coneETheta_inv_hom_id γ hcart hfib c Fbar hFbar

private lemma c_θ_congr {y₁ y₂ : D.obj obj1} (h : y₁ = y₂) :
    c.θ.hom.app y₁ = eqToHom (congrArg c.q.obj (congrArg (d1 D).obj h)) ≫
      c.θ.hom.app y₂ ≫ eqToHom (congrArg c.q.obj (congrArg (d0 D).obj h).symm) := by
  cases h; simp

private lemma coneE_unit (e : U0 D')
    (h : (d1 D').obj ((s0 D').obj e) = (d0 D').obj ((s0 D').obj e)) :
    (coneETheta γ hcart hfib c Fbar hFbar).hom.app ((s0 D').obj e) =
      eqToHom (congrArg (coneEQ γ hcart hfib c Fbar hFbar).obj h) := by
  apply grothHom_ext
  rw [grothObj_eqToHom]
  dsimp [coneETheta, coneEThetaHom, coneEThetaApp, coneEQ, coneEQObj]
  set x := (γ.app obj0).toFunctor.obj e
  rw [c_θ_congr c (nat_s0_obj γ e), c.unit x ((d1_s0_obj D x).trans (d0_s0_obj D x).symm)]
  simp

private lemma coneE_cocycle (t : D'.obj obj2)
    (h₁ : (d1 D').obj ((d21 D').obj t) = (d1 D').obj ((d22 D').obj t))
    (h₂ : (d0 D').obj ((d22 D').obj t) = (d1 D').obj ((d20 D').obj t))
    (h₃ : (d0 D').obj ((d20 D').obj t) = (d0 D').obj ((d21 D').obj t)) :
    (coneETheta γ hcart hfib c Fbar hFbar).hom.app ((d21 D').obj t) =
      eqToHom (congrArg (coneEQ γ hcart hfib c Fbar hFbar).obj h₁) ≫
      (coneETheta γ hcart hfib c Fbar hFbar).hom.app ((d22 D').obj t) ≫
      eqToHom (congrArg (coneEQ γ hcart hfib c Fbar hFbar).obj h₂) ≫
      (coneETheta γ hcart hfib c Fbar hFbar).hom.app ((d20 D').obj t) ≫
      eqToHom (congrArg (coneEQ γ hcart hfib c Fbar hFbar).obj h₃) := by
  apply grothHom_ext
  simp only [groth_comp_hom, grothObj_eqToHom]
  dsimp [coneETheta, coneEThetaHom, coneEThetaApp, coneEQ, coneEQObj]
  set w := (γ.app obj2).toFunctor.obj t
  rw [c_θ_congr c (nat_d21_obj γ t), c_θ_congr c (nat_d22_obj γ t),
    c_θ_congr c (nat_d20_obj γ t),
    c.cocycle w (d1_d22_obj D w).symm (d0_d22_obj D w) (d0_d21_obj D w).symm]
  simp only [Category.assoc, eqToHom_comp_eqToHom_comp, eqToHom_trans]
  exact eqToHom_cocycle_sandwich (c.θ.hom.app ((d22 D).obj w)) (c.θ.hom.app ((d20 D).obj w))
    _ _ _ _ _ _ _ _ _ _

private def coneE : PsCodescentCone D' (GrothCat Fbar) where
  q := coneEQ γ hcart hfib c Fbar hFbar
  θ := coneETheta γ hcart hfib c Fbar hFbar
  unit := coneE_unit γ hcart hfib c Fbar hFbar
  cocycle := coneE_cocycle γ hcart hfib c Fbar hFbar

private lemma coneE_isInducedFun :
    IsInducedFun γ (coneE γ hcart hfib c Fbar hFbar) c (grothProjCat Fbar) := by
  refine ⟨rfl, ?_⟩
  intro z h₁ h₀ hq
  change eqToHom _ ≫ c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫ eqToHom _ =
    eqToHom _ ≫ eqToHom _ ≫ c.θ.hom.app ((γ.app obj1).toFunctor.obj z) ≫ eqToHom _ ≫ eqToHom _
  exact eqToHom_sandwich2 (c.θ.hom.app ((γ.app obj1).toFunctor.obj z)) _ _ _ _ _ _

/-! ### Helper bridges between `GrothObj Fbar` and `coneEQ` / `coneETheta` -/

private lemma grothObj_eq_coneEQObj_aux (x : D.obj obj0) (s : (Fbar.obj (c.q.obj x)).carrier)
    (e : U0 D') (he : (γ.app obj0).toFunctor.obj e = x) (hs : s.1 = e) :
    (⟨c.q.obj x, s⟩ : GrothObj Fbar) = coneEQObj γ hcart hfib c Fbar hFbar e := by
  cases he
  dsimp [coneEQObj]; congr 1; apply Subtype.ext; exact hs

private lemma grothObj_eq_coneEQObj (x : D.obj obj0) (s : (Fbar.obj (c.q.obj x)).carrier) :
    (⟨c.q.obj x, s⟩ : GrothObj Fbar) =
      coneEQObj γ hcart hfib c Fbar hFbar
        (castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x) s).1 :=
  grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar x s _
    (castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x) s).2 rfl

private lemma groth_map_f_val {x₁ x₂ : D.obj obj0} (f : x₁ ⟶ x₂)
    (s : (Fbar.obj (c.q.obj x₁)).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₁) s
    (Fbar.map (c.q.map f) s).1 = liftObj (hfib obj0) s1.1 (eqToHom s1.2 ≫ f) := by
  intro s1
  have hm := congrFun (Functor.congr_hom (c_q_Fbar γ hcart hfib c Fbar hFbar) f) s
  change Fbar.map (c.q.map f) s = (eqToHom _ ≫ (fiberF0 γ hfib).map f ≫ eqToHom _) s at hm
  rw [hm]
  simp only [smallSet_comp_apply, smallSetObj_eqToHom]
  rfl

private lemma groth_map_θ_val (y : D.obj obj1)
    (s : (Fbar.obj (c.q.obj ((d1 D).obj y))).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
    (Fbar.map (c.θ.hom.app y) s).1 = (d0 D').obj (lift1 γ hcart y s1.1 s1.2) := by
  intro s1
  have hm := congrFun (c_θ_Fbar γ hcart hfib c Fbar hFbar y) s
  rw [hm]
  simp only [smallSet_comp_apply, smallSetObj_eqToHom]
  rfl

private lemma coneEQ_obj_eq_groth_f {x₁ x₂ : D.obj obj0} (f : x₁ ⟶ x₂)
    (s : (Fbar.obj (c.q.obj x₁)).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₁) s
    (coneEQ γ hcart hfib c Fbar hFbar).obj (liftObj (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)) =
      ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩ :=
  (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar x₂ (Fbar.map (c.q.map f) s) _
    (liftObj_eq (hfib obj0) _ _) (groth_map_f_val γ hcart hfib c Fbar hFbar f s)).symm

private lemma groth_eq_coneEQ_θ_src (y : D.obj obj1)
    (s : (Fbar.obj (c.q.obj ((d1 D).obj y))).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
    let z := lift1 γ hcart y s1.1 s1.2
    (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) =
      (coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z) := by
  intro s1 z
  exact grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar ((d1 D).obj y) s ((d1 D').obj z)
    ((congrArg (γ.app obj0).toFunctor.obj (lift1_d1 γ hcart y s1.1 s1.2)).trans s1.2)
    (lift1_d1 γ hcart y s1.1 s1.2).symm

private lemma coneEQ_obj_eq_groth_θ_tgt (y : D.obj obj1)
    (s : (Fbar.obj (c.q.obj ((d1 D).obj y))).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
    let z := lift1 γ hcart y s1.1 s1.2
    (coneEQ γ hcart hfib c Fbar hFbar).obj ((d0 D').obj z) =
      ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩ := by
  intro s1 z
  exact (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar ((d0 D).obj y)
    (Fbar.map (c.θ.hom.app y) s) ((d0 D').obj z)
    ((nat_d0_obj γ z).trans (congrArg (d0 D).obj (lift1_γ γ hcart y s1.1 s1.2)))
    (groth_map_θ_val γ hcart hfib c Fbar hFbar y s)).symm

private lemma grothHom_eq_coneEQ_map {x₁ x₂ : D.obj obj0} (f : x₁ ⟶ x₂)
    (s : (Fbar.obj (c.q.obj x₁)).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₁) s
    let g := liftHom (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)
    (⟨c.q.map f, rfl⟩ :
      (⟨c.q.obj x₁, s⟩ : GrothObj Fbar) ⟶ ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩) =
    eqToHom (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x₁ s) ≫
      (coneEQ γ hcart hfib c Fbar hFbar).map g ≫
      eqToHom (coneEQ_obj_eq_groth_f γ hcart hfib c Fbar hFbar f s) := by
  intro s1 g
  apply grothHom_ext
  have he1 : (γ.app obj0).toFunctor.obj s1.1 = x₁ := s1.2
  have he2 : (γ.app obj0).toFunctor.obj (liftObj (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)) = x₂ :=
    liftObj_eq (hfib obj0) s1.1 _
  have hcm : c.q.map ((γ.app obj0).toFunctor.map g) ≫ eqToHom (congrArg c.q.obj he2) =
      eqToHom (congrArg c.q.obj he1) ≫ c.q.map f := by
    rw [← eqToHom_map c.q he2, ← eqToHom_map c.q he1, ← c.q.map_comp, ← c.q.map_comp, liftHom_map]
  have hstep : eqToHom (congrArg c.q.obj he1).symm ≫ c.q.map ((γ.app obj0).toFunctor.map g) ≫
      eqToHom (congrArg c.q.obj he2) = c.q.map f := by
    rw [hcm, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact hstep.symm.trans (grothHom_comp3_hom (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x₁ s)
    ((coneEQ γ hcart hfib c Fbar hFbar).map g)
    (coneEQ_obj_eq_groth_f γ hcart hfib c Fbar hFbar f s)).symm

private lemma grothHom_eq_coneETheta {y : D.obj obj1}
    (s : (Fbar.obj (c.q.obj ((d1 D).obj y))).carrier) :
    let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
    let z := lift1 γ hcart y s1.1 s1.2
    (⟨c.θ.hom.app y, rfl⟩ :
      (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) ⟶
      ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩) =
    eqToHom (groth_eq_coneEQ_θ_src γ hcart hfib c Fbar hFbar y s) ≫
      (coneETheta γ hcart hfib c Fbar hFbar).hom.app z ≫
      eqToHom (coneEQ_obj_eq_groth_θ_tgt γ hcart hfib c Fbar hFbar y s) := by
  intro s1 z
  apply grothHom_ext
  simp only [groth_comp_hom, grothObj_eqToHom]
  dsimp only [coneETheta, coneEThetaHom, coneEThetaApp, coneEQ, coneEQObj]
  rw [c_θ_congr c (lift1_γ γ hcart y s1.1 s1.2)]
  exact eqToHom_sandwich_self (c.θ.hom.app y) _ _ _ _ _ _

private lemma whiskerCone_grothToFam_eq {X : Cat.{u, u}} (G : GrothCat Fbar ⥤ X) :
    whiskerCone c (grothToFam (G : GrothObj Fbar ⥤ X)) =
      liftCone γ hcart hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G) := by
  let G0 : GrothObj Fbar ⥤ X := G
  have hq : c.q ⋙ grothToFam G0 =
      liftConeQ γ hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G) := by
    have hobj : ∀ x : D.obj obj0,
        (c.q ⋙ grothToFam G0).obj x =
          (liftConeQ γ hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).obj x := by
      intro x
      apply smallFamObj_ext (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x)
      intro s
      exact congrArg G0.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x s)
    refine CategoryTheory.Functor.ext hobj ?_
    intro x₁ x₂ f
    have hmap : ((c.q ⋙ grothToFam G0).map f).map =
        (eqToHom (hobj x₁) ≫
          (liftConeQ γ hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).map f ≫
          eqToHom (hobj x₂).symm).map := by
      funext s; apply Subtype.ext
      simp only [smallFam_comp_map, Function.comp_apply, smallFamObj_eqToHom_map]
      exact groth_map_f_val γ hcart hfib c Fbar hFbar f s
    apply smallFamHom_ext hmap
    intro s
    simp only [smallFam_comp_hom]
    rw [smallFam_hom_congr
      ((liftConeQ γ hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).map f)
      (smallFamObj_eqToHom_map (hobj x₁) s)]
    set s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₁) s
    have hG1 : G0.map (⟨c.q.map f, rfl⟩ :
        (⟨c.q.obj x₁, s⟩ : GrothObj Fbar) ⟶ ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩) =
        eqToHom (congrArg G0.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x₁ s)) ≫
        G0.map ((coneEQ γ hcart hfib c Fbar hFbar).map
          (liftHom (hfib obj0) s1.1 (eqToHom s1.2 ≫ f))) ≫
        eqToHom (congrArg G0.obj (coneEQ_obj_eq_groth_f γ hcart hfib c Fbar hFbar f s)) :=
      (congrArg G0.map (grothHom_eq_coneEQ_map γ hcart hfib c Fbar hFbar f s)).trans
        (functor_map_comp3 G0 _ _ _)
    change G0.map (⟨c.q.map f, rfl⟩ :
        (⟨c.q.obj x₁, s⟩ : GrothObj Fbar) ⟶ ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩) ≫
        eqToHom _ =
      (eqToHom (hobj x₁)).hom s ≫
        (eqToHom _ ≫
          G0.map ((coneEQ γ hcart hfib c Fbar hFbar).map
            (liftHom (hfib obj0) s1.1 (eqToHom s1.2 ≫ f))) ≫
          eqToHom _) ≫
        (eqToHom (hobj x₂).symm).hom _
    rw [hG1,
      smallFamObj_eqToHom_hom (hobj x₁) s
        (congrArg G0.obj (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar x₁ s _
          ((eqToHom (hobj x₁)).map s).2
          (congrArg Subtype.val (smallFamObj_eqToHom_map (hobj x₁) s)).symm)),
      smallFamObj_eqToHom_hom (hobj x₂).symm _
        (congrArg G0.obj (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar x₂ _ _
          (((liftConeQ γ hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).map f).map
            ((eqToHom (hobj x₁)).map s)).2
          (congrArg Subtype.val (smallFamObj_eqToHom_map (hobj x₂).symm _))).symm)]
    simp only [Category.assoc]
    exact eqToHom_sandwich22 (G0.map ((coneEQ γ hcart hfib c Fbar hFbar).map
      (liftHom (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)))) _ _ _ _ _ _ _
  apply psCodescentCone_ext hq
  intro y
  have hmap : ((grothToFam G0).map (c.θ.hom.app y)).map =
      (eqToHom (Functor.congr_obj hq ((d1 D).obj y)) ≫
        (liftCone γ hcart hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).θ.hom.app y ≫
        eqToHom (Functor.congr_obj hq ((d0 D).obj y)).symm).map := by
    funext s; apply Subtype.ext
    have h1 := congrArg Subtype.val
      (smallFamObj_eqToHom_map (Functor.congr_obj hq ((d0 D).obj y)).symm
        (psiApp γ hcart hfib y ((eqToHom (Functor.congr_obj hq ((d1 D).obj y)) : _ ⟶ _).map s)))
    have h2 : (eqToHom (Functor.congr_obj hq ((d1 D).obj y)) : _ ⟶ _).map s =
        castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s :=
      smallFamObj_eqToHom_map (Functor.congr_obj hq ((d1 D).obj y)) s
    change (Fbar.map (c.θ.hom.app y) s).1 =
      ((eqToHom (Functor.congr_obj hq ((d0 D).obj y)).symm : _ ⟶ _).map
        (psiApp γ hcart hfib y
          ((eqToHom (Functor.congr_obj hq ((d1 D).obj y)) : _ ⟶ _).map s))).1
    exact (groth_map_θ_val γ hcart hfib c Fbar hFbar y s).trans
      ((congrArg (fun t => (psiApp γ hcart hfib y t).1) h2.symm).trans h1.symm)
  apply smallFamHom_ext hmap
  intro s
  change ((c.q ⋙ grothToFam G0).obj ((d1 D).obj y)).carrier at s
  change ((grothToFam G0).map (c.θ.hom.app y)).hom s ≫ eqToHom _ =
    (eqToHom (Functor.congr_obj hq ((d1 D).obj y))).hom s ≫
      ((liftConeThetaApp γ hcart hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G) y).hom
          ((eqToHom (Functor.congr_obj hq ((d1 D).obj y))).map s) ≫
        (eqToHom (Functor.congr_obj hq ((d0 D).obj y)).symm).hom _)
  rw [smallFam_hom_congr
    (liftConeThetaApp γ hcart hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G) y)
    (smallFamObj_eqToHom_map (Functor.congr_obj hq ((d1 D).obj y)) s)]
  set s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
  set z := lift1 γ hcart y s1.1 s1.2
  have hGθ : G0.map (⟨c.θ.hom.app y, rfl⟩ :
      (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) ⟶
      ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩) =
      eqToHom (congrArg G0.obj (groth_eq_coneEQ_θ_src γ hcart hfib c Fbar hFbar y s)) ≫
      G0.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫
      eqToHom (congrArg G0.obj (coneEQ_obj_eq_groth_θ_tgt γ hcart hfib c Fbar hFbar y s)) :=
    (congrArg G0.map (grothHom_eq_coneETheta γ hcart hfib c Fbar hFbar s)).trans
      (functor_map_comp3 G0 _ _ _)
  change G0.map (⟨c.θ.hom.app y, rfl⟩ :
      (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) ⟶
      ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩) ≫ eqToHom _ =
    (eqToHom (Functor.congr_obj hq ((d1 D).obj y))).hom s ≫
      ((eqToHom _ ≫
        (G0.map ((coneEQ γ hcart hfib c Fbar hFbar).map
            (eqToHom (lift1_d1 γ hcart y s1.1 s1.2).symm)) ≫
          G0.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z)) ≫
        eqToHom _) ≫
      (eqToHom (Functor.congr_obj hq ((d0 D).obj y)).symm).hom _)
  rw [hGθ, eqToHom_map, eqToHom_map,
    smallFamObj_eqToHom_hom (Functor.congr_obj hq ((d1 D).obj y)) s
      (congrArg G0.obj (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar ((d1 D).obj y) s _
        ((eqToHom (Functor.congr_obj hq ((d1 D).obj y))).map s).2
        (congrArg Subtype.val
          (smallFamObj_eqToHom_map (Functor.congr_obj hq ((d1 D).obj y)) s)).symm)),
    smallFamObj_eqToHom_hom (Functor.congr_obj hq ((d0 D).obj y)).symm _
      (congrArg G0.obj (grothObj_eq_coneEQObj_aux γ hcart hfib c Fbar hFbar ((d0 D).obj y) _ _
        ((((liftCone γ hcart hfib (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G)).θ.hom.app
          y).map ((eqToHom (Functor.congr_obj hq ((d1 D).obj y))).map s)).2)
        (congrArg Subtype.val (smallFamObj_eqToHom_map
          (Functor.congr_obj hq ((d0 D).obj y)).symm _))).symm)]
  simp only [Category.assoc]
  exact eqToHom_sandwich32 (G0.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z))
    _ _ _ _ _ _ _ _

private lemma smallFam_val_congr {U X : Type u} {a b : SmallFamObj U X} (hab : a = b)
    (s1 : a.carrier) (s2 : b.carrier) (hs : s1.1 = s2.1) : a.val s1 = b.val s2 := by
  cases hab; congr 1; exact Subtype.ext hs

private lemma whiskerCone_coneE_famToGroth {X : Cat.{u, u}}
    (d' : PsCodescentCone D' X)
    (Gtilde : C ⥤ SmallFamObj (U0 D') X)
    (hGtilde : whiskerCone c Gtilde = liftCone γ hcart hfib d')
    (hπ : Gtilde ⋙ projFam (U0 D') X = Fbar) :
    whiskerCone (coneE γ hcart hfib c Fbar hFbar) (famToGroth Gtilde hπ) = d' := by
  have hq0 : c.q ⋙ Gtilde = liftConeQ γ hfib d' := congrArg PsCodescentCone.q hGtilde
  have hobj : ∀ e : U0 D',
      (coneEQ γ hcart hfib c Fbar hFbar ⋙ famToGroth Gtilde hπ).obj e = d'.q.obj e := by
    intro e
    exact smallFam_val_congr (Functor.congr_obj hq0 ((γ.app obj0).toFunctor.obj e)) _ ⟨e, rfl⟩ rfl
  have hq : coneEQ γ hcart hfib c Fbar hFbar ⋙ famToGroth Gtilde hπ = d'.q := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro e₁ e₂ g
    set x₁ := (γ.app obj0).toFunctor.obj e₁
    set x₂ := (γ.app obj0).toFunctor.obj e₂
    have hdg : d'.q.map (liftHom (hfib obj0) e₁ (eqToHom rfl ≫ (γ.app obj0).toFunctor.map g)) =
        d'.q.map g ≫ eqToHom (congrArg d'.q.obj
          (liftObj_eq_of_hom (hfib obj0) g rfl _ (by simp))) := by
      rw [← liftHom_eq_of_hom (hfib obj0) g rfl _ (by simp), d'.q.map_comp, eqToHom_map]
    have hstepQ : ∀ (a1 a2 : SmallFamObj (U0 D') X)
        (ha1 : a1 = liftConeQObj γ hfib d' x₁) (ha2 : a2 = liftConeQObj γ hfib d' x₂)
        (k : a1 ⟶ a2)
        (hk : k = eqToHom ha1 ≫ liftConeQMap γ hfib d' ((γ.app obj0).toFunctor.map g) ≫
          eqToHom ha2.symm)
        (u1 : a1.carrier) (hu1 : u1.1 = e₁) (u2 : a2.carrier) (hu2 : u2.1 = e₂)
        (hkm : k.map u1 = u2) (hp1 : a1.val u1 = d'.q.obj e₁) (hp2 : a2.val u2 = d'.q.obj e₂),
        (k.hom u1 ≫ eqToHom (congrArg a2.val hkm)) ≫ eqToHom hp2 = eqToHom hp1 ≫ d'.q.map g := by
      intro a1 a2 ha1 ha2 k hk u1 hu1 u2 hu2 hkm hp1 hp2
      subst ha1; subst ha2
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hk
      subst hk
      rw [Category.assoc, eqToHom_trans]
      have hu1eq : u1 = (⟨e₁, rfl⟩ : (liftConeQObj γ hfib d' x₁).carrier) := Subtype.ext hu1
      subst hu1eq
      change d'.q.map (liftHom (hfib obj0) e₁ (eqToHom rfl ≫ (γ.app obj0).toFunctor.map g)) ≫
          eqToHom _ = eqToHom rfl ≫ d'.q.map g
      rw [hdg, Category.assoc]
      exact eqToHom_r2_eq_l (d'.q.map g) _ _ _
    have hcancel :
        (famToGroth Gtilde hπ).map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫
          eqToHom (hobj e₂) = eqToHom (hobj e₁) ≫ d'.q.map g := by
      exact hstepQ _ _ (Functor.congr_obj hq0 x₁) (Functor.congr_obj hq0 x₂)
        (Gtilde.map (c.q.map ((γ.app obj0).toFunctor.map g)))
        (Functor.congr_hom hq0 ((γ.app obj0).toFunctor.map g))
        (castMem (projFam_carrier hπ (c.q.obj x₁)).symm
          (coneEQObj γ hcart hfib c Fbar hFbar e₁).fiber) rfl
        (castMem (projFam_carrier hπ (c.q.obj x₂)).symm
          (coneEQObj γ hcart hfib c Fbar hFbar e₂).fiber) rfl
        ((famProj_map_eq Gtilde hπ (c.q.map ((γ.app obj0).toFunctor.map g)) _).trans
          (congrArg (castMem (projFam_carrier hπ (c.q.obj x₂)).symm)
            (coneEQ_map_eq γ hcart hfib c Fbar hFbar g)))
        (hobj e₁) (hobj e₂)
    calc (famToGroth Gtilde hπ).map ((coneEQ γ hcart hfib c Fbar hFbar).map g)
        = (famToGroth Gtilde hπ).map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫
          eqToHom (hobj e₂) ≫ eqToHom (hobj e₂).symm := by simp
      _ = eqToHom (hobj e₁) ≫ d'.q.map g ≫ eqToHom (hobj e₂).symm := by
          rw [← Category.assoc, hcancel, Category.assoc]
  apply psCodescentCone_ext hq
  intro z
  set y := (γ.app obj1).toFunctor.obj z
  have hθ0 : Gtilde.map (c.θ.hom.app y) =
      eqToHom (Functor.congr_obj hq0 ((d1 D).obj y)) ≫
      (liftCone γ hcart hfib d').θ.hom.app y ≫
      eqToHom (Functor.congr_obj hq0 ((d0 D).obj y)).symm := by
    have h2 : ∀ (d₁ d₂ : PsCodescentCone D (SmallFamCat (U0 D') X)) (hd : d₁ = d₂),
        d₁.θ.hom.app y =
          eqToHom (Functor.congr_obj (congrArg PsCodescentCone.q hd) ((d1 D).obj y)) ≫
          d₂.θ.hom.app y ≫
          eqToHom (Functor.congr_obj (congrArg PsCodescentCone.q hd) ((d0 D).obj y)).symm := by
      intro d₁ d₂ hd; subst hd; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h2 _ _ hGtilde
  have hd1z : (γ.app obj0).toFunctor.obj ((d1 D').obj z) = (d1 D).obj y := nat_d1_obj γ z
  have hd0z : (γ.app obj0).toFunctor.obj ((d0 D').obj z) = (d0 D).obj y := nat_d0_obj γ z
  have hz : lift1 γ hcart y ((d1 D').obj z) hd1z = z :=
    lift1_eq_of_d1_γ γ hcart y _ hd1z z rfl rfl
  have hx1 := Functor.congr_obj hq0 ((d1 D).obj y)
  have hx0 := Functor.congr_obj hq0 ((d0 D).obj y)
  let s1 := castMem (projFam_carrier hπ (c.q.obj ((d1 D).obj y))).symm
    (castMem (congrArg (fun a => (Fbar.obj (c.q.obj a)).carrier) hd1z)
      (coneEQObj γ hcart hfib c Fbar hFbar ((d1 D').obj z)).fiber)
  let s0 := castMem (projFam_carrier hπ (c.q.obj ((d0 D).obj y))).symm
    (castMem (congrArg (fun a => (Fbar.obj (c.q.obj a)).carrier) hd0z)
      (coneEQObj γ hcart hfib c Fbar hFbar ((d0 D').obj z)).fiber)
  have hkm : (Gtilde.map (c.θ.hom.app y)).map s1 = s0 := by
    have hm := famProj_map_eq Gtilde hπ (c.θ.hom.app y)
      (castMem (congrArg (fun a => (Fbar.obj (c.q.obj a)).carrier) hd1z)
        (coneEQObj γ hcart hfib c Fbar hFbar ((d1 D').obj z)).fiber)
    apply Subtype.ext; rw [hm]
    change (Fbar.map (c.θ.hom.app y) _).1 = (d0 D').obj z
    rw [groth_map_θ_val γ hcart hfib c Fbar hFbar y _]
    exact congrArg (d0 D').obj hz
  have hp1 : (Gtilde.obj (c.q.obj ((d1 D).obj y))).val s1 = d'.q.obj ((d1 D').obj z) :=
    smallFam_val_congr hx1 s1 ⟨(d1 D').obj z, hd1z⟩ rfl
  have hp0 : (Gtilde.obj (c.q.obj ((d0 D).obj y))).val s0 = d'.q.obj ((d0 D').obj z) :=
    smallFam_val_congr hx0 s0 ⟨(d0 D').obj z, hd0z⟩ rfl
  have hstepG : ∀ (a1 a0 : SmallFamObj (U0 D') X)
      (ha1 : a1 = (liftConeQ γ hfib d').obj ((d1 D).obj y))
      (ha0 : a0 = (liftConeQ γ hfib d').obj ((d0 D).obj y))
      (k : a1 ⟶ a0)
      (hk : k = eqToHom ha1 ≫ liftConeThetaApp γ hcart hfib d' y ≫ eqToHom ha0.symm)
      (u1 : a1.carrier) (hu1 : u1.1 = (d1 D').obj z)
      (u0 : a0.carrier) (hu0 : u0.1 = (d0 D').obj z)
      (hkm' : k.map u1 = u0)
      (hq1 : a1.val u1 = d'.q.obj ((d1 D').obj z))
      (hq0 : a0.val u0 = d'.q.obj ((d0 D').obj z)),
      k.hom u1 ≫ eqToHom (congrArg a0.val hkm') ≫ eqToHom hq0 =
        eqToHom hq1 ≫ d'.θ.hom.app z := by
    intro a1 a0 ha1 ha0 k hk u1 hu1 u0 hu0 hkm' hq1 hq0
    subst ha1; subst ha0
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hk
    subst hk
    rw [eqToHom_trans]
    have hu1eq : u1 = (⟨(d1 D').obj z, hd1z⟩ :
        ((liftConeQ γ hfib d').obj ((d1 D).obj y)).carrier) :=
      Subtype.ext hu1
    subst hu1eq
    change (d'.q.map (eqToHom (lift1_d1 γ hcart y ((d1 D').obj z) hd1z).symm) ≫
        d'.θ.hom.app (lift1 γ hcart y ((d1 D').obj z) hd1z)) ≫ eqToHom _ =
      eqToHom rfl ≫ d'.θ.hom.app z
    rw [eqToHom_refl, Category.id_comp]
    have hstep : ∀ (z1 : D'.obj obj1) (hz1 : z1 = z) (hd : (d1 D').obj z1 = (d1 D').obj z)
        (hfin : d'.q.obj ((d0 D').obj z1) = d'.q.obj ((d0 D').obj z)),
        (d'.q.map (eqToHom hd.symm) ≫ d'.θ.hom.app z1) ≫ eqToHom hfin = d'.θ.hom.app z := by
      intro z1 hz1 hd hfin; subst hz1; simp
    exact hstep _ hz (lift1_d1 γ hcart y ((d1 D').obj z) hd1z) _
  have hmain := hstepG _ _ hx1 hx0 (Gtilde.map (c.θ.hom.app y)) hθ0 s1 rfl s0 rfl hkm hp1 hp0
  have hmap_eq : ∀ {c₁ c₂ c₃ c₄ : C} (p₁ : c₁ = c₂) (b : c₂ ⟶ c₃) (p₂ : c₃ = c₄)
      (u₁ : (Gtilde.obj c₁).carrier) (u₂ : (Gtilde.obj c₂).carrier)
      (u₃ : (Gtilde.obj c₃).carrier) (u₄ : (Gtilde.obj c₄).carrier)
      (hu₁ : u₁.1 = u₂.1) (h2 : (Gtilde.map b).map u₂ = u₃) (hu₄ : u₃.1 = u₄.1)
      (h123 : (Gtilde.map (eqToHom p₁ ≫ b ≫ eqToHom p₂)).map u₁ = u₄)
      (hp₁ : (Gtilde.obj c₁).val u₁ = (Gtilde.obj c₂).val u₂)
      (hp₂ : (Gtilde.obj c₃).val u₃ = (Gtilde.obj c₄).val u₄),
      (Gtilde.map (eqToHom p₁ ≫ b ≫ eqToHom p₂)).hom u₁ ≫
        eqToHom (congrArg (Gtilde.obj c₄).val h123) =
      eqToHom hp₁ ≫ (Gtilde.map b).hom u₂ ≫ eqToHom (congrArg (Gtilde.obj c₃).val h2) ≫
        eqToHom hp₂ := by
    intro c₁ c₂ c₃ c₄ p₁ b p₂ u₁ u₂ u₃ u₄ hu₁ h2 hu₄ h123 hp₁ hp₂
    subst p₁; subst p₂
    have hu1 : u₁ = u₂ := Subtype.ext hu₁
    have hu4 : u₃ = u₄ := Subtype.ext hu₄
    subst hu1; subst hu4
    have hcomp : Gtilde.map (eqToHom rfl ≫ b ≫ eqToHom rfl) = Gtilde.map b := by simp
    have hg : ∀ (m : Gtilde.obj c₁ ⟶ Gtilde.obj c₃) (hm : m = Gtilde.map b)
        (hmu : m.map u₁ = u₃),
        m.hom u₁ ≫ eqToHom (congrArg (Gtilde.obj c₃).val hmu) =
          eqToHom rfl ≫ (Gtilde.map b).hom u₁ ≫ eqToHom (congrArg (Gtilde.obj c₃).val h2) ≫
            eqToHom rfl := by
      intro m hm hmu; subst hm; simp
    exact hg _ hcomp h123
  change (famToGroth Gtilde hπ).map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) =
    eqToHom (hobj ((d1 D').obj z)) ≫ d'.θ.hom.app z ≫ eqToHom (hobj ((d0 D').obj z)).symm
  exact (hmap_eq (congrArg c.q.obj hd1z) (c.θ.hom.app y) (congrArg c.q.obj hd0z).symm
      _ s1 s0 _ rfl hkm rfl
      ((famProj_map_eq Gtilde hπ _ _).trans
        (congrArg (castMem _) (coneETheta_eq γ hcart hfib c Fbar hFbar z)))
      (smallFam_val_congr (congrArg Gtilde.obj (congrArg c.q.obj hd1z)) _ _ rfl)
      (smallFam_val_congr (congrArg Gtilde.obj (congrArg c.q.obj hd0z).symm) _ _ rfl)).trans
    (eqToHom_conjugate hmain _ _ _ _)

private lemma groth_isPseudoCodescent (hC : IsPseudoCodescent D C c) :
    IsPseudoCodescent D' (GrothCat Fbar) (coneE γ hcart hfib c Fbar hFbar) := by
  constructor
  · intro X d'
    obtain ⟨Gtilde, hGtilde, hGtilde_uniq⟩ :=
      hC.1 (SmallFamCat (U0 D') X) (liftCone γ hcart hfib d')
    let Gtilde0 : C ⥤ SmallFamObj (U0 D') X := Gtilde
    have hπ : Gtilde0 ⋙ projFam (U0 D') X = Fbar := by
      have hw : whiskerCone c (Gtilde ⋙ projFamCat (U0 D') X) = coneF γ hcart hfib := by
        rw [← whiskerCone_comp c Gtilde (projFamCat (U0 D') X), hGtilde, whiskerCone_liftCone_proj]
      obtain ⟨_, _, huniq⟩ := hC.1 (SmallSetCat (U0 D')) (coneF γ hcart hfib)
      exact (huniq _ hw).trans (huniq _ hFbar).symm
    refine ⟨famToGroth Gtilde0 hπ,
      whiskerCone_coneE_famToGroth γ hcart hfib c Fbar hFbar d' Gtilde0 hGtilde hπ, ?_⟩
    intro G' hG'
    let G'0 : GrothObj Fbar ⥤ X := G'
    have hgt : whiskerCone c (grothToFam G'0 : C ⥤ SmallFamCat (U0 D') X) =
        liftCone γ hcart hfib d' :=
      (whiskerCone_grothToFam_eq γ hcart hfib c Fbar hFbar G').trans
        (congrArg (liftCone γ hcart hfib) hG')
    have heq : grothToFam G'0 = Gtilde0 := hGtilde_uniq (grothToFam G'0) hgt
    have hftg : ∀ (H₁ H₂ : C ⥤ SmallFamObj (U0 D') X) (h : H₁ = H₂)
        (hπ₁ : H₁ ⋙ projFam (U0 D') X = Fbar) (hπ₂ : H₂ ⋙ projFam (U0 D') X = Fbar),
        famToGroth H₁ hπ₁ = famToGroth H₂ hπ₂ := by
      intro H₁ H₂ h _ _; subst h; rfl
    change G'0 = famToGroth Gtilde0 hπ
    exact (famToGroth_grothToFam G'0).symm.trans (hftg _ _ heq rfl hπ)
  · intro X
    change ∀ (G₁ G₂ : GrothObj Fbar ⥤ X)
      (η : PsCodescentConeHom
        (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G₁)
        (whiskerCone (coneE γ hcart hfib c Fbar hFbar) G₂)),
      ∃! α : G₁ ⟶ G₂, Functor.whiskerLeft (coneE γ hcart hfib c Fbar hFbar).q α = η.val
    intro G₁ G₂ η
    let G₁f : C ⥤ SmallFamCat (U0 D') X := grothToFam G₁
    let G₂f : C ⥤ SmallFamCat (U0 D') X := grothToFam G₂
    let ηtildeVal : c.q ⋙ grothToFam G₁ ⟶ c.q ⋙ grothToFam G₂ := {
      app := fun x =>
        ⟨id, fun s =>
          eqToHom (congrArg G₁.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x s)) ≫
          η.val.app (castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x) s).1 ≫
          eqToHom (congrArg G₂.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x s)).symm⟩
      naturality := fun x₁ x₂ f => by
        apply smallFamHom_ext (by rfl)
        intro s
        simp only [smallFam_comp_hom]
        change (Fbar.obj (c.q.obj x₁)).carrier at s
        let s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₁) s
        let g := liftHom (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)
        let e2 := liftObj (hfib obj0) s1.1 (eqToHom s1.2 ≫ f)
        have hs2 : (castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x₂)
            (Fbar.map (c.q.map f) s)).1 = e2 := groth_map_f_val γ hcart hfib c Fbar hFbar f s
        have hG1 : G₁.map (⟨c.q.map f, rfl⟩ :
            (⟨c.q.obj x₁, s⟩ : GrothObj Fbar) ⟶ ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩) =
            eqToHom (congrArg G₁.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x₁ s)) ≫
            G₁.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫
            eqToHom (congrArg G₁.obj (coneEQ_obj_eq_groth_f γ hcart hfib c Fbar hFbar f s)) :=
          (congrArg G₁.map (grothHom_eq_coneEQ_map γ hcart hfib c Fbar hFbar f s)).trans
            (functor_map_comp3 G₁ _ _ _)
        have hG2 : G₂.map (⟨c.q.map f, rfl⟩ :
            (⟨c.q.obj x₁, s⟩ : GrothObj Fbar) ⟶ ⟨c.q.obj x₂, Fbar.map (c.q.map f) s⟩) =
            eqToHom (congrArg G₂.obj (grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x₁ s)) ≫
            G₂.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫
            eqToHom (congrArg G₂.obj (coneEQ_obj_eq_groth_f γ hcart hfib c Fbar hFbar f s)) :=
          (congrArg G₂.map (grothHom_eq_coneEQ_map γ hcart hfib c Fbar hFbar f s)).trans
            (functor_map_comp3 G₂ _ _ _)
        have hnat : G₁.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫ η.val.app e2 =
            η.val.app s1.1 ≫ G₂.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) :=
          η.val.naturality g
        dsimp [whiskerCone, coneE, grothToFam, grothToFamMap, grothToFamObj]
        rw [hG1, hG2]
        have hnat' : ∀ (e2' : U0 D') (he2' : e2' = e2) {a₁ b₁ c₁ c₂ d₁ : X}
            (p₁ : a₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj s1.1))
            (p₂ : G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e2) = b₁)
            (p₃ : b₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e2'))
            (p₄ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e2') = c₁)
            (p₅ : c₁ = c₂)
            (q₁ : a₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj s1.1))
            (q₂ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj s1.1) = d₁)
            (q₃ : d₁ = G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj s1.1))
            (q₄ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e2) = c₂),
            ((eqToHom p₁ ≫ G₁.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫ eqToHom p₂) ≫
              (eqToHom p₃ ≫ η.val.app e2' ≫ eqToHom p₄)) ≫ eqToHom p₅ =
            (eqToHom q₁ ≫ η.val.app s1.1 ≫ eqToHom q₂) ≫
              (eqToHom q₃ ≫ G₂.map ((coneEQ γ hcart hfib c Fbar hFbar).map g) ≫ eqToHom q₄) := by
          intro e2' he2' a₁ b₁ c₁ c₂ d₁ p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄
          subst he2'
          exact eqToHom_nat_sandwich hnat p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄
        exact hnat' _ hs2 _ _ _ _ _ _ _ _ _
    }
    let ηtilde : PsCodescentConeHom (whiskerCone c G₁f) (whiskerCone c G₂f) := {
      val := ηtildeVal
      compat := fun y => by
        change (grothToFam G₁).map (c.θ.hom.app y) ≫ ηtildeVal.app ((d0 D).obj y) =
          ηtildeVal.app ((d1 D).obj y) ≫ (grothToFam G₂).map (c.θ.hom.app y)
        apply smallFamHom_ext (by rfl)
        intro s
        simp only [smallFam_comp_hom]
        change (Fbar.obj (c.q.obj ((d1 D).obj y))).carrier at s
        set s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d1 D).obj y)) s
        set z := lift1 γ hcart y s1.1 s1.2
        have hd1z : (d1 D').obj z = s1.1 := lift1_d1 γ hcart y s1.1 s1.2
        have hs0 : (castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar ((d0 D).obj y))
            (Fbar.map (c.θ.hom.app y) s)).1 = (d0 D').obj z :=
          groth_map_θ_val γ hcart hfib c Fbar hFbar y s
        have hG1 : G₁.map (⟨c.θ.hom.app y, rfl⟩ :
            (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) ⟶
            ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩) =
            eqToHom (congrArg G₁.obj (groth_eq_coneEQ_θ_src γ hcart hfib c Fbar hFbar y s)) ≫
            G₁.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫
            eqToHom (congrArg G₁.obj
              (coneEQ_obj_eq_groth_θ_tgt γ hcart hfib c Fbar hFbar y s)) :=
          (congrArg G₁.map (grothHom_eq_coneETheta γ hcart hfib c Fbar hFbar s)).trans
            (functor_map_comp3 G₁ _ _ _)
        have hG2 : G₂.map (⟨c.θ.hom.app y, rfl⟩ :
            (⟨c.q.obj ((d1 D).obj y), s⟩ : GrothObj Fbar) ⟶
            ⟨c.q.obj ((d0 D).obj y), Fbar.map (c.θ.hom.app y) s⟩) =
            eqToHom (congrArg G₂.obj (groth_eq_coneEQ_θ_src γ hcart hfib c Fbar hFbar y s)) ≫
            G₂.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫
            eqToHom (congrArg G₂.obj
              (coneEQ_obj_eq_groth_θ_tgt γ hcart hfib c Fbar hFbar y s)) :=
          (congrArg G₂.map (grothHom_eq_coneETheta γ hcart hfib c Fbar hFbar s)).trans
            (functor_map_comp3 G₂ _ _ _)
        have hcompat : G₁.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫
            η.val.app ((d0 D').obj z) =
            η.val.app ((d1 D').obj z) ≫
              G₂.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) :=
          η.compat z
        dsimp [whiskerCone, coneE, grothToFam, grothToFamMap, grothToFamObj, ηtildeVal]
        rw [hG1, hG2]
        have hstep : ∀ (e1 e0 : U0 D') (he1 : (d1 D').obj z = e1) (he0 : e0 = (d0 D').obj z)
            {a₁ b₁ c₁ c₂ d₁ : X}
            (p₁ : a₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z)))
            (p₂ : G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d0 D').obj z)) = b₁)
            (p₃ : b₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e0))
            (p₄ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e0) = c₁)
            (p₅ : c₁ = c₂)
            (q₁ : a₁ = G₁.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e1))
            (q₂ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj e1) = d₁)
            (q₃ : d₁ = G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d1 D').obj z)))
            (q₄ : G₂.obj ((coneEQ γ hcart hfib c Fbar hFbar).obj ((d0 D').obj z)) = c₂),
            ((eqToHom p₁ ≫ G₁.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫ eqToHom p₂) ≫
              (eqToHom p₃ ≫ η.val.app e0 ≫ eqToHom p₄)) ≫ eqToHom p₅ =
            (eqToHom q₁ ≫ η.val.app e1 ≫ eqToHom q₂) ≫
              (eqToHom q₃ ≫ G₂.map ((coneETheta γ hcart hfib c Fbar hFbar).hom.app z) ≫
                eqToHom q₄) := by
          intro e1 e0 he1 he0 a₁ b₁ c₁ c₂ d₁ p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄
          subst he1; subst he0
          exact eqToHom_nat_sandwich hcompat p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄
        exact hstep _ _ hd1z hs0 _ _ _ _ _ _ _ _ _
    }
    obtain ⟨αtilde, hαtilde, hαtilde_uniq⟩ :=
      hC.2 (SmallFamCat (U0 D') X) G₁f G₂f ηtilde
    let FbarCat : C ⥤ SmallSetCat (U0 D') := Fbar
    have hπ : Functor.whiskerRight αtilde (projFam (U0 D') X) = 𝟙 Fbar := by
      let idη : PsCodescentConeHom (whiskerCone c FbarCat) (whiskerCone c FbarCat) :=
        ⟨𝟙 (c.q ⋙ FbarCat), fun y => (Category.comp_id _).trans (Category.id_comp _).symm⟩
      obtain ⟨_, _, huniq⟩ := hC.2 (SmallSetCat (U0 D')) FbarCat FbarCat idη
      have hw1 : Functor.whiskerLeft c.q (Functor.whiskerRight αtilde (projFamCat (U0 D') X)) =
          idη.val := by
        apply NatTrans.ext; funext x
        exact congrArg SmallFamHom.map (NatTrans.congr_app hαtilde x)
      have hw2 : Functor.whiskerLeft c.q (𝟙 FbarCat) = idη.val := by
        apply NatTrans.ext; funext x; rfl
      exact (huniq _ hw1).trans (huniq _ hw2).symm
    refine ⟨famNatToGroth αtilde hπ, ?_, ?_⟩
    · apply NatTrans.ext; funext e
      change (αtilde.app (c.q.obj ((γ.app obj0).toFunctor.obj e))).hom
          (coneEQObj γ hcart hfib c Fbar hFbar e).fiber ≫ eqToHom _ = η.val.app e
      have hx := NatTrans.congr_app hαtilde ((γ.app obj0).toFunctor.obj e)
      have h2 := smallFamHom_eq_hom hx (coneEQObj γ hcart hfib c Fbar hFbar e).fiber
      change (αtilde.app (c.q.obj ((γ.app obj0).toFunctor.obj e))).hom
          (coneEQObj γ hcart hfib c Fbar hFbar e).fiber ≫ eqToHom _ =
        eqToHom rfl ≫ η.val.app e ≫ eqToHom rfl at h2
      simpa using h2
    · intro α' hα'
      have hw : Functor.whiskerLeft c.q (grothNatToFam α') = ηtilde.val := by
        apply NatTrans.ext; funext x
        apply smallFamHom_ext (by rfl)
        intro s
        change (Fbar.obj (c.q.obj x)).carrier at s
        set s1 := castMem (c_q_Fbar_carrier γ hcart hfib c Fbar hFbar x) s
        have hp := grothObj_eq_coneEQObj γ hcart hfib c Fbar hFbar x s
        have hnat : α'.app (coneEQObj γ hcart hfib c Fbar hFbar s1.1) = η.val.app s1.1 :=
          NatTrans.congr_app hα' s1.1
        change α'.app ⟨c.q.obj x, s⟩ ≫ eqToHom rfl =
          eqToHom (congrArg G₁.obj hp) ≫ η.val.app s1.1 ≫ eqToHom (congrArg G₂.obj hp).symm
        have hstep : ∀ (p q : GrothObj Fbar) (hpq : p = q),
            α'.app p = eqToHom (congrArg G₁.obj hpq) ≫ α'.app q ≫
              eqToHom (congrArg G₂.obj hpq).symm := by
          intro p q hpq; subst hpq; simp
        rw [← hnat, eqToHom_refl, Category.comp_id]
        exact hstep _ _ hp
      have heq := hαtilde_uniq (grothNatToFam α') hw
      calc α' = famNatToGroth (grothNatToFam α') rfl := (famNatToGroth_grothNatToFam α').symm
        _ = famNatToGroth αtilde hπ := by cases heq; rfl

end GrothCone

end MainConstruction

end OMA.P_mo_500399

open CategoryTheory OMA.S_mo_500399 OMA.P_mo_500399

theorem OMA.solution : type_of% @OMA.S_mo_500399.main := by
  intro D' D γ hcart hfib C' C c' c hC' hC u hu
  obtain ⟨Fbar, hFbar, _⟩ := hC.1 (SmallSetCat (U0 D')) (coneF γ hcart hfib)
  let Fbar0 : C ⥤ SmallSetObj (U0 D') := Fbar
  have hFbar0 : whiskerCone c Fbar0 = coneF γ hcart hfib := hFbar
  have hE : IsPseudoCodescent D' (GrothCat Fbar0) (coneE γ hcart hfib c Fbar0 hFbar0) :=
    groth_isPseudoCodescent γ hcart hfib c Fbar0 hFbar0 hC
  obtain ⟨k, hk, _⟩ := hC'.1 (GrothCat Fbar0) (coneE γ hcart hfib c Fbar0 hFbar0)
  obtain ⟨kInv, hkInv, _⟩ := hE.1 C' c'
  have hk₁ : k ⋙ kInv = 𝟭 C' := by
    obtain ⟨_, _, huniq⟩ := hC'.1 C' c'
    have h1 : whiskerCone c' (k ⋙ kInv) = c' := by rw [← whiskerCone_comp, hk, hkInv]
    exact (huniq _ h1).trans (huniq _ (whiskerCone_id c')).symm
  have hk₂ : kInv ⋙ k = 𝟭 (GrothCat Fbar0) := by
    obtain ⟨_, _, huniq⟩ := hE.1 (GrothCat Fbar0) (coneE γ hcart hfib c Fbar0 hFbar0)
    have h1 : whiskerCone (coneE γ hcart hfib c Fbar0 hFbar0) (kInv ⋙ k) =
        coneE γ hcart hfib c Fbar0 hFbar0 := by rw [← whiskerCone_comp, hkInv, hk]
    exact (huniq _ h1).trans (huniq _ (whiskerCone_id _)).symm
  have hku : k ⋙ grothProjCat Fbar0 = u := by
    obtain ⟨_, _, huniq⟩ := hC'.1 C (whiskerCone c' u)
    have h1 : whiskerCone c' (k ⋙ grothProjCat Fbar0) = whiskerCone c' u := by
      rw [← whiskerCone_comp c' k (grothProjCat Fbar0), hk]
      have hindE := coneE_isInducedFun γ hcart hfib c Fbar0 hFbar0
      apply psCodescentCone_ext (hindE.1.trans hu.1.symm)
      intro z
      change (grothProjCat Fbar0).map ((coneE γ hcart hfib c Fbar0 hFbar0).θ.hom.app z) =
        eqToHom _ ≫ u.map (c'.θ.hom.app z) ≫ eqToHom _
      have hE_z := hindE.2 z (nat_d1_obj γ z) (nat_d0_obj γ z).symm hindE.1
      have hu_z := hu.2 z (nat_d1_obj γ z) (nat_d0_obj γ z).symm hu.1
      rw [hE_z, hu_z]
      simp only [Category.assoc, eqToHom_comp_eqToHom_comp, eqToHom_trans]
      exact eqToHom_sandwich2 (c.θ.hom.app ((γ.app obj1).toFunctor.obj z)) _ _ _ _ _ _
    exact (huniq _ h1).trans (huniq _ rfl).symm
  rw [← hku]
  exact isDiscreteOpfibration_comp_iso hk₁ hk₂ (grothProj_isDiscreteOpfibration Fbar0)
