import OMAStatements.S_mo_306648
import Mathlib

open CategoryTheory

abbrev Dop := SimplexCategoryᵒᵖ

lemma hmap {A B : Type} [SmallCategory A] [SmallCategory B] {F G : A ⥤ B} (h : F = G)
    {x y : A} (f : x ⟶ y) : HEq (F.map f) (G.map f) := by
  subst h
  rfl

lemma hmap2 {A B : Type} [SmallCategory A] [SmallCategory B] (E : (A ⥤ A) ⥤ B)
    {P P' Q Q' : A ⥤ A} (hP : P = P') (hQ : Q = Q') (f : P ⟶ Q) (g : P' ⟶ Q')
    (h : ∀ d, HEq (f.app d) (g.app d)) : HEq (E.map f) (E.map g) := by
  subst hP hQ
  have : f = g := NatTrans.ext (funext fun d => eq_of_heq (h d))
  subst this
  rfl

lemma unit_comm {C : Type} [SmallCategory C] (N : C ⥤ C) (hN : N = 𝟭 C) (x : C) (η : N ⟶ N)
    (f g : x ⟶ x) (h : HEq (η.app x) f) : g ≫ f = f ≫ g := by
  subst hN
  obtain rfl := eq_of_heq h
  exact η.naturality g

lemma no_unit (M : Dop ⥤ Dop ⥤ Dop) (c : Dop) (hL : M.obj c = 𝟭 Dop)
    (ρ : ∀ a, (M.obj a).obj c = a)
    (R : ∀ (a b : Dop) (x : a ⟶ b), HEq ((M.map x).app c) x) : False := by
  let f0 : c ⟶ c := (SimplexCategory.const c.unop c.unop 0).op
  let g0 : c ⟶ c := (SimplexCategory.const c.unop c.unop (Fin.last _)).op
  have h0 : Fin.last c.unop.len = 0 :=
    congrArg (fun h : c ⟶ c => h.unop.toOrderHom 0)
      (unit_comm (M.obj c) hL c (M.map f0) f0 g0 (R _ _ f0))
  have hc : c.unop.len = 0 := congrArg Fin.val h0
  have lam : ∀ b, (M.obj c).obj b = b := fun b => Functor.congr_obj hL b
  have L : ∀ {a b : Dop} (f : a ⟶ b),
      (M.obj c).map f = eqToHom (lam a) ≫ f ≫ eqToHom (lam b).symm :=
    fun f => Functor.congr_hom hL f
  have R' : ∀ (a b : Dop) (x : a ⟶ b),
      (M.map x).app c = eqToHom (ρ a) ≫ x ≫ eqToHom (ρ b).symm :=
    fun a b x => (conj_eqToHom_iff_heq ((M.map x).app c) x (ρ a) (ρ b)).2 (R a b x)
  let a : Dop := Opposite.op (SimplexCategory.mk 1)
  let t : c ⟶ a := (SimplexCategory.const a.unop c.unop 0).op
  have one : ∀ f : c ⟶ c, f = 𝟙 c := fun f => by
    have : Subsingleton (Fin (c.unop.len + 1)) :=
      ⟨fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim _ _
  let p1 : a ⟶ (M.obj a).obj a := eqToHom (ρ a).symm ≫ (M.obj a).map t
  let p2 : a ⟶ (M.obj a).obj a := eqToHom (lam a).symm ≫ (M.map t).app a
  let q : (a ⟶ c) → (a ⟶ c) → ((M.obj a).obj a ⟶ c) :=
    fun x y => (M.map x).app a ≫ (M.obj c).map y ≫ eqToHom (lam c)
  have e1 : ∀ x y, p1 ≫ q x y = x := fun x y => by
    simp only [p1, q, Category.assoc]
    rw [(M.map x).naturality_assoc, ← (M.obj c).map_comp_assoc, one (t ≫ y),
      CategoryTheory.Functor.map_id, Category.id_comp, R' _ _ x]
    simp
  have e2 : ∀ x y, p2 ≫ q x y = y := fun x y => by
    simp only [p2, q, Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← M.map_comp, one (t ≫ x), M.map_id, NatTrans.id_app,
      Category.id_comp, L y]
    simp
  let x : Fin 2 → (a ⟶ c) := fun i => (SimplexCategory.const c.unop a.unop i).op
  let r := fun i j : Fin 2 => (q (x i) (x j)).unop.toOrderHom 0
  have h1 : ∀ i j : Fin 2, p1.unop.toOrderHom (r i j) = i := fun i j =>
    congrArg (fun h : a ⟶ c => h.unop.toOrderHom 0) (e1 (x i) (x j))
  have h2 : ∀ i j : Fin 2, p2.unop.toOrderHom (r i j) = j := fun i j =>
    congrArg (fun h : a ⟶ c => h.unop.toOrderHom 0) (e2 (x i) (x j))
  rcases le_total (r 0 1) (r 1 0) with h | h
  · have := p2.unop.toOrderHom.monotone h
    rw [h2, h2] at this
    exact absurd (show (1 : Fin 2) ≤ 0 from this) (by decide)
  · have := p1.unop.toOrderHom.monotone h
    rw [h1, h1] at this
    exact absurd (show (1 : Fin 2) ≤ 0 from this) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_306648.main := by
  rintro ⟨⟨F, ε, δ, ca, hl, hr⟩, h⟩
  change F = _ at h
  subst h
  let e : ∀ (X : Type) [SmallCategory X], (Dop ⥤ X) ⥤ X :=
    fun X _ => (ε.app (Cat.of X)).toFunctor
  have nat : ∀ (X Y : Type) [SmallCategory X] [SmallCategory Y] (H : X ⥤ Y),
      (Functor.whiskeringRight Dop X Y).obj H ⋙ e Y = e X ⋙ H :=
    fun X Y _ _ H => congrArg Cat.Hom.toFunctor (ε.naturality H.toCatHom)
  let M : Dop ⥤ Dop ⥤ Dop := (δ.app (Cat.of Dop)).toFunctor.obj (𝟭 Dop)
  let c : Dop := (e Dop).obj (𝟭 Dop)
  have ob : ∀ P : Dop ⥤ Dop, (e Dop).obj P = P.obj c :=
    fun P => Functor.congr_obj (nat Dop Dop P) (𝟭 Dop)
  have hR : M ⋙ e Dop = 𝟭 Dop := by
    have h3 := congrArg (fun k : OMA.S_mo_306648.T.obj (Cat.of Dop) ⟶
      OMA.S_mo_306648.T.obj (Cat.of Dop) => k.toFunctor.obj (𝟭 Dop)) (hr (Cat.of Dop))
    exact h3
  have hL : M.obj c = 𝟭 Dop := by
    have h3 := congrArg (fun k : OMA.S_mo_306648.T.obj (Cat.of Dop) ⟶
      OMA.S_mo_306648.T.obj (Cat.of Dop) => k.toFunctor.obj (𝟭 Dop)) (hl (Cat.of Dop))
    exact (Functor.congr_obj (nat Dop (Dop ⥤ Dop) M) (𝟭 Dop)).symm.trans h3
  have ev : ∀ (P Q : Dop ⥤ Dop) (α : P ⟶ Q), HEq ((e Dop).map α) (α.app c) := by
    intro P Q α
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    let i : Fin 2 → (Dop ⥤ Dop × Fin 2) :=
      fun k => (𝟭 Dop).prod' ((Functor.const Dop).obj k)
    let β : i 0 ⟶ i 1 :=
      NatTrans.prod' (𝟙 (𝟭 Dop)) ((Functor.const Dop).map (homOfLE h01))
    let H : Dop × Fin 2 ⥤ Dop :=
      (𝟭 Dop).prod (ComposableArrows.mk₁ α) ⋙ evaluationUncurried Dop Dop
    have Hm : ∀ d : Dop,
        H.map ((𝟙 d, homOfLE h01) : (d, (0 : Fin 2)) ⟶ (d, 1)) = α.app d := fun d => by
      change P.map (𝟙 d) ≫ α.app d = α.app d
      simp
    have hP : i 0 ⋙ H = P := CategoryTheory.Functor.hext (fun _ => rfl)
      (fun x y f => heq_of_eq (Category.comp_id (P.map f)))
    have hQ : i 1 ⋙ H = Q := CategoryTheory.Functor.hext (fun _ => rfl)
      (fun x y f => heq_of_eq (Category.comp_id (Q.map f)))
    have ob' : ∀ k, (e (Dop × Fin 2)).obj (i k) = (c, k) :=
      fun k => Functor.congr_obj (nat Dop (Dop × Fin 2) (i k)) (𝟭 Dop)
    have aux : ∀ (u v : Dop × Fin 2) (w : u ⟶ v), u = (c, 0) → v = (c, 1) →
        HEq w.1 (𝟙 c) → HEq (H.map w) (α.app c) := by
      intro u v w hu hv h1
      subst hu hv
      have hw : w = ((𝟙 c, homOfLE h01) : (c, (0 : Fin 2)) ⟶ (c, 1)) :=
        Prod.ext (eq_of_heq h1) (Subsingleton.elim _ _)
      rw [hw]
      exact heq_of_eq (Hm c)
    have h2 : HEq ((e Dop).map (𝟙 (𝟭 Dop))) ((e (Dop × Fin 2)).map β).1 :=
      hmap (nat (Dop × Fin 2) Dop (CategoryTheory.Prod.fst Dop (Fin 2))) β
    have h1 := h2.symm.trans (heq_of_eq ((e Dop).map_id (𝟭 Dop)))
    exact (hmap2 (e Dop) hP hQ (Functor.whiskerRight β H) α
      (fun d => heq_of_eq (Hm d))).symm.trans
        ((hmap (nat (Dop × Fin 2) Dop H) β).trans
          (aux _ _ ((e (Dop × Fin 2)).map β) (ob' 0) (ob' 1) h1))
  exact no_unit M c hL (fun a => (ob (M.obj a)).symm.trans (Functor.congr_obj hR a))
    (fun a b x => (ev _ _ (M.map x)).symm.trans (hmap hR x))
