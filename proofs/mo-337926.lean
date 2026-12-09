import OMAStatements.S_mo_337926

open CategoryTheory

namespace OMA.P_mo_337926

open OMA.S_mo_337926

/-! ## Section 1: 3-Cocycle Identities on `Circle` -/

lemma circle_ne_zero (x : Circle) : (x : ℂ) ≠ 0 := by
  intro h
  have hx : (x : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := x.2
  rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
  norm_num at hx

def cVal (x : Circle) : ℂ := x

lemma cVal_mul (x y : Circle) : cVal (x * y) = cVal x * cVal y := rfl

lemma cVal_one : cVal 1 = 1 := rfl

lemma circle_coe_mul (x y : Circle) : ((x * y : Circle) : ℂ) = (x : ℂ) * (y : ℂ) := rfl

lemma circle_coe_one : ((1 : Circle) : ℂ) = 1 := rfl

lemma circle_coe_inv (x : Circle) : ((x⁻¹ : Circle) : ℂ) = (x : ℂ)⁻¹ := by
  have h : (x : ℂ) * ((x⁻¹ : Circle) : ℂ) = 1 := by
    rw [← circle_coe_mul, mul_inv_cancel, circle_coe_one]
  exact eq_inv_of_mul_eq_one_right h

noncomputable def nuCocycle {G : Type} [Group G] (α : NormalizedThreeCocycle G) (g h : G) :
    Circle :=
  (α.toFun h h⁻¹ g⁻¹)⁻¹ * α.toFun g h (h⁻¹ * g⁻¹)

lemma muCocycle_coboundary {G : Type} [Group G] (α : NormalizedThreeCocycle G) (g h l : G) :
    ((muCocycle α (g * h) l)⁻¹ * (muCocycle α g h)⁻¹ *
      α.toFun g h l * (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ : Circle) =
      (muCocycle α g (h * l))⁻¹ * (muCocycle α h l)⁻¹ := by
  have h1 : (α.toFun g h l : ℂ) * α.toFun g⁻¹ (g * h) l * α.toFun g⁻¹ g h =
      α.toFun g⁻¹ g (h * l) := by
    have := congrArg Subtype.val (α.cocycle g⁻¹ g h l)
    simpa only [circle_coe_mul, inv_mul_cancel, α.one_left, circle_coe_one, one_mul] using this
  have h2 : (α.toFun g⁻¹ (g * h) l : ℂ) * α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h) =
      α.toFun (h⁻¹ * g⁻¹) (g * h) l * α.toFun h⁻¹ g⁻¹ (g * h * l) := by
    have := congrArg Subtype.val (α.cocycle h⁻¹ g⁻¹ (g * h) l)
    have hmul : g⁻¹ * (g * h) = h := inv_mul_cancel_left g h
    simpa only [circle_coe_mul, hmul, mul_assoc] using this
  have h3 : (α.toFun h⁻¹ g⁻¹ (g * h * l) : ℂ) * α.toFun l⁻¹ (h⁻¹ * g⁻¹) (g * h * l) *
      α.toFun l⁻¹ h⁻¹ g⁻¹ =
      α.toFun (l⁻¹ * h⁻¹) g⁻¹ (g * h * l) * α.toFun l⁻¹ h⁻¹ (h * l) := by
    have := congrArg Subtype.val (α.cocycle l⁻¹ h⁻¹ g⁻¹ (g * h * l))
    have hmul : g⁻¹ * (g * h * l) = h * l := by
      rw [mul_assoc, inv_mul_cancel_left]
    simpa only [circle_coe_mul, hmul] using this
  apply Subtype.ext
  simp only [muCocycle, mul_inv_rev, inv_inv, circle_coe_mul, circle_coe_inv]
  have hne := circle_ne_zero
  field_simp [hne]
  have hcancel1 : (α.toFun g⁻¹ (g * h) l : ℂ) ≠ 0 := hne _
  have hcancel2 : (α.toFun h⁻¹ g⁻¹ (g * h * l) : ℂ) ≠ 0 := hne _
  -- Re-express using `h1`, `h2`, `h3` directly without squaring `α(g⁻¹, gh, l)`:
  have h12 : (α.toFun g h l : ℂ) * α.toFun g⁻¹ g h *
      (α.toFun (h⁻¹ * g⁻¹) (g * h) l * α.toFun h⁻¹ g⁻¹ (g * h * l)) =
      α.toFun g⁻¹ g (h * l) * (α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h)) := by
    apply mul_right_cancel₀ hcancel1
    calc ((α.toFun g h l : ℂ) * α.toFun g⁻¹ g h *
            (α.toFun (h⁻¹ * g⁻¹) (g * h) l * α.toFun h⁻¹ g⁻¹ (g * h * l))) *
            α.toFun g⁻¹ (g * h) l
        = ((α.toFun g h l : ℂ) * α.toFun g⁻¹ (g * h) l * α.toFun g⁻¹ g h) *
            (α.toFun (h⁻¹ * g⁻¹) (g * h) l * α.toFun h⁻¹ g⁻¹ (g * h * l)) := by ring
      _ = α.toFun g⁻¹ g (h * l) *
            ((α.toFun g⁻¹ (g * h) l : ℂ) * α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h)) := by
            rw [h1, ← h2]
      _ = (α.toFun g⁻¹ g (h * l) * (α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h))) *
            α.toFun g⁻¹ (g * h) l := by ring
  have h123 : (α.toFun g h l : ℂ) * α.toFun g⁻¹ g h * α.toFun (h⁻¹ * g⁻¹) (g * h) l *
      (α.toFun (l⁻¹ * h⁻¹) g⁻¹ (g * h * l) * α.toFun l⁻¹ h⁻¹ (h * l)) =
      α.toFun g⁻¹ g (h * l) * α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h) *
        (α.toFun l⁻¹ (h⁻¹ * g⁻¹) (g * h * l) * α.toFun l⁻¹ h⁻¹ g⁻¹) := by
    apply mul_right_cancel₀ hcancel2
    calc ((α.toFun g h l : ℂ) * α.toFun g⁻¹ g h * α.toFun (h⁻¹ * g⁻¹) (g * h) l *
            (α.toFun (l⁻¹ * h⁻¹) g⁻¹ (g * h * l) * α.toFun l⁻¹ h⁻¹ (h * l))) *
            α.toFun h⁻¹ g⁻¹ (g * h * l)
        = ((α.toFun g h l : ℂ) * α.toFun g⁻¹ g h *
            (α.toFun (h⁻¹ * g⁻¹) (g * h) l * α.toFun h⁻¹ g⁻¹ (g * h * l))) *
            (α.toFun (l⁻¹ * h⁻¹) g⁻¹ (g * h * l) * α.toFun l⁻¹ h⁻¹ (h * l)) := by ring
      _ = (α.toFun g⁻¹ g (h * l) * (α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h))) *
            ((α.toFun h⁻¹ g⁻¹ (g * h * l) : ℂ) * α.toFun l⁻¹ (h⁻¹ * g⁻¹) (g * h * l) *
              α.toFun l⁻¹ h⁻¹ g⁻¹) := by rw [h12, ← h3]
      _ = (α.toFun g⁻¹ g (h * l) * α.toFun h⁻¹ h l * α.toFun h⁻¹ g⁻¹ (g * h) *
            (α.toFun l⁻¹ (h⁻¹ * g⁻¹) (g * h * l) * α.toFun l⁻¹ h⁻¹ g⁻¹)) *
            α.toFun h⁻¹ g⁻¹ (g * h * l) := by ring
  rw [← mul_assoc] at *
  linear_combination h123

lemma mu_nu_gamma_identity {G : Type} [Group G] (α : NormalizedThreeCocycle G) (g h : G) :
    ((muCocycle α g h)⁻¹ * nuCocycle α g h * gammaCocycle α g * gammaCocycle α h : Circle) =
      gammaCocycle α (g * h) := by
  have h1 : (α.toFun g⁻¹ g h : ℂ) * α.toFun g g⁻¹ g = α.toFun g g⁻¹ (g * h) := by
    have := congrArg Subtype.val (α.cocycle g g⁻¹ g h)
    simpa only [circle_coe_mul, inv_mul_cancel, mul_inv_cancel, α.one_left, α.one_mid,
      circle_coe_one, one_mul, mul_one] using this
  have h2 : (α.toFun h⁻¹ g⁻¹ (g * h) : ℂ) * α.toFun h (h⁻¹ * g⁻¹) (g * h) *
      α.toFun h h⁻¹ g⁻¹ = α.toFun h h⁻¹ h := by
    have := congrArg Subtype.val (α.cocycle h h⁻¹ g⁻¹ (g * h))
    have hm2 : g⁻¹ * (g * h) = h := inv_mul_cancel_left g h
    simpa only [circle_coe_mul, mul_inv_cancel, hm2, α.one_left, circle_coe_one, one_mul] using this
  have h3 : (α.toFun h (h⁻¹ * g⁻¹) (g * h) : ℂ) * α.toFun g g⁻¹ (g * h) *
      α.toFun g h (h⁻¹ * g⁻¹) = α.toFun (g * h) (h⁻¹ * g⁻¹) (g * h) := by
    have := congrArg Subtype.val (α.cocycle g h (h⁻¹ * g⁻¹) (g * h))
    have hm1 : h * (h⁻¹ * g⁻¹) = g⁻¹ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hm2 : (h⁻¹ * g⁻¹) * (g * h) = 1 := by group
    simpa only [circle_coe_mul, hm1, hm2, α.one_right, circle_coe_one, mul_one] using this
  apply Subtype.ext
  simp only [muCocycle, nuCocycle, gammaCocycle, mul_inv_rev, inv_inv,
    circle_coe_mul, circle_coe_inv]
  have hne := circle_ne_zero
  field_simp [hne]
  have hc1 : (α.toFun h (h⁻¹ * g⁻¹) (g * h) : ℂ) ≠ 0 := hne _
  apply mul_right_cancel₀ hc1
  calc ((α.toFun g⁻¹ g h : ℂ) * α.toFun g h (h⁻¹ * g⁻¹) * α.toFun g g⁻¹ g * α.toFun h h⁻¹ h) *
        α.toFun h (h⁻¹ * g⁻¹) (g * h)
      = ((α.toFun g⁻¹ g h : ℂ) * α.toFun g g⁻¹ g) * α.toFun g h (h⁻¹ * g⁻¹) *
          α.toFun h (h⁻¹ * g⁻¹) (g * h) * α.toFun h h⁻¹ h := by ring
    _ = ((α.toFun h (h⁻¹ * g⁻¹) (g * h) : ℂ) * α.toFun g g⁻¹ (g * h) *
          α.toFun g h (h⁻¹ * g⁻¹)) * α.toFun h h⁻¹ h := by rw [h1]; ring
    _ = α.toFun (g * h) (h⁻¹ * g⁻¹) (g * h) *
          ((α.toFun h⁻¹ g⁻¹ (g * h) : ℂ) * α.toFun h (h⁻¹ * g⁻¹) (g * h) *
            α.toFun h h⁻¹ g⁻¹) := by rw [h3, ← h2]
    _ = (α.toFun (g * h) (h⁻¹ * g⁻¹) (g * h) *
          (α.toFun h⁻¹ g⁻¹ (g * h) * α.toFun h h⁻¹ g⁻¹)) *
          α.toFun h (h⁻¹ * g⁻¹) (g * h) := by ring
    _ = _ := by ring

/-! ## Section 2: Part (1) — Diagonal Pentagon, `coevModIso` Coherence, and `evCoevAct` Group Law -/

lemma eqToHom_act_nat {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) {x y : G} (h : x = y) {X Y : VecCat M.I} (f : X ⟶ Y) :
    (M.act x).map f ≫ eqToHom (congrArg (fun z => (M.act z).obj Y) h) =
      eqToHom (congrArg (fun z => (M.act z).obj X) h) ≫ (M.act y).map f := by
  subst h; simp

lemma eqToIso_act_hom_app {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) {x y : G} (h : x = y) (X : VecCat M.I) :
    (eqToIso (congrArg M.act h)).hom.app X =
      eqToHom (congrArg (fun z => (M.act z).obj X) h) := by
  subst h; rfl

lemma eqToIso_act_inv_app {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) {x y : G} (h : x = y) (X : VecCat M.I) :
    (eqToIso (congrArg M.act h)).inv.app X =
      eqToHom (congrArg (fun z => (M.act z).obj X) h.symm) := by
  subst h; rfl

lemma mulIso_hom_app_congr {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) {a a' b b' : G} (ha : a = a') (hb : b = b') (X : VecCat M.I) :
    (M.mulIso a b).hom.app X =
      eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg₂ (· * ·) ha hb)) ≫
        (M.mulIso a' b').hom.app X ≫
        eqToHom (by subst ha; subst hb; rfl) := by
  subst ha; subst hb; simp

lemma diagMulIso_hom_app {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g h : G) (F : VecCat M.I ⥤ VecCat M.I) (X : VecCat M.I) :
    (diagMulIso M g h F).hom.app X =
      cVal (muCocycle α g h)⁻¹ •
        ((M.act (g * h)).map (F.map
            (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
              (M.mulIso h⁻¹ g⁻¹).hom.app X)) ≫
          (M.mulIso g h).hom.app (F.obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) := by
  rw [← eqToIso_act_hom_app M (mul_inv_rev g h) X]
  rfl

lemma diagMulIso_pentagon {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g h l : G) (F : VecCat M.I ⥤ VecCat M.I)
    [F.Additive] [F.Linear ℂ] (X : VecCat M.I) :
    (diagMulIso M (g * h) l F).hom.app X ≫
        (diagMulIso M g h (diagAct M l F)).hom.app X =
      eqToHom (congrArg (fun x => (diagAct M x F).obj X) (mul_assoc g h l)) ≫
        (diagMulIso M g (h * l) F).hom.app X ≫
        (M.act g).map ((diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X)) := by
  -- Move the inner F-morphisms to the left and outer mulIso morphisms to the right on both sides.
  -- First reduce the inner composite on the LHS using M.pentagon l⁻¹ h⁻¹ g⁻¹.
  have hInner_lhs :
      (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev (g * h) l)) ≫
          (M.mulIso l⁻¹ (g * h)⁻¹).hom.app X) ≫
        (M.act l⁻¹).map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
            (M.mulIso h⁻¹ g⁻¹).hom.app X) =
      cVal (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ •
        (eqToHom (congrArg (fun z => (M.act z).obj X) (by group)) ≫
          (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
          (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X)) := by
    have hp := M.pentagon l⁻¹ h⁻¹ g⁻¹ X
    have hmul_rev : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
    have h1 : (M.mulIso l⁻¹ (g * h)⁻¹).hom.app X ≫
        (M.act l⁻¹).map (eqToHom (congrArg (fun z => (M.act z).obj X) hmul_rev)) =
        eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg (l⁻¹ * ·) hmul_rev)) ≫
          (M.mulIso l⁻¹ (h⁻¹ * g⁻¹)).hom.app X := by
      generalize (g * h)⁻¹ = y at hmul_rev ⊢
      subst hmul_rev; simp
    rw [(M.act l⁻¹).map_comp, ← Category.assoc (eqToHom _), Category.assoc (eqToHom _),
      ← Category.assoc ((M.mulIso l⁻¹ (g * h)⁻¹).hom.app X), h1,
      ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _), eqToHom_trans,
      Category.assoc, Category.assoc]
    -- Use `hp` to invert the scalar `α(l⁻¹, h⁻¹, g⁻¹)` on the inner composite.
    have hp' : (M.mulIso l⁻¹ (h⁻¹ * g⁻¹)).hom.app X ≫
        (M.act l⁻¹).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) =
        cVal (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ •
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc l⁻¹ h⁻¹ g⁻¹).symm) ≫
            (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
            (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X)) := by
      rw [hp, Linear.comp_smul, smul_smul]
      have hsc : cVal (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ * (α.toFun l⁻¹ h⁻¹ g⁻¹ : ℂ) = 1 := by
        change cVal (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ * cVal (α.toFun l⁻¹ h⁻¹ g⁻¹) = 1
        rw [← cVal_mul, inv_mul_cancel, cVal_one]
      rw [hsc, one_smul, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hp', Linear.comp_smul, ← Category.assoc, eqToHom_trans]
  have hInner_rhs :
      eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg Inv.inv (mul_assoc g h l))) ≫
        (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g (h * l))) ≫
          (M.mulIso (h * l)⁻¹ g⁻¹).hom.app X) ≫
        (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_rev h l)) ≫
          (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X)) =
      eqToHom (congrArg (fun z => (M.act z).obj X) (by group)) ≫
        (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
        (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X) := by
    have hmul_rev : (h * l)⁻¹ = l⁻¹ * h⁻¹ := mul_inv_rev h l
    have h2 : (M.mulIso (h * l)⁻¹ g⁻¹).hom.app X ≫
        eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) hmul_rev) =
        eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg (· * g⁻¹) hmul_rev)) ≫
          (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X := by
      generalize (h * l)⁻¹ = y at hmul_rev ⊢
      subst hmul_rev; simp
    simp only [← Category.assoc]
    rw [Category.assoc _ ((M.mulIso (h * l)⁻¹ g⁻¹).hom.app X) (eqToHom _), h2]
    simp only [← Category.assoc, eqToHom_trans]
  -- Simplify LHS morphism using naturality of `M.mulIso (g * h) l`
  have hLHS_morph :
      ((M.act ((g * h) * l)).map (F.map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev (g * h) l)) ≫
            (M.mulIso l⁻¹ (g * h)⁻¹).hom.app X)) ≫
        (M.mulIso (g * h) l).hom.app (F.obj ((M.act l⁻¹).obj ((M.act (g * h)⁻¹).obj X)))) ≫
      ((M.act (g * h)).map ((diagAct M l F).map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
            (M.mulIso h⁻¹ g⁻¹).hom.app X)) ≫
        (M.mulIso g h).hom.app ((diagAct M l F).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) =
      cVal (α.toFun g h l * (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹) •
        (eqToHom (congrArg (fun z => (M.act z).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)))
            (mul_assoc g h l)) ≫
          (M.act (g * (h * l))).map (F.map
            (eqToHom (congrArg (fun z => (M.act z).obj X) (by group)) ≫
              (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
              (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))) ≫
          (M.mulIso g (h * l)).hom.app _ ≫
          (M.act g).map ((M.mulIso h l).hom.app _)) := by
    dsimp only [diagAct, Functor.comp_obj, Functor.comp_map]
    have hnat := (M.mulIso (g * h) l).hom.naturality
      (F.map ((M.act l⁻¹).map
        (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
          (M.mulIso h⁻¹ g⁻¹).hom.app X)))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [Category.assoc, ← Category.assoc ((M.mulIso (g * h) l).hom.app _), ← hnat,
      ← Category.assoc, ← Category.assoc ((M.act ((g * h) * l)).map _),
      ← (M.act ((g * h) * l)).map_comp, ← F.map_comp, hInner_lhs]
    rw [F.map_smul, (M.act ((g * h) * l)).map_smul, Linear.smul_comp, Linear.smul_comp,
      Category.assoc, M.pentagon g h l, Linear.comp_smul, smul_smul]
    have hsc : cVal (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹ * (α.toFun g h l : ℂ) =
        cVal (α.toFun g h l * (α.toFun l⁻¹ h⁻¹ g⁻¹)⁻¹) := by
      rw [mul_comm]; rfl
    rw [hsc]
    congr 1
    rw [← Category.assoc, eqToHom_act_nat M (mul_assoc g h l), Category.assoc]
  -- Simplify RHS morphism using naturality of `M.mulIso g (h * l)` and `eqToHom`
  have hRHS_morph :
      eqToHom (congrArg (fun x => (diagAct M x F).obj X) (mul_assoc g h l)) ≫
        ((M.act (g * (h * l))).map (F.map
            (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g (h * l))) ≫
              (M.mulIso (h * l)⁻¹ g⁻¹).hom.app X)) ≫
          (M.mulIso g (h * l)).hom.app _) ≫
        (M.act g).map
          ((M.act (h * l)).map (F.map
              (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_rev h l)) ≫
                (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))) ≫
            (M.mulIso h l).hom.app _) =
      eqToHom (congrArg (fun z => (M.act z).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)))
          (mul_assoc g h l)) ≫
        (M.act (g * (h * l))).map (F.map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (by group)) ≫
            (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
            (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))) ≫
        (M.mulIso g (h * l)).hom.app _ ≫
        (M.act g).map ((M.mulIso h l).hom.app _) := by
    have heq_diag : ∀ {x y : G} (hxy : x = y),
        eqToHom (congrArg (fun z => (diagAct M z F).obj X) hxy) =
          eqToHom (congrArg (fun z => (M.act z).obj (F.obj ((M.act x⁻¹).obj X))) hxy) ≫
            (M.act y).map (F.map (eqToHom (congrArg (fun z => (M.act z).obj X)
              (congrArg Inv.inv hxy)))) := by
      intro x y hxy; subst hxy
      rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, F.map_id, (M.act x).map_id, Category.id_comp]
      rfl
    rw [heq_diag (mul_assoc g h l), (M.act g).map_comp]
    let m1 : (M.act (g * (h * l))).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)) ⟶
        (M.act (g * (h * l))).obj (F.obj ((M.act (g * (h * l))⁻¹).obj X)) :=
      (M.act (g * (h * l))).map (F.map
        (eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg Inv.inv (mul_assoc g h l)))))
    let m2 : (M.act (g * (h * l))).obj (F.obj ((M.act (g * (h * l))⁻¹).obj X)) ⟶
        (M.act (g * (h * l))).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X))) :=
      (M.act (g * (h * l))).map (F.map
        (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g (h * l))) ≫
          (M.mulIso (h * l)⁻¹ g⁻¹).hom.app X))
    let m3 : (M.act (g * (h * l))).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X))) ⟶
        (M.act (g * (h * l))).obj (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) :=
      (M.act (g * (h * l))).map (F.map
        (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_rev h l)) ≫
          (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X)))
    let e0 : (M.act ((g * h) * l)).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)) ⟶
        (M.act (g * (h * l))).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)) :=
      eqToHom (congrArg (fun z => (M.act z).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)))
        (mul_assoc g h l))
    let μ1 : (M.act (g * (h * l))).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X))) ⟶
        (M.act g).obj ((M.act (h * l)).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X)))) :=
      (M.mulIso g (h * l)).hom.app (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X)))
    let μ2 : (M.act (g * (h * l))).obj
          (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) ⟶
        (M.act g).obj ((M.act (h * l)).obj
          (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))) :=
      (M.mulIso g (h * l)).hom.app (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))
    let n3 : (M.act g).obj ((M.act (h * l)).obj
          (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X)))) ⟶
        (M.act g).obj ((M.act (h * l)).obj
          (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))) :=
      (M.act g).map ((M.act (h * l)).map (F.map
        (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_rev h l)) ≫
          (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))))
    let ν : (M.act g).obj ((M.act (h * l)).obj
          (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))) ⟶
        (M.act g).obj ((M.act h).obj ((M.act l).obj
          (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))))) :=
      (M.act g).map ((M.mulIso h l).hom.app
        (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))))
    have hnat : m3 ≫ μ2 = μ1 ≫ n3 := by
      simpa only [Functor.comp_obj, Functor.comp_map] using
        (M.mulIso g (h * l)).hom.naturality
          (F.map (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X))
            (mul_inv_rev h l)) ≫ (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X)))
    have hm123 : m1 ≫ m2 ≫ m3 =
        (M.act (g * (h * l))).map (F.map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (by group)) ≫
            (M.mulIso (l⁻¹ * h⁻¹) g⁻¹).hom.app X ≫
            (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))) := by
      dsimp only [m1, m2, m3]
      rw [← (M.act (g * (h * l))).map_comp, ← (M.act (g * (h * l))).map_comp,
        ← F.map_comp, ← F.map_comp, hInner_rhs]
    change (e0 ≫ m1) ≫ (m2 ≫ μ1) ≫ (n3 ≫ ν) = e0 ≫ _ ≫ μ2 ≫ ν
    calc (e0 ≫ m1) ≫ (m2 ≫ μ1) ≫ (n3 ≫ ν)
        = e0 ≫ m1 ≫ m2 ≫ (μ1 ≫ n3) ≫ ν := by simp only [Category.assoc]
      _ = e0 ≫ (m1 ≫ m2 ≫ m3) ≫ μ2 ≫ ν := by rw [← hnat]; simp only [Category.assoc]
      _ = _ := by rw [hm123]
  let U1 : (M.act ((g * h) * l)).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)) ⟶
      (M.act (g * h)).obj ((M.act l).obj (F.obj ((M.act l⁻¹).obj ((M.act (g * h)⁻¹).obj X)))) :=
    (M.act ((g * h) * l)).map (F.map
      (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev (g * h) l)) ≫
        (M.mulIso l⁻¹ (g * h)⁻¹).hom.app X)) ≫
      (M.mulIso (g * h) l).hom.app (F.obj ((M.act l⁻¹).obj ((M.act (g * h)⁻¹).obj X)))
  let U2 : (M.act (g * h)).obj ((M.act l).obj (F.obj ((M.act l⁻¹).obj ((M.act (g * h)⁻¹).obj X)))) ⟶
      (M.act g).obj ((M.act h).obj ((M.act l).obj
        (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))))) :=
    (M.act (g * h)).map ((diagAct M l F).map
      (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
        (M.mulIso h⁻¹ g⁻¹).hom.app X)) ≫
      (M.mulIso g h).hom.app ((diagAct M l F).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))
  let U3 : (M.act (g * (h * l))).obj (F.obj ((M.act (g * (h * l))⁻¹).obj X)) ⟶
      (M.act g).obj ((M.act (h * l)).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X)))) :=
    (M.act (g * (h * l))).map (F.map
      (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g (h * l))) ≫
        (M.mulIso (h * l)⁻¹ g⁻¹).hom.app X)) ≫
      (M.mulIso g (h * l)).hom.app (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X)))
  let U4 : (M.act (h * l)).obj (F.obj ((M.act (h * l)⁻¹).obj ((M.act g⁻¹).obj X))) ⟶
      (M.act h).obj ((M.act l).obj
        (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))) :=
    (M.act (h * l)).map (F.map
      (eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_rev h l)) ≫
        (M.mulIso l⁻¹ h⁻¹).hom.app ((M.act g⁻¹).obj X))) ≫
      (M.mulIso h l).hom.app (F.obj ((M.act l⁻¹).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))
  let E0 : (M.act ((g * h) * l)).obj (F.obj ((M.act ((g * h) * l)⁻¹).obj X)) ⟶
      (M.act (g * (h * l))).obj (F.obj ((M.act (g * (h * l))⁻¹).obj X)) :=
    eqToHom (congrArg (fun x => (diagAct M x F).obj X) (mul_assoc g h l))
  have hD1 : (diagMulIso M (g * h) l F).hom.app X = cVal (muCocycle α (g * h) l)⁻¹ • U1 :=
    diagMulIso_hom_app M (g * h) l F X
  have hD2 : (diagMulIso M g h (diagAct M l F)).hom.app X = cVal (muCocycle α g h)⁻¹ • U2 :=
    diagMulIso_hom_app M g h (diagAct M l F) X
  have hD3 : (diagMulIso M g (h * l) F).hom.app X = cVal (muCocycle α g (h * l))⁻¹ • U3 :=
    diagMulIso_hom_app M g (h * l) F X
  have hD4 : (diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X) = cVal (muCocycle α h l)⁻¹ • U4 :=
    diagMulIso_hom_app M h l F ((M.act g⁻¹).obj X)
  have hD4' : (M.act g).map ((diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X)) =
      cVal (muCocycle α h l)⁻¹ • (M.act g).map U4 := by
    rw [hD4]
    exact (M.act g).map_smul (cVal (muCocycle α h l)⁻¹) U4
  change (diagMulIso M (g * h) l F).hom.app X ≫ (diagMulIso M g h (diagAct M l F)).hom.app X =
    E0 ≫ (diagMulIso M g (h * l) F).hom.app X ≫
      (M.act g).map ((diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X))
  rw [hD1, hD2, hD3, hD4']
  change (cVal (muCocycle α (g * h) l)⁻¹ • U1) ≫ (cVal (muCocycle α g h)⁻¹ • U2) =
    E0 ≫ (cVal (muCocycle α g (h * l))⁻¹ • U3) ≫ (cVal (muCocycle α h l)⁻¹ • (M.act g).map U4)
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
    Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hL : U1 ≫ U2 = _ := hLHS_morph
  have hR : E0 ≫ U3 ≫ (M.act g).map U4 = _ := hRHS_morph
  rw [hL, hR, smul_smul]
  congr 1
  have hcb := congrArg cVal (muCocycle_coboundary α g h l)
  simp only [cVal_mul] at hcb ⊢
  linear_combination hcb

lemma coevModIso_hom_app {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (X : VecCat M.I) :
    (coevModIso M g).hom.app X =
      cVal (gammaCocycle α g) •
        ((M.mulIso g g⁻¹).inv.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel g)) ≫
          M.oneIso.inv.app X) := by
  rw [← eqToIso_act_inv_app M (mul_inv_cancel g).symm X]
  change cVal (gammaCocycle α g) •
      (((M.mulIso g g⁻¹).inv.app X ≫
        (eqToIso (congrArg M.act (mul_inv_cancel g).symm)).inv.app X) ≫
        M.oneIso.inv.app X) = _
  rw [Category.assoc]

lemma coevModIso_inv_app {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (X : VecCat M.I) :
    (coevModIso M g).inv.app X =
      cVal (gammaCocycle α g)⁻¹ •
        (M.oneIso.hom.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel g).symm) ≫
          (M.mulIso g g⁻¹).hom.app X) := by
  rw [← eqToIso_act_hom_app M (mul_inv_cancel g).symm X]
  change cVal (gammaCocycle α g)⁻¹ •
      ((M.oneIso.hom.app X ≫
        (eqToIso (congrArg M.act (mul_inv_cancel g).symm)).hom.app X) ≫
        (M.mulIso g g⁻¹).hom.app X) = _
  rw [Category.assoc]

lemma coevModIso_coherence {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g h : G) (X : VecCat M.I) :
    (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X ≫
        (M.act g).map ((coevModIso M h).hom.app ((M.act g⁻¹).obj X)) ≫
        (coevModIso M g).hom.app X =
      (coevModIso M (g * h)).hom.app X := by
  rw [diagMulIso_hom_app, coevModIso_hom_app, coevModIso_hom_app, coevModIso_hom_app]
  dsimp only [diagAct, Functor.comp_obj, Functor.id_obj, Functor.id_map]
  simp only [Linear.smul_comp, Linear.comp_smul, Functor.map_smul, smul_smul]
  -- Simplify the unscaled morphism composite via `M.pentagon h h⁻¹ g⁻¹`
  -- and `M.pentagon g h (h⁻¹ * g⁻¹)`.
  have hstep1 :
      (M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
        (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
        eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
        M.oneIso.inv.app ((M.act g⁻¹).obj X) =
      cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ •
        ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc h h⁻¹ g⁻¹).symm) ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (by rw [mul_inv_cancel, one_mul]))) := by
    have hp := M.pentagon h h⁻¹ g⁻¹ X
    -- Invert the scalar `α(h, h⁻¹, g⁻¹)` in `hp`.
    have hinv_eq :
        (M.mulIso h (h⁻¹ * g⁻¹)).hom.app X ≫
          (M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
          (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
          eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
          M.oneIso.inv.app ((M.act g⁻¹).obj X) =
        cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ •
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc h h⁻¹ g⁻¹).symm) ≫
            eqToHom (congrArg (fun z => (M.act z).obj X) (by rw [mul_inv_cancel, one_mul]))) := by
      have hA :
          (M.mulIso h (h⁻¹ * g⁻¹)).hom.app X ≫ (M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) =
          cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ •
            (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc h h⁻¹ g⁻¹).symm) ≫
              (M.mulIso (h * h⁻¹) g⁻¹).hom.app X ≫
              (M.mulIso h h⁻¹).hom.app ((M.act g⁻¹).obj X)) := by
        rw [hp, Linear.comp_smul, smul_smul]
        have hsc : cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ * (α.toFun h h⁻¹ g⁻¹ : ℂ) = 1 := by
          change cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ * cVal (α.toFun h h⁻¹ g⁻¹) = 1
          rw [← cVal_mul, inv_mul_cancel, cVal_one]
        rw [hsc, one_smul, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hmul1 : (M.mulIso (h * h⁻¹) g⁻¹).hom.app X =
          eqToHom (congrArg (fun z => (M.act z).obj X) (by rw [mul_inv_cancel, one_mul])) ≫
            M.oneIso.hom.app ((M.act g⁻¹).obj X) ≫
            eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X))
              (mul_inv_cancel h).symm) := by
        have hm := M.unit_left g⁻¹ X
        have hcongr : ∀ {a : G} (ha : a = 1),
            (M.mulIso a g⁻¹).hom.app X =
              eqToHom (congrArg (fun z => (M.act z).obj X) (by rw [ha, one_mul])) ≫
                M.oneIso.hom.app ((M.act g⁻¹).obj X) ≫
                eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) ha.symm) := by
          intro a ha; subst ha; simpa using hm
        exact hcongr (mul_inv_cancel h)
      rw [← Category.assoc ((M.mulIso h (h⁻¹ * g⁻¹)).hom.app X), hA, hmul1]
      simp only [Linear.smul_comp, Category.assoc]
      have hmid :
          M.oneIso.hom.app ((M.act g⁻¹).obj X) ≫
            eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X))
              (mul_inv_cancel h).symm) ≫
            (M.mulIso h h⁻¹).hom.app ((M.act g⁻¹).obj X) ≫
            (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
            eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
            M.oneIso.inv.app ((M.act g⁻¹).obj X) = 𝟙 _ := by
        rw [← Category.assoc ((M.mulIso h h⁻¹).hom.app _), (M.mulIso h h⁻¹).hom_inv_id_app,
          Category.id_comp, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp, M.oneIso.hom_inv_id_app]
      rw [hmid]
      dsimp only [Functor.id_obj]
      rw [Category.comp_id]
    calc (M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
          (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
          eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
          M.oneIso.inv.app ((M.act g⁻¹).obj X)
        = ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X ≫ (M.mulIso h (h⁻¹ * g⁻¹)).hom.app X) ≫
            ((M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
              (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
              eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
              M.oneIso.inv.app ((M.act g⁻¹).obj X)) := by
          rw [(M.mulIso h (h⁻¹ * g⁻¹)).inv_hom_id_app, Category.id_comp]
      _ = (M.mulIso h (h⁻¹ * g⁻¹)).inv.app X ≫
            ((M.mulIso h (h⁻¹ * g⁻¹)).hom.app X ≫
              (M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
              (M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
              eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
              M.oneIso.inv.app ((M.act g⁻¹).obj X)) := by
          simp only [Category.assoc]
      _ = _ := by rw [hinv_eq, Linear.comp_smul]
  -- Apply `(M.act g).map` and combine with `(M.mulIso g h).hom` via `M.pentagon g h (h⁻¹*g⁻¹)`.
  have hstep2 :
      (M.mulIso g h).hom.app ((M.act (h⁻¹ * g⁻¹)).obj X) ≫
        (M.act g).map ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X) =
      (α.toFun g h (h⁻¹ * g⁻¹) : ℂ) •
        ((M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc g h (h⁻¹ * g⁻¹))) ≫
          (M.mulIso g (h * (h⁻¹ * g⁻¹))).hom.app X) := by
    have hp := M.pentagon g h (h⁻¹ * g⁻¹) X
    calc (M.mulIso g h).hom.app ((M.act (h⁻¹ * g⁻¹)).obj X) ≫
          (M.act g).map ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X)
        = (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X ≫
            (((M.mulIso (g * h) (h⁻¹ * g⁻¹)).hom.app X ≫
              (M.mulIso g h).hom.app ((M.act (h⁻¹ * g⁻¹)).obj X)) ≫
              (M.act g).map ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X)) := by
          simp only [← Category.assoc, (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv_hom_id_app,
            Category.id_comp]
      _ = (α.toFun g h (h⁻¹ * g⁻¹) : ℂ) •
            ((M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X ≫
              eqToHom (congrArg (fun z => (M.act z).obj X) (mul_assoc g h (h⁻¹ * g⁻¹))) ≫
              (M.mulIso g (h * (h⁻¹ * g⁻¹))).hom.app X) := by
          rw [hp, Linear.smul_comp, Linear.comp_smul]
          congr 1
          rw [Category.assoc, Category.assoc, ← (M.act g).map_comp,
            (M.mulIso h (h⁻¹ * g⁻¹)).hom_inv_id_app, (M.act g).map_id]
          exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
  -- Assemble the full LHS unscaled morphism
  have hFull :
      ((M.act (g * h)).map
          (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
            (M.mulIso h⁻¹ g⁻¹).hom.app X) ≫
        (M.mulIso g h).hom.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) ≫
      (M.act g).map
        ((M.mulIso h h⁻¹).inv.app ((M.act g⁻¹).obj X) ≫
          eqToHom (congrArg (fun z => (M.act z).obj ((M.act g⁻¹).obj X)) (mul_inv_cancel h)) ≫
          M.oneIso.inv.app ((M.act g⁻¹).obj X)) ≫
      (M.mulIso g g⁻¹).inv.app X ≫
      eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel g)) ≫
      M.oneIso.inv.app X =
      cVal (nuCocycle α g h) •
        ((M.mulIso (g * h) (g * h)⁻¹).inv.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel (g * h))) ≫
          M.oneIso.inv.app X) := by
    have hnat_gh1 := (M.mulIso g h).hom.naturality ((M.mulIso h⁻¹ g⁻¹).hom.app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_gh1
    rw [(M.act (g * h)).map_comp, Category.assoc ((M.act (g * h)).map (eqToHom _)), hnat_gh1]
    simp only [Category.assoc]
    rw [← Category.assoc ((M.act g).map ((M.act h).map ((M.mulIso h⁻¹ g⁻¹).hom.app X))),
      ← (M.act g).map_comp, hstep1, (M.act g).map_smul, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, (M.act g).map_comp, (M.act g).map_comp]
    simp only [← Category.assoc]
    rw [Category.assoc ((M.act (g * h)).map (eqToHom _))
        ((M.mulIso g h).hom.app ((M.act (h⁻¹ * g⁻¹)).obj X))
        ((M.act g).map ((M.mulIso h (h⁻¹ * g⁻¹)).inv.app X)),
      hstep2, Linear.comp_smul, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp,
      Linear.smul_comp, Linear.smul_comp, smul_smul]
    have hnu : cVal (α.toFun h h⁻¹ g⁻¹)⁻¹ * (α.toFun g h (h⁻¹ * g⁻¹) : ℂ) =
        cVal (nuCocycle α g h) := rfl
    rw [hnu]
    congr 1
    have hcancel_g :
        (M.mulIso g (h * (h⁻¹ * g⁻¹))).hom.app X ≫
          (M.act g).map (eqToHom (congrArg (fun z => (M.act z).obj X)
            (mul_assoc h h⁻¹ g⁻¹).symm)) ≫
          (M.act g).map (eqToHom (congrArg (fun z => (M.act z).obj X)
            (by rw [mul_inv_cancel, one_mul]))) ≫
          (M.mulIso g g⁻¹).inv.app X =
        eqToHom (congrArg (fun z => (M.act z).obj X)
          (by rw [← mul_assoc h, mul_inv_cancel, one_mul])) := by
      have hgen : ∀ (y : G) (hy : y = g⁻¹),
          (M.mulIso g y).hom.app X ≫
            (M.act g).map (eqToHom (congrArg (fun z => (M.act z).obj X) hy)) ≫
            (M.mulIso g g⁻¹).inv.app X =
          eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg (g * ·) hy)) := by
        intro y hy; subst hy; simp
      rw [← Category.assoc ((M.act g).map (eqToHom _)), ← (M.act g).map_comp, eqToHom_trans]
      exact hgen (h * (h⁻¹ * g⁻¹)) (by rw [← mul_assoc, mul_inv_cancel, one_mul])
    have hcancel_gh :
        (M.act (g * h)).map
            (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h))) ≫
          (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X =
        (M.mulIso (g * h) (g * h)⁻¹).inv.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X)
            (congrArg ((g * h) * ·) (mul_inv_rev g h))) := by
      have hgen : ∀ (y : G) (hy : y = h⁻¹ * g⁻¹),
          (M.act (g * h)).map (eqToHom (congrArg (fun z => (M.act z).obj X) hy)) ≫
            (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X =
          (M.mulIso (g * h) y).inv.app X ≫
            eqToHom (congrArg (fun z => (M.act z).obj X) (congrArg ((g * h) * ·) hy)) := by
        intro y hy; subst hy; simp
      exact hgen (g * h)⁻¹ (mul_inv_rev g h)
    let p1 := congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)
    let p2 := congrArg (fun z => (M.act z).obj X) (mul_assoc g h (h⁻¹ * g⁻¹))
    let p3 := congrArg (fun z => (M.act z).obj X) (mul_assoc h h⁻¹ g⁻¹).symm
    let p4 := congrArg (fun z => (M.act z).obj X)
      (by rw [mul_inv_cancel, one_mul] : h * h⁻¹ * g⁻¹ = g⁻¹)
    let p5 := congrArg (fun z => (M.act z).obj X) (mul_inv_cancel g)
    let q1 := congrArg (fun z => (M.act z).obj X) (congrArg ((g * h) * ·) (mul_inv_rev g h))
    let q2 := congrArg (fun z => (M.act z).obj X)
      (by rw [← mul_assoc h, mul_inv_cancel, one_mul] : g * (h * (h⁻¹ * g⁻¹)) = g * g⁻¹)
    calc (((((M.act (g * h)).map (eqToHom p1) ≫
            (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X ≫ eqToHom p2 ≫
              (M.mulIso g (h * (h⁻¹ * g⁻¹))).hom.app X) ≫
            (M.act g).map (eqToHom p3)) ≫ (M.act g).map (eqToHom p4)) ≫
            (M.mulIso g g⁻¹).inv.app X) ≫ eqToHom p5 ≫ M.oneIso.inv.app X
        = ((M.act (g * h)).map (eqToHom p1) ≫ (M.mulIso (g * h) (h⁻¹ * g⁻¹)).inv.app X) ≫
            eqToHom p2 ≫
            ((M.mulIso g (h * (h⁻¹ * g⁻¹))).hom.app X ≫
              (M.act g).map (eqToHom p3) ≫ (M.act g).map (eqToHom p4) ≫
              (M.mulIso g g⁻¹).inv.app X) ≫
            eqToHom p5 ≫ M.oneIso.inv.app X := by simp only [Category.assoc]
      _ = ((M.mulIso (g * h) (g * h)⁻¹).inv.app X ≫ eqToHom q1) ≫
            eqToHom p2 ≫ eqToHom q2 ≫ eqToHom p5 ≫ M.oneIso.inv.app X := by
            rw [hcancel_gh, hcancel_g]
      _ = (M.mulIso (g * h) (g * h)⁻¹).inv.app X ≫
            (((eqToHom q1 ≫ eqToHom p2) ≫ eqToHom q2) ≫ eqToHom p5) ≫
            M.oneIso.inv.app X := by simp only [Category.assoc]
      _ = (M.mulIso (g * h) (g * h)⁻¹).inv.app X ≫
            eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel (g * h))) ≫
            M.oneIso.inv.app X := by
            rw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rw [hFull, smul_smul]
  have hsc :
      cVal (gammaCocycle α g) * cVal (gammaCocycle α h) * cVal (muCocycle α g h)⁻¹ *
          cVal (nuCocycle α g h) =
        cVal (gammaCocycle α (g * h)) := by
    have hmid := congrArg cVal (mu_nu_gamma_identity α g h)
    simp only [cVal_mul] at hmid
    linear_combination hmid
  exact congrArg (· • _) hsc

lemma evCoevAct_one {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) :
    evCoevAct M 1 = LinearMap.id := by
  ext η : 1
  apply NatTrans.ext
  funext X
  change (coevModIso M 1).inv.app X ≫ (M.act 1).map (η.app ((M.act 1⁻¹).obj X)) ≫
      (coevModIso M 1).hom.app X = η.app X
  rw [coevModIso_inv_app, coevModIso_hom_app]
  dsimp only [diagAct, Functor.comp_obj, Functor.id_obj]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, ← cVal_mul, mul_inv_cancel,
    cVal_one, one_smul]
  have hmul_1 : (M.mulIso 1 (1 : G)⁻¹).hom.app X =
      eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel (1 : G))) ≫
        (M.act 1).map (M.oneIso.hom.app X ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) inv_one.symm)) := by
    have hgen : ∀ (y : G) (hy : y = 1),
        (M.mulIso 1 y).hom.app X =
          eqToHom (congrArg (fun z => (M.act z).obj X) (by rw [hy, mul_one])) ≫
            (M.act 1).map (M.oneIso.hom.app X ≫
              eqToHom (congrArg (fun z => (M.act z).obj X) hy.symm)) := by
      intro y hy; subst hy
      simpa only [eqToHom_refl, Category.comp_id] using M.unit_right 1 X
    exact hgen (1 : G)⁻¹ inv_one
  have hmul_1_inv : (M.mulIso 1 (1 : G)⁻¹).inv.app X =
      (M.act 1).map (eqToHom (congrArg (fun z => (M.act z).obj X) inv_one) ≫
          M.oneIso.inv.app X) ≫
        eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel (1 : G)).symm) := by
    have heq : (M.mulIso 1 (1 : G)⁻¹).hom.app X ≫
        ((M.act 1).map (eqToHom (congrArg (fun z => (M.act z).obj X) inv_one) ≫
            M.oneIso.inv.app X) ≫
          eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_cancel (1 : G)).symm)) = 𝟙 _ := by
      rw [hmul_1, Category.assoc, ← Category.assoc ((M.act 1).map _), ← (M.act 1).map_comp,
        Category.assoc (M.oneIso.hom.app X), ← Category.assoc (eqToHom _) (eqToHom _),
        eqToHom_trans, eqToHom_refl, Category.id_comp, M.oneIso.hom_inv_id_app,
        (M.act 1).map_id ((𝟭 (VecCat M.I)).obj X)]
      dsimp only [Functor.id_obj]
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    calc (M.mulIso 1 (1 : G)⁻¹).inv.app X
        = (M.mulIso 1 (1 : G)⁻¹).inv.app X ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (M.mulIso 1 (1 : G)⁻¹).inv.app X ≫ ((M.mulIso 1 (1 : G)⁻¹).hom.app X ≫ _) := by
            rw [heq]
      _ = _ := by
            rw [← Category.assoc, (M.mulIso 1 (1 : G)⁻¹).inv_hom_id_app, Category.id_comp]
  rw [hmul_1, hmul_1_inv]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hu :
      (M.oneIso.hom.app X ≫ eqToHom (congrArg (fun z => (M.act z).obj X) inv_one.symm)) ≫
        η.app ((M.act 1⁻¹).obj X) ≫
        (eqToHom (congrArg (fun z => (M.act z).obj X) inv_one) ≫ M.oneIso.inv.app X) =
      η.app X := by
    have hnat := η.naturality
      (M.oneIso.hom.app X ≫ eqToHom (congrArg (fun z => (M.act z).obj X) inv_one.symm))
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
      M.oneIso.hom_inv_id_app]
    exact Category.comp_id _
  rw [← Category.assoc ((M.act 1).map _), ← (M.act 1).map_comp,
    ← Category.assoc ((M.act 1).map _), ← (M.act 1).map_comp,
    Category.assoc (M.oneIso.hom.app X ≫ eqToHom _), hu]
  have hnat1 := M.oneIso.hom.naturality (η.app X)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat1
  rw [← Category.assoc, ← hnat1, Category.assoc, ← Category.assoc (eqToHom _) (eqToHom _),
    eqToHom_trans, eqToHom_refl, Category.id_comp, M.oneIso.hom_inv_id_app]
  exact Category.comp_id _

lemma evCoevAct_mul {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g h : G) :
    evCoevAct M (g * h) = (evCoevAct M g).comp (evCoevAct M h) := by
  ext η : 1
  apply NatTrans.ext
  funext X
  change (coevModIso M (g * h)).inv.app X ≫
      (M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫
      (coevModIso M (g * h)).hom.app X =
    (coevModIso M g).inv.app X ≫
      (M.act g).map ((coevModIso M h).inv.app ((M.act g⁻¹).obj X) ≫
        (M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) ≫
        (coevModIso M h).hom.app ((M.act g⁻¹).obj X)) ≫
      (coevModIso M g).hom.app X
  let A_gh_hom : (M.act (g * h)).obj ((M.act (g * h)⁻¹).obj X) ⟶ X :=
    (coevModIso M (g * h)).hom.app X
  let A_gh_inv : X ⟶ (M.act (g * h)).obj ((M.act (g * h)⁻¹).obj X) :=
    (coevModIso M (g * h)).inv.app X
  let A_g_hom : (M.act g).obj ((M.act g⁻¹).obj X) ⟶ X := (coevModIso M g).hom.app X
  let A_g_inv : X ⟶ (M.act g).obj ((M.act g⁻¹).obj X) := (coevModIso M g).inv.app X
  let A_h_hom : (M.act h).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)) ⟶ (M.act g⁻¹).obj X :=
    (coevModIso M h).hom.app ((M.act g⁻¹).obj X)
  let A_h_inv : (M.act g⁻¹).obj X ⟶ (M.act h).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)) :=
    (coevModIso M h).inv.app ((M.act g⁻¹).obj X)
  let D_hom : (M.act (g * h)).obj ((M.act (g * h)⁻¹).obj X) ⟶
      (M.act g).obj ((M.act h).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) :=
    (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X
  let D_inv : (M.act g).obj ((M.act h).obj ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) ⟶
      (M.act (g * h)).obj ((M.act (g * h)⁻¹).obj X) :=
    (diagMulIso M g h (𝟭 (VecCat M.I))).inv.app X
  have hD_inv_hom : D_inv ≫ D_hom = 𝟙 _ := (diagMulIso M g h (𝟭 (VecCat M.I))).inv_hom_id_app X
  have hAh_inv_hom : A_h_inv ≫ A_h_hom = 𝟙 _ := (coevModIso M h).inv_hom_id_app ((M.act g⁻¹).obj X)
  have hAg_inv_hom : A_g_inv ≫ A_g_hom = 𝟙 _ := (coevModIso M g).inv_hom_id_app X
  have hAgh_hom_inv : A_gh_hom ≫ A_gh_inv = 𝟙 _ := (coevModIso M (g * h)).hom_inv_id_app X
  have hcoh : D_hom ≫ (M.act g).map A_h_hom ≫ A_g_hom = A_gh_hom :=
    coevModIso_coherence M g h X
  have hcoh_inv : A_gh_inv = A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv := by
    have hprod : (A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv) ≫ A_gh_hom = 𝟙 X := by
      rw [← hcoh]
      calc (A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv) ≫ (D_hom ≫ (M.act g).map A_h_hom ≫ A_g_hom)
          = A_g_inv ≫ (M.act g).map A_h_inv ≫ (D_inv ≫ D_hom) ≫
              (M.act g).map A_h_hom ≫ A_g_hom := by simp only [Category.assoc]
        _ = A_g_inv ≫ ((M.act g).map A_h_inv ≫ (M.act g).map A_h_hom) ≫ A_g_hom := by
              rw [hD_inv_hom, Category.id_comp, Category.assoc]
        _ = 𝟙 X := by
              rw [← (M.act g).map_comp, hAh_inv_hom, (M.act g).map_id, Category.id_comp,
                hAg_inv_hom]
    calc A_gh_inv = 𝟙 X ≫ A_gh_inv := (Category.id_comp _).symm
      _ = ((A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv) ≫ A_gh_hom) ≫ A_gh_inv := by rw [hprod]
      _ = A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv := by
            rw [Category.assoc, hAgh_hom_inv, Category.comp_id]
  have hdiag_nat :
      (M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫ D_hom =
        D_hom ≫ (M.act g).map ((M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) := by
    change (M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫
        (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X =
      (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X ≫
        (M.act g).map ((M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))))
    rw [diagMulIso_hom_app]
    dsimp only [diagAct, Functor.comp_obj, Functor.id_obj, Functor.id_map]
    rw [Linear.comp_smul, Linear.smul_comp]
    congr 1
    have hη := η.naturality
      (eqToHom (congrArg (fun z => (M.act z).obj X) (mul_inv_rev g h)) ≫
        (M.mulIso h⁻¹ g⁻¹).hom.app X)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hη
    have hmul := (M.mulIso g h).hom.naturality
      (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hmul
    rw [← Category.assoc, ← (M.act (g * h)).map_comp, ← hη, (M.act (g * h)).map_comp,
      Category.assoc, hmul, ← Category.assoc]
  change A_gh_inv ≫ (M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫ A_gh_hom =
    A_g_inv ≫ (M.act g).map (A_h_inv ≫
      (M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) ≫ A_h_hom) ≫ A_g_hom
  rw [hcoh_inv, ← hcoh]
  calc (A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv) ≫
        (M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫
        (D_hom ≫ (M.act g).map A_h_hom ≫ A_g_hom)
      = A_g_inv ≫ (M.act g).map A_h_inv ≫ D_inv ≫
          ((M.act (g * h)).map (η.app ((M.act (g * h)⁻¹).obj X)) ≫ D_hom) ≫
          (M.act g).map A_h_hom ≫ A_g_hom := by simp only [Category.assoc]
    _ = A_g_inv ≫ (M.act g).map A_h_inv ≫ (D_inv ≫ D_hom) ≫
          (M.act g).map ((M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X)))) ≫
          (M.act g).map A_h_hom ≫ A_g_hom := by
        rw [hdiag_nat]
        simp only [Category.assoc]
    _ = A_g_inv ≫ (M.act g).map (A_h_inv ≫
          (M.act h).map (η.app ((M.act h⁻¹).obj ((M.act g⁻¹).obj X))) ≫ A_h_hom) ≫ A_g_hom := by
        rw [hD_inv_hom, Category.id_comp]
        simp only [Category.assoc, (M.act g).map_comp]

/-! ## Section 3: Forward Direction — Simple Objects, Permutation Action, and Stabilizer `H^3` -/

noncomputable def toLin {A B : FGModuleCat.{0} ℂ} (f : A ⟶ B) : A →ₗ[ℂ] B :=
  f.hom.hom

noncomputable def mkHom {A B : FGModuleCat.{0} ℂ} (f : A →ₗ[ℂ] B) : A ⟶ B :=
  ⟨ModuleCat.ofHom f⟩

lemma toLin_id (A : FGModuleCat.{0} ℂ) : toLin (𝟙 A) = LinearMap.id := rfl

lemma toLin_comp {A B C : FGModuleCat.{0} ℂ} (f : A ⟶ B) (g : B ⟶ C) :
    toLin (f ≫ g) = (toLin g).comp (toLin f) := rfl

lemma toLin_add {A B : FGModuleCat.{0} ℂ} (f g : A ⟶ B) :
    toLin (f + g) = toLin f + toLin g := rfl

lemma toLin_smul {A B : FGModuleCat.{0} ℂ} (r : ℂ) (f : A ⟶ B) :
    toLin (r • f) = r • toLin f := rfl

lemma toLin_mkHom {A B : FGModuleCat.{0} ℂ} (f : A →ₗ[ℂ] B) :
    toLin (mkHom f) = f := rfl

lemma mkHom_toLin {A B : FGModuleCat.{0} ℂ} (f : A ⟶ B) :
    mkHom (toLin f) = f := rfl

lemma hom_ext_toLin {A B : FGModuleCat.{0} ℂ} {f g : A ⟶ B} (h : toLin f = toLin g) :
    f = g := by
  rw [← mkHom_toLin f, ← mkHom_toLin g, h]

noncomputable def homLinearEquiv (A B : FGModuleCat.{0} ℂ) : (A ⟶ B) ≃ₗ[ℂ] (A →ₗ[ℂ] B) where
  toFun := toLin
  invFun := mkHom
  left_inv := mkHom_toLin
  right_inv := toLin_mkHom
  map_add' := toLin_add
  map_smul' := toLin_smul

noncomputable def isoOfLinearEquiv {A B : FGModuleCat.{0} ℂ} (e : A ≃ₗ[ℂ] B) : A ≅ B where
  hom := mkHom e.toLinearMap
  inv := mkHom e.symm.toLinearMap
  hom_inv_id := hom_ext_toLin (by
    rw [toLin_comp, toLin_mkHom, toLin_mkHom, toLin_id]
    ext x; exact e.symm_apply_apply x)
  inv_hom_id := hom_ext_toLin (by
    rw [toLin_comp, toLin_mkHom, toLin_mkHom, toLin_id]
    ext x; exact e.apply_symm_apply x)

noncomputable def linearEquivOfIso {A B : FGModuleCat.{0} ℂ} (e : A ≅ B) : A ≃ₗ[ℂ] B where
  toFun := toLin e.hom
  invFun := toLin e.inv
  left_inv x := by
    have h := congrArg (fun u => toLin u x) e.hom_inv_id
    simpa only [toLin_comp, LinearMap.comp_apply, toLin_id, LinearMap.id_apply] using h
  right_inv x := by
    have h := congrArg (fun u => toLin u x) e.inv_hom_id
    simpa only [toLin_comp, LinearMap.comp_apply, toLin_id, LinearMap.id_apply] using h
  map_add' := (toLin e.hom).map_add
  map_smul' := (toLin e.hom).map_smul

def simpleSpace {I : Type} (i j : I) : Type :=
  PLift (j = i) → ℂ

instance instAddCommGroupSimpleSpace {I : Type} (i j : I) :
    AddCommGroup (simpleSpace i j) :=
  Pi.addCommGroup

instance instModuleSimpleSpace {I : Type} (i j : I) :
    Module ℂ (simpleSpace i j) :=
  Pi.module _ _ _

instance instFiniteSimpleSpace {I : Type} (i j : I) :
    Module.Finite ℂ (simpleSpace i j) := by
  unfold simpleSpace
  have : Finite (PLift (j = i)) := Finite.of_subsingleton
  infer_instance

noncomputable def simpleObj {I : Type} (i : I) : VecCat I where
  obj j := FGModuleCat.of ℂ (simpleSpace i j)

def simpleSpaceSelfEquiv {I : Type} (i : I) : simpleSpace i i ≃ₗ[ℂ] ℂ where
  toFun f := f ⟨rfl⟩
  invFun c _ := c
  left_inv _ := funext fun ⟨_⟩ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_simpleSpace_self {I : Type} (i : I) :
    Module.finrank ℂ (simpleSpace i i) = 1 := by
  rw [(simpleSpaceSelfEquiv i).finrank_eq, Module.finrank_self]

lemma subsingleton_simpleSpace_ne {I : Type} {i j : I} (h : j ≠ i) :
    Subsingleton (simpleSpace i j) :=
  ⟨fun _ _ => funext fun x => (h x.down).elim⟩

lemma finrank_simpleSpace_ne {I : Type} {i j : I} (h : j ≠ i) :
    Module.finrank ℂ (simpleSpace i j) = 0 := by
  have := subsingleton_simpleSpace_ne h
  exact Module.finrank_zero_of_subsingleton

noncomputable def fromSimple {I : Type} [DecidableEq I] {X : VecCat I} (i : I) (v : X.obj i) :
    simpleObj i ⟶ X :=
  fun j =>
    if h : j = i then by
      subst h
      exact mkHom
        { toFun := fun f => f ⟨rfl⟩ • v
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun r f => by
            change (r * f ⟨rfl⟩) • v = r • (f ⟨rfl⟩ • v)
            rw [mul_smul] }
    else 0

lemma fromSimple_self {I : Type} [DecidableEq I] {X : VecCat I} (i : I) (v : X.obj i)
    (f : (simpleObj i).obj i) :
    toLin (fromSimple i v i) f = (f : simpleSpace i i) ⟨rfl⟩ • v := by
  unfold fromSimple
  rw [dif_pos rfl]
  rfl

noncomputable def endIdEquiv (I : Type) [DecidableEq I] :
    (𝟭 (VecCat I) ⟶ 𝟭 (VecCat I)) ≃ₗ[ℂ] (I → ℂ) where
  toFun η i := toLin (η.app (simpleObj i) i) (fun _ => (1 : ℂ)) ⟨rfl⟩
  invFun f :=
    { app := fun X i => f i • 𝟙 (X.obj i)
      naturality := fun _ _ u => funext fun i => by
        dsimp only [Functor.id_map]
        change (u i) ≫ (f i • 𝟙 _) = (f i • 𝟙 _) ≫ (u i)
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  left_inv η := by
    apply NatTrans.ext
    funext X
    funext i
    apply hom_ext_toLin
    ext v
    dsimp only [Functor.id_obj] at v ⊢
    have hnat := congr_fun (η.naturality (fromSimple i v)) i
    dsimp only [Functor.id_map] at hnat
    have h := congrArg (fun u => toLin u (fun _ => (1 : ℂ))) hnat
    change toLin (η.app X i) (toLin (fromSimple i v i) (fun _ => (1 : ℂ))) =
      toLin (fromSimple i v i) (toLin (η.app (simpleObj i) i) (fun _ => (1 : ℂ))) at h
    have hfs1 : toLin (fromSimple i v i) (fun _ => (1 : ℂ)) = v :=
      (fromSimple_self i v (fun _ => (1 : ℂ))).trans (one_smul ℂ v)
    rw [hfs1, fromSimple_self] at h
    simpa only [toLin_smul, toLin_id, LinearMap.smul_apply, LinearMap.id_apply] using h.symm
  right_inv f := by
    funext i
    change toLin (f i • 𝟙 ((simpleObj i).obj i)) (fun _ => (1 : ℂ)) ⟨rfl⟩ = f i
    rw [toLin_smul, toLin_id]
    change f i * (1 : ℂ) = f i
    rw [mul_one]
  map_add' η₁ η₂ := by
    funext i
    change toLin (η₁.app (simpleObj i) i + η₂.app (simpleObj i) i) (fun _ => 1) ⟨rfl⟩ = _
    rw [toLin_add]
    rfl
  map_smul' r η := by
    funext i
    change toLin (r • η.app (simpleObj i) i) (fun _ => 1) ⟨rfl⟩ = _
    rw [toLin_smul]
    rfl

noncomputable def endObjEquiv {I : Type} (X : VecCat I) :
    (X ⟶ X) ≃ₗ[ℂ] (∀ i : I, X.obj i →ₗ[ℂ] X.obj i) :=
  LinearEquiv.piCongrRight (fun i => homLinearEquiv (X.obj i) (X.obj i))

lemma finrank_end_vecCat {I : Type} [Fintype I] (X : VecCat I) :
    Module.finrank ℂ (X ⟶ X) = ∑ i : I, (Module.finrank ℂ (X.obj i)) ^ 2 := by
  rw [(endObjEquiv X).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_linearMap, sq]

lemma finrank_end_simpleObj {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    Module.finrank ℂ (simpleObj i ⟶ simpleObj i) = 1 := by
  rw [finrank_end_vecCat, Finset.sum_eq_single i]
  · change (Module.finrank ℂ (simpleSpace i i)) ^ 2 = 1
    rw [finrank_simpleSpace_self, one_pow]
  · intro j _ hji
    change (Module.finrank ℂ (simpleSpace i j)) ^ 2 = 0
    rw [finrank_simpleSpace_ne hji, zero_pow (by norm_num)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

def evCoevNatIsoRev {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) :
    𝟭 (VecCat M.I) ≅ M.act g ⋙ M.act g⁻¹ :=
  M.oneIso ≪≫ eqToIso (congrArg M.act (inv_mul_cancel g).symm) ≪≫ M.mulIso g⁻¹ g

noncomputable def endCongrOfIso {I : Type} {X Y : VecCat I} (e : X ≅ Y) :
    (X ⟶ X) ≃ₗ[ℂ] (Y ⟶ Y) where
  toFun f := e.inv ≫ f ≫ e.hom
  invFun u := e.hom ≫ u ≫ e.inv
  left_inv f := by simp [Category.assoc]
  right_inv u := by simp [Category.assoc]
  map_add' f₁ f₂ := by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by simp [Linear.smul_comp, Linear.comp_smul]

lemma act_finrank_end_eq {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (X : VecCat M.I) :
    Module.finrank ℂ ((M.act g).obj X ⟶ (M.act g).obj X) = Module.finrank ℂ (X ⟶ X) := by
  let φ : (X ⟶ X) →ₗ[ℂ] ((M.act g).obj X ⟶ (M.act g).obj X) :=
    { toFun := (M.act g).map
      map_add' := fun _ _ => (M.act g).map_add
      map_smul' := fun r f => (M.act g).map_smul r f }
  let ψ : ((M.act g).obj X ⟶ (M.act g).obj X) →ₗ[ℂ]
      ((M.act g⁻¹).obj ((M.act g).obj X) ⟶ (M.act g⁻¹).obj ((M.act g).obj X)) :=
    { toFun := (M.act g⁻¹).map
      map_add' := fun _ _ => (M.act g⁻¹).map_add
      map_smul' := fun r f => (M.act g⁻¹).map_smul r f }
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ hf
    have h1 := (evCoevNatIsoRev M g).hom.naturality f₁
    have h2 := (evCoevNatIsoRev M g).hom.naturality f₂
    dsimp only [Functor.id_map, Functor.comp_map] at h1 h2
    have hmap : (M.act g⁻¹).map ((M.act g).map f₁) = (M.act g⁻¹).map ((M.act g).map f₂) :=
      congrArg (M.act g⁻¹).map hf
    have heq : f₁ ≫ (evCoevNatIsoRev M g).hom.app X = f₂ ≫ (evCoevNatIsoRev M g).hom.app X := by
      rw [h1, h2, hmap]
    calc f₁ = (f₁ ≫ (evCoevNatIsoRev M g).hom.app X) ≫ (evCoevNatIsoRev M g).inv.app X := by simp
      _ = (f₂ ≫ (evCoevNatIsoRev M g).hom.app X) ≫ (evCoevNatIsoRev M g).inv.app X := by rw [heq]
      _ = f₂ := by simp
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ hu
    have h1 := (evCoevNatIso M g).hom.naturality u₁
    have h2 := (evCoevNatIso M g).hom.naturality u₂
    have hmap : (diagAct M g (𝟭 (VecCat M.I))).map u₁ =
        (diagAct M g (𝟭 (VecCat M.I))).map u₂ :=
      congrArg (M.act g).map hu
    have heq : u₁ ≫ (evCoevNatIso M g).hom.app ((M.act g).obj X) =
        u₂ ≫ (evCoevNatIso M g).hom.app ((M.act g).obj X) :=
      (h1.trans (by rw [hmap])).trans h2.symm
    calc u₁ = (u₁ ≫ (evCoevNatIso M g).hom.app ((M.act g).obj X)) ≫
            (evCoevNatIso M g).inv.app ((M.act g).obj X) := by simp
      _ = (u₂ ≫ (evCoevNatIso M g).hom.app ((M.act g).obj X)) ≫
            (evCoevNatIso M g).inv.app ((M.act g).obj X) := by rw [heq]
      _ = u₂ := by simp
  have : Module.Finite ℂ (X ⟶ X) := Module.Finite.equiv (endObjEquiv X).symm
  have : Module.Finite ℂ ((M.act g).obj X ⟶ (M.act g).obj X) :=
    Module.Finite.equiv (endObjEquiv ((M.act g).obj X)).symm
  have : Module.Finite ℂ ((M.act g⁻¹).obj ((M.act g).obj X) ⟶ (M.act g⁻¹).obj ((M.act g).obj X)) :=
    Module.Finite.equiv (endObjEquiv ((M.act g⁻¹).obj ((M.act g).obj X))).symm
  have hle1 : Module.finrank ℂ (X ⟶ X) ≤ Module.finrank ℂ ((M.act g).obj X ⟶ (M.act g).obj X) :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hle2 : Module.finrank ℂ ((M.act g).obj X ⟶ (M.act g).obj X) ≤
      Module.finrank ℂ ((M.act g⁻¹).obj ((M.act g).obj X) ⟶ (M.act g⁻¹).obj ((M.act g).obj X)) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have heq_end :
      Module.finrank ℂ ((M.act g⁻¹).obj ((M.act g).obj X) ⟶ (M.act g⁻¹).obj ((M.act g).obj X)) =
        Module.finrank ℂ (X ⟶ X) :=
    (endCongrOfIso ((evCoevNatIsoRev M g).app X)).symm.finrank_eq
  omega

lemma exists_unique_simple {I : Type} [Fintype I] [DecidableEq I] (Y : VecCat I)
    (hY : Module.finrank ℂ (Y ⟶ Y) = 1) :
    ∃ j : I, Module.finrank ℂ (Y.obj j) = 1 ∧ ∀ k : I, k ≠ j → Module.finrank ℂ (Y.obj k) = 0 := by
  rw [finrank_end_vecCat] at hY
  have hex : ∃ j : I, Module.finrank ℂ (Y.obj j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : I, (Module.finrank ℂ (Y.obj i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, zero_pow (by norm_num)]
    omega
  rcases hex with ⟨j, hj0⟩
  have hj_le : (Module.finrank ℂ (Y.obj j)) ^ 2 ≤ 1 := by
    rw [← hY]
    exact Finset.single_le_sum (f := fun i => (Module.finrank ℂ (Y.obj i)) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj1 : Module.finrank ℂ (Y.obj j) = 1 := by
    have hge : 1 ≤ Module.finrank ℂ (Y.obj j) := Nat.pos_of_ne_zero hj0
    nlinarith
  refine ⟨j, hj1, ?_⟩
  intro k hkj
  have hpair : (Module.finrank ℂ (Y.obj j)) ^ 2 + (Module.finrank ℂ (Y.obj k)) ^ 2 ≤ 1 := by
    rw [← hY]
    have hsub : ({j, k} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => (Module.finrank ℂ (Y.obj i)) ^ 2) hsub
    rw [Finset.sum_pair hkj.symm] at hsum
    exact hsum
  rw [hj1, one_pow] at hpair
  nlinarith

noncomputable def simpleObjIsoOfFinrank {I : Type} {Y : VecCat I} (j : I)
    (hj : Module.finrank ℂ (Y.obj j) = 1)
    (hne : ∀ k : I, k ≠ j → Module.finrank ℂ (Y.obj k) = 0) :
    Y ≅ simpleObj j :=
  have heq : ∀ k : I, Module.finrank ℂ (Y.obj k) = Module.finrank ℂ ((simpleObj j).obj k) := by
    intro k
    by_cases hk : k = j
    · subst hk; exact hj.trans (finrank_simpleSpace_self k).symm
    · exact (hne k hk).trans (finrank_simpleSpace_ne hk).symm
  { hom := fun k => (isoOfLinearEquiv (LinearEquiv.ofFinrankEq _ _ (heq k))).hom
    inv := fun k => (isoOfLinearEquiv (LinearEquiv.ofFinrankEq _ _ (heq k))).inv
    hom_inv_id := funext fun k =>
      (isoOfLinearEquiv (LinearEquiv.ofFinrankEq _ _ (heq k))).hom_inv_id
    inv_hom_id := funext fun k =>
      (isoOfLinearEquiv (LinearEquiv.ofFinrankEq _ _ (heq k))).inv_hom_id }

noncomputable def actOnIndex {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (i : M.I) : M.I :=
  Classical.choose (exists_unique_simple ((M.act g).obj (simpleObj i))
    (by rw [act_finrank_end_eq, finrank_end_simpleObj]))

lemma actOnIndex_spec {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (i : M.I) :
    Module.finrank ℂ (((M.act g).obj (simpleObj i)).obj (actOnIndex M g i)) = 1 ∧
      ∀ k : M.I, k ≠ actOnIndex M g i →
        Module.finrank ℂ (((M.act g).obj (simpleObj i)).obj k) = 0 :=
  Classical.choose_spec (exists_unique_simple ((M.act g).obj (simpleObj i))
    (by rw [act_finrank_end_eq, finrank_end_simpleObj]))

noncomputable def actSimpleObjIso {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (i : M.I) :
    (M.act g).obj (simpleObj i) ≅ simpleObj (actOnIndex M g i) :=
  simpleObjIsoOfFinrank (actOnIndex M g i) (actOnIndex_spec M g i).1 (actOnIndex_spec M g i).2

lemma actOnIndex_unique {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (i j : M.I)
    (e : (M.act g).obj (simpleObj i) ≅ simpleObj j) :
    actOnIndex M g i = j := by
  by_contra hne
  have h0 := (actOnIndex_spec M g i).2 j (Ne.symm hne)
  have h1 : Module.finrank ℂ (((M.act g).obj (simpleObj i)).obj j) = 1 := by
    have e_j : ((M.act g).obj (simpleObj i)).obj j ≅ (simpleObj j).obj j :=
      { hom := e.hom j
        inv := e.inv j
        hom_inv_id := congr_fun e.hom_inv_id j
        inv_hom_id := congr_fun e.inv_hom_id j }
    rw [(linearEquivOfIso e_j).finrank_eq]
    exact finrank_simpleSpace_self j
  omega

noncomputable abbrev mulActionActOnIndex {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) : MulAction G M.I where
  smul g i := actOnIndex M g i
  one_smul i := actOnIndex_unique M 1 i i (M.oneIso.app (simpleObj i)).symm
  mul_smul g h i :=
    actOnIndex_unique M (g * h) i (actOnIndex M g (actOnIndex M h i))
      ((M.mulIso g h).app (simpleObj i) ≪≫
        (M.act g).mapIso (actSimpleObjIso M h i) ≪≫
        actSimpleObjIso M g (actOnIndex M h i))

lemma evCoevAct_eq_perm {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (η : 𝟭 (VecCat M.I) ⟶ 𝟭 (VecCat M.I)) :
    endIdEquiv M.I (evCoevAct M g η) =
      fun i => endIdEquiv M.I η (actOnIndex M g⁻¹ i) := by
  funext i
  let f := endIdEquiv M.I η
  have hη : η = (endIdEquiv M.I).symm f := ((endIdEquiv M.I).symm_apply_apply η).symm
  let Y := (M.act g⁻¹).obj (simpleObj i)
  let j := actOnIndex M g⁻¹ i
  have hηY : η.app Y = f j • 𝟙 Y := by
    funext k
    by_cases hk : k = j
    · subst hk
      rw [hη]
      rfl
    · have h0 := (actOnIndex_spec M g⁻¹ i).2 k hk
      have : Subsingleton (Y.obj k) := Module.finrank_zero_iff.mp h0
      apply hom_ext_toLin
      ext v
      exact Subsingleton.elim (α := Y.obj k) _ _
  have happ : (evCoevAct M g η).app (simpleObj i) = f j • 𝟙 (simpleObj i) := by
    change (coevModIso M g).inv.app (simpleObj i) ≫
        (M.act g).map (η.app Y) ≫ (coevModIso M g).hom.app (simpleObj i) = _
    rw [hηY, (M.act g).map_smul, (M.act g).map_id Y]
    dsimp only [diagAct, Functor.comp_obj, Functor.id_obj, Y]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    exact congrArg (f j • ·) ((coevModIso M g).inv_hom_id_app (simpleObj i))
  change toLin ((evCoevAct M g η).app (simpleObj i) i) (fun _ => (1 : ℂ)) ⟨rfl⟩ = f j
  rw [happ]
  change toLin (f j • 𝟙 ((simpleObj i).obj i)) (fun _ => (1 : ℂ)) ⟨rfl⟩ = f j
  rw [toLin_smul, toLin_id]
  change f j * (1 : ℂ) = f j
  rw [mul_one]

noncomputable def scalarOfEnd {I : Type} {i : I} (u : simpleObj i ⟶ simpleObj i) : ℂ :=
  toLin (u i) (fun _ => (1 : ℂ)) ⟨rfl⟩

lemma end_eq_smul_id {I : Type} {i : I} (u : simpleObj i ⟶ simpleObj i) :
    u = scalarOfEnd u • 𝟙 (simpleObj i) := by
  funext k
  by_cases hk : k = i
  · subst hk
    apply hom_ext_toLin
    ext f
    funext x
    have hf : f = ((f : simpleSpace k k) ⟨rfl⟩) • (fun _ => (1 : ℂ) : (simpleObj k).obj k) := by
      funext ⟨_⟩
      change f ⟨rfl⟩ = f ⟨rfl⟩ * 1
      rw [mul_one]
    have h1 : toLin (u k) f =
        ((f : simpleSpace k k) ⟨rfl⟩) • toLin (u k) (fun _ => (1 : ℂ)) := by
      conv_lhs => rw [hf]
      exact (toLin (u k)).map_smul _ _
    change (toLin (u k) f : simpleSpace k k) x =
      (toLin (scalarOfEnd u • 𝟙 ((simpleObj k).obj k)) f : simpleSpace k k) x
    rw [h1, toLin_smul, toLin_id]
    cases x with
    | up hx =>
      change (f : simpleSpace k k) ⟨rfl⟩ *
          (toLin (u k) (fun _ => (1 : ℂ)) : simpleSpace k k) ⟨rfl⟩ =
        scalarOfEnd u * (f : simpleSpace k k) ⟨rfl⟩
      rw [mul_comm]
      rfl
  · have : Subsingleton ((simpleObj i).obj k) := subsingleton_simpleSpace_ne hk
    apply hom_ext_toLin
    ext v
    exact Subsingleton.elim _ _

lemma scalarOfEnd_id {I : Type} (i : I) : scalarOfEnd (𝟙 (simpleObj i)) = 1 := by
  unfold scalarOfEnd
  change toLin (𝟙 ((simpleObj i).obj i)) (fun _ => (1 : ℂ)) ⟨rfl⟩ = 1
  rw [toLin_id]
  rfl

lemma scalarOfEnd_smul {I : Type} {i : I} (c : ℂ) (u : simpleObj i ⟶ simpleObj i) :
    scalarOfEnd (c • u) = c * scalarOfEnd u := by
  unfold scalarOfEnd
  change toLin (c • u i) (fun _ => (1 : ℂ)) ⟨rfl⟩ = _
  rw [toLin_smul]
  rfl

lemma scalarOfEnd_comp {I : Type} {i : I} (u v : simpleObj i ⟶ simpleObj i) :
    scalarOfEnd (u ≫ v) = scalarOfEnd u * scalarOfEnd v := by
  conv_lhs => rw [end_eq_smul_id u, end_eq_smul_id v]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, scalarOfEnd_smul, scalarOfEnd_smul,
    scalarOfEnd_id, mul_one]

lemma scalarOfEnd_iso_ne_zero {I : Type} {i : I} (e : simpleObj i ≅ simpleObj i) :
    scalarOfEnd e.hom ≠ 0 := by
  intro h0
  have h1 : scalarOfEnd (e.hom ≫ e.inv) = 1 := by
    rw [e.hom_inv_id, scalarOfEnd_id]
  rw [scalarOfEnd_comp, h0, zero_mul] at h1
  exact zero_ne_one h1

lemma stabilizer_trivial_H3 {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (i : M.I) :
    letI := mulActionActOnIndex M
    IsTrivialH3OnSubgroup α (MulAction.stabilizer G i) := by
  let _ := mulActionActOnIndex M
  let H := MulAction.stabilizer G i
  let τ : ∀ h : H, (M.act h.1).obj (simpleObj i) ≅ simpleObj i := fun h =>
    actSimpleObjIso M h.1 i ≪≫ eqToIso (congrArg simpleObj h.2)
  let auto : H → H → (simpleObj i ≅ simpleObj i) := fun h₁ h₂ =>
    (τ (h₁ * h₂)).symm ≪≫ (M.mulIso h₁.1 h₂.1).app (simpleObj i) ≪≫
      (M.act h₁.1).mapIso (τ h₂) ≪≫ τ h₁
  let c : H → H → ℂ := fun h₁ h₂ => scalarOfEnd (auto h₁ h₂).hom
  have hc_ne : ∀ h₁ h₂ : H, c h₁ h₂ ≠ 0 := fun h₁ h₂ => scalarOfEnd_iso_ne_zero (auto h₁ h₂)
  have hc_hom : ∀ h₁ h₂ : H,
      (M.mulIso h₁.1 h₂.1).hom.app (simpleObj i) ≫
          (M.act h₁.1).map (τ h₂).hom ≫ (τ h₁).hom =
        c h₁ h₂ • (τ (h₁ * h₂)).hom := by
    intro h₁ h₂
    have hauto := end_eq_smul_id (auto h₁ h₂).hom
    have h1 := congrArg ((τ (h₁ * h₂)).hom ≫ ·) hauto
    dsimp only [auto, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom] at h1
    rw [← Category.assoc ((τ (h₁ * h₂)).hom) ((τ (h₁ * h₂)).inv),
      (τ (h₁ * h₂)).hom_inv_id, Category.id_comp, Linear.comp_smul, Category.comp_id] at h1
    exact h1
  have hc_cocycle : ∀ h₁ h₂ h₃ : H,
      (α.toFun h₁.1 h₂.1 h₃.1 : ℂ) * c h₂ h₃ * c h₁ (h₂ * h₃) =
        c h₁ h₂ * c (h₁ * h₂) h₃ := by
    intro h₁ h₂ h₃
    let P := (M.mulIso (h₁.1 * h₂.1) h₃.1).hom.app (simpleObj i) ≫
      (M.mulIso h₁.1 h₂.1).hom.app ((M.act h₃.1).obj (simpleObj i)) ≫
      (M.act h₁.1).map ((M.act h₂.1).map (τ h₃).hom) ≫
      (M.act h₁.1).map (τ h₂).hom ≫ (τ h₁).hom
    have hLHS : P = (c h₁ h₂ * c (h₁ * h₂) h₃) • (τ ((h₁ * h₂) * h₃)).hom := by
      dsimp only [P]
      have hnat := (M.mulIso h₁.1 h₂.1).hom.naturality (τ h₃).hom
      dsimp only [Functor.comp_map] at hnat
      have hc123 :
          (M.mulIso (h₁.1 * h₂.1) h₃.1).hom.app (simpleObj i) ≫
              (M.act (h₁.1 * h₂.1)).map (τ h₃).hom ≫ (τ (h₁ * h₂)).hom =
            c (h₁ * h₂) h₃ • (τ ((h₁ * h₂) * h₃)).hom := hc_hom (h₁ * h₂) h₃
      rw [← Category.assoc ((M.mulIso h₁.1 h₂.1).hom.app _), ← hnat, Category.assoc,
        hc_hom h₁ h₂, Linear.comp_smul, Linear.comp_smul, ← Category.assoc, Category.assoc,
        hc123, smul_smul]
    have hRHS : P =
        ((α.toFun h₁.1 h₂.1 h₃.1 : ℂ) * c h₂ h₃ * c h₁ (h₂ * h₃)) •
          (τ ((h₁ * h₂) * h₃)).hom := by
      dsimp only [P]
      have hc1_23 :
          (M.mulIso h₁.1 (h₂.1 * h₃.1)).hom.app (simpleObj i) ≫
              (M.act h₁.1).map (τ (h₂ * h₃)).hom ≫ (τ h₁).hom =
            c h₁ (h₂ * h₃) • (τ (h₁ * (h₂ * h₃))).hom := hc_hom h₁ (h₂ * h₃)
      rw [← Category.assoc ((M.mulIso (h₁.1 * h₂.1) h₃.1).hom.app _),
        M.pentagon h₁.1 h₂.1 h₃.1 (simpleObj i), Linear.smul_comp]
      simp only [Category.assoc]
      rw [← Category.assoc ((M.act h₁.1).map _) ((M.act h₁.1).map _), ← (M.act h₁.1).map_comp,
        ← Category.assoc ((M.act h₁.1).map _) ((M.act h₁.1).map _), ← (M.act h₁.1).map_comp,
        Category.assoc ((M.mulIso h₂.1 h₃.1).hom.app _), hc_hom h₂ h₃,
        (M.act h₁.1).map_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
        hc1_23, Linear.comp_smul, smul_smul, smul_smul]
      have hτ_congr : ∀ {a b : H} (hab : a = b),
          eqToHom (congrArg (fun x => (M.act x).obj (simpleObj i)) (congrArg Subtype.val hab)) ≫
            (τ b).hom = (τ a).hom := by
        intro a b hab; subst hab; simp
      rw [hτ_congr (mul_assoc h₁ h₂ h₃)]
    have heq := hRHS.symm.trans hLHS
    have hsc := congrArg (fun u => scalarOfEnd ((τ ((h₁ * h₂) * h₃)).inv ≫ u)) heq
    simp only [Linear.comp_smul, (τ ((h₁ * h₂) * h₃)).inv_hom_id,
      scalarOfEnd_smul, scalarOfEnd_id, mul_one] at hsc
    exact hsc
  let β : H → H → Circle := fun h₁ h₂ =>
    ⟨c h₁ h₂ / ‖c h₁ h₂‖, by
      change c h₁ h₂ / ‖c h₁ h₂‖ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr (hc_ne h₁ h₂)),
        div_self (norm_ne_zero_iff.mpr (hc_ne h₁ h₂))]⟩
  refine ⟨β, fun h₁ h₂ h₃ => ?_⟩
  apply Subtype.ext
  change (α.toFun h₁.1 h₂.1 h₃.1 : ℂ) * (c h₂ h₃ / ‖c h₂ h₃‖) *
      (c h₁ (h₂ * h₃) / ‖c h₁ (h₂ * h₃)‖) =
    (c h₁ h₂ / ‖c h₁ h₂‖) * (c (h₁ * h₂) h₃ / ‖c (h₁ * h₂) h₃‖)
  have hnorm_eq : ‖c h₂ h₃‖ * ‖c h₁ (h₂ * h₃)‖ = ‖c h₁ h₂‖ * ‖c (h₁ * h₂) h₃‖ := by
    have h := congrArg norm (hc_cocycle h₁ h₂ h₃)
    simp only [norm_mul] at h
    have hα1 : ‖(α.toFun h₁.1 h₂.1 h₃.1 : ℂ)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (α.toFun h₁.1 h₂.1 h₃.1).2
    rw [hα1, one_mul] at h
    exact h
  have hn1 : (‖c h₁ h₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc_ne h₁ h₂))
  have hn2 : (‖c (h₁ * h₂) h₃‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc_ne (h₁ * h₂) h₃))
  have hn3 : (‖c h₂ h₃‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc_ne h₂ h₃))
  have hn4 : (‖c h₁ (h₂ * h₃)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc_ne h₁ (h₂ * h₃)))
  have hnorm_c : (‖c h₂ h₃‖ : ℂ) * (‖c h₁ (h₂ * h₃)‖ : ℂ) =
      (‖c h₁ h₂‖ : ℂ) * (‖c (h₁ * h₂) h₃‖ : ℂ) := by
    exact_mod_cast hnorm_eq
  field_simp [hn1, hn2, hn3, hn4]
  calc _ = ((α.toFun h₁.1 h₂.1 h₃.1 : ℂ) * c h₂ h₃ * c h₁ (h₂ * h₃)) *
        ((‖c h₁ h₂‖ : ℂ) * ‖c (h₁ * h₂) h₃‖) := by ring
    _ = (c h₁ h₂ * c (h₁ * h₂) h₃) * ((‖c h₂ h₃‖ : ℂ) * ‖c h₁ (h₂ * h₃)‖) := by
          rw [hc_cocycle h₁ h₂ h₃, ← hnorm_c]
    _ = _ := by ring

lemma forward_direction {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (M : VecGModCat G α) (hM : IsRealizedBy ρ M) :
    IsAlphaAdmissiblePermRep α ρ := by
  rcases hM with ⟨e, he⟩
  let _ : MulAction G M.I := mulActionActOnIndex M
  refine ⟨M.I, M.fintypeI, inferInstance, (endIdEquiv M.I).symm.trans e, ?_, ?_⟩
  · intro g f
    dsimp only [LinearEquiv.trans_apply]
    have h1 := he g ((endIdEquiv M.I).symm f)
    rw [← h1]
    congr 1
    apply (endIdEquiv M.I).injective
    rw [LinearEquiv.apply_symm_apply, evCoevAct_eq_perm, LinearEquiv.apply_symm_apply]
    rfl
  · intro i
    exact stabilizer_trivial_H3 M i

/-! ## Section 4: Backward Direction (Shapiro 2-Cochain), Q1, Q2, and Main Theorem -/

lemma exists_normalized_beta {G : Type} [Group G] (α : NormalizedThreeCocycle G)
    (H : Subgroup G) (hH : IsTrivialH3OnSubgroup α H) :
    ∃ β : H → H → Circle,
      (∀ h₁ h₂ h₃ : H,
        α.toFun h₁.1 h₂.1 h₃.1 * β h₂ h₃ * β h₁ (h₂ * h₃) = β h₁ h₂ * β (h₁ * h₂) h₃) ∧
      (∀ h : H, β 1 h = 1) ∧
      (∀ h : H, β h 1 = 1) := by
  rcases hH with ⟨β₀, hβ₀⟩
  let β : H → H → Circle := fun h₁ h₂ => β₀ h₁ h₂ * (β₀ 1 1)⁻¹
  refine ⟨β, ?_, ?_, ?_⟩
  · intro h₁ h₂ h₃
    have h := hβ₀ h₁ h₂ h₃
    dsimp only [β]
    calc α.toFun h₁.1 h₂.1 h₃.1 * (β₀ h₂ h₃ * (β₀ 1 1)⁻¹) * (β₀ h₁ (h₂ * h₃) * (β₀ 1 1)⁻¹)
        = (α.toFun h₁.1 h₂.1 h₃.1 * β₀ h₂ h₃ * β₀ h₁ (h₂ * h₃)) * ((β₀ 1 1)⁻¹ * (β₀ 1 1)⁻¹) := by
            ac_rfl
      _ = (β₀ h₁ h₂ * β₀ (h₁ * h₂) h₃) * ((β₀ 1 1)⁻¹ * (β₀ 1 1)⁻¹) := by rw [h]
      _ = (β₀ h₁ h₂ * (β₀ 1 1)⁻¹) * (β₀ (h₁ * h₂) h₃ * (β₀ 1 1)⁻¹) := by ac_rfl
  · intro h
    have h1 := hβ₀ 1 1 h
    simp only [Subgroup.coe_one, α.one_left, one_mul] at h1
    have h2 : β₀ 1 h = β₀ 1 1 := mul_right_cancel h1
    simp only [β, h2, mul_inv_cancel]
  · intro h
    have h1 := hβ₀ h 1 1
    simp only [Subgroup.coe_one, α.one_right, one_mul, mul_one] at h1
    have h2 : β₀ 1 1 = β₀ h 1 := mul_right_cancel h1
    simp only [β, ← h2, mul_inv_cancel]

lemma vecCat_comp_app {I : Type} {X Y Z : VecCat I} (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g) i = f i ≫ g i := rfl

lemma vecCat_id_app {I : Type} (X : VecCat I) (i : I) :
    (𝟙 X : X ⟶ X) i = 𝟙 (X.obj i) := rfl

lemma vecCat_smul_app {I : Type} {X Y : VecCat I} (r : ℂ) (f : X ⟶ Y) (i : I) :
    (r • f) i = r • f i := rfl

lemma eqToHom_vecCat_app {I : Type} {X Y : VecCat I} (h : X = Y) (i : I) :
    (eqToHom h) i = eqToHom (congrArg (fun Z : VecCat I => Z.obj i) h) := by
  subst h; rfl

lemma eqToHom_obj_nat {I : Type} {X Y : VecCat I} (f : X ⟶ Y) {a b : I} (h : a = b) :
    f a ≫ eqToHom (congrArg Y.obj h) = eqToHom (congrArg X.obj h) ≫ f b := by
  subst h; simp

section Shapiro

variable (G : Type) [Group G] (α : NormalizedThreeCocycle G)
variable (J : Type) [Fintype J] [DecidableEq J] [MulAction G J]
variable (hα : ∀ j : J, IsTrivialH3OnSubgroup α (MulAction.stabilizer G j))

private def orb (j : J) : Quotient (MulAction.orbitRel G J) :=
  Quotient.mk (MulAction.orbitRel G J) j

omit [Fintype J] [DecidableEq J] in
private lemma orb_smul (g : G) (j : J) : orb G J (g • j) = orb G J j :=
  Quotient.sound ⟨g, rfl⟩

private noncomputable def orbBeta (O : Quotient (MulAction.orbitRel G J)) :
    MulAction.stabilizer G O.out → MulAction.stabilizer G O.out → Circle :=
  Classical.choose (exists_normalized_beta α (MulAction.stabilizer G O.out) (hα O.out))

omit [Fintype J] [DecidableEq J] in
private lemma orbBeta_spec (O : Quotient (MulAction.orbitRel G J)) :
    (∀ h₁ h₂ h₃ : MulAction.stabilizer G O.out,
      α.toFun h₁.1 h₂.1 h₃.1 * orbBeta G α J hα O h₂ h₃ * orbBeta G α J hα O h₁ (h₂ * h₃) =
        orbBeta G α J hα O h₁ h₂ * orbBeta G α J hα O (h₁ * h₂) h₃) ∧
    (∀ h : MulAction.stabilizer G O.out, orbBeta G α J hα O 1 h = 1) ∧
    (∀ h : MulAction.stabilizer G O.out, orbBeta G α J hα O h 1 = 1) :=
  Classical.choose_spec (exists_normalized_beta α (MulAction.stabilizer G O.out) (hα O.out))

omit [Fintype J] [DecidableEq J] in
private lemma exists_rep (j : J) : ∃ g : G, g • (orb G J j).out = j := by
  have hrel : (MulAction.orbitRel G J).r j (orb G J j).out :=
    Quotient.exact (Quotient.out_eq (orb G J j)).symm
  rcases hrel with ⟨g, hg⟩
  exact ⟨g, hg⟩

private noncomputable def rep (j : J) : G :=
  Classical.choose (exists_rep G J j)

omit [Fintype J] [DecidableEq J] in
private lemma rep_smul (j : J) : rep G J j • (orb G J j).out = j :=
  Classical.choose_spec (exists_rep G J j)

omit [Fintype J] [DecidableEq J] in
private lemma stab_mem (g : G) (j : J) :
    (rep G J (g • j))⁻¹ * g * rep G J j ∈ MulAction.stabilizer G (orb G J j).out := by
  change ((rep G J (g • j))⁻¹ * g * rep G J j) • (orb G J j).out = (orb G J j).out
  rw [mul_smul, mul_smul, rep_smul G J j]
  calc (rep G J (g • j))⁻¹ • (g • j)
      = (rep G J (g • j))⁻¹ • (rep G J (g • j) • (orb G J (g • j)).out) := by
          rw [rep_smul G J (g • j)]
    _ = (orb G J (g • j)).out := inv_smul_smul _ _
    _ = (orb G J j).out := by rw [orb_smul G J g j]

private noncomputable def stabElem (g : G) (j : J) :
    MulAction.stabilizer G (orb G J j).out :=
  ⟨(rep G J (g • j))⁻¹ * g * rep G J j, stab_mem G J g j⟩

private noncomputable def stabElemAt (g₁ g₂ : G) (j : J) :
    MulAction.stabilizer G (orb G J j).out :=
  ⟨(rep G J (g₁ • (g₂ • j)))⁻¹ * g₁ * rep G J (g₂ • j), by
    have h := stab_mem G J g₁ (g₂ • j)
    rwa [orb_smul G J g₂ j] at h⟩

private noncomputable def shapiroOmega (g₁ g₂ : G) (j : J) : Circle :=
  α.toFun g₁ g₂ (rep G J j) *
    (α.toFun g₁ (rep G J (g₂ • j)) (stabElem G J g₂ j).1)⁻¹ *
    α.toFun (rep G J ((g₁ * g₂) • j)) (stabElemAt G J g₁ g₂ j).1 (stabElem G J g₂ j).1 *
    orbBeta G α J hα (orb G J j) (stabElemAt G J g₁ g₂ j) (stabElem G J g₂ j)

omit [Fintype J] [DecidableEq J] in
private lemma shapiroOmega_one_left (g : G) (j : J) :
    shapiroOmega G α J hα 1 g j = 1 := by
  unfold shapiroOmega
  have h1 : stabElemAt G J 1 g j = 1 := by
    apply Subtype.ext
    change (rep G J (1 • (g • j)))⁻¹ * 1 * rep G J (g • j) = 1
    simp
  rw [h1, α.one_left, α.one_left, Subgroup.coe_one, α.one_mid,
    (orbBeta_spec G α J hα (orb G J j)).2.1]
  simp

omit [Fintype J] [DecidableEq J] in
private lemma shapiroOmega_one_right (g : G) (j : J) :
    shapiroOmega G α J hα g 1 j = 1 := by
  unfold shapiroOmega
  have h2 : stabElem G J 1 j = 1 := by
    apply Subtype.ext
    change (rep G J (1 • j))⁻¹ * 1 * rep G J j = 1
    simp
  rw [h2, α.one_mid, Subgroup.coe_one, α.one_right, α.one_right,
    (orbBeta_spec G α J hα (orb G J j)).2.2]
  simp

omit [Fintype J] [DecidableEq J] in
private lemma shapiroOmega_pentagon (g₁ g₂ g₃ : G) (j : J) :
    shapiroOmega G α J hα (g₁ * g₂) g₃ j * shapiroOmega G α J hα g₁ g₂ (g₃ • j) =
      α.toFun g₁ g₂ g₃ * shapiroOmega G α J hα g₁ (g₂ * g₃) j *
        shapiroOmega G α J hα g₂ g₃ j := by
  let O := orb G J j
  let r₀ := rep G J j
  let r₁ := rep G J (g₃ • j)
  let r₂ := rep G J ((g₂ * g₃) • j)
  let r₃ := rep G J (((g₁ * g₂) * g₃) • j)
  let s₃ : MulAction.stabilizer G O.out := stabElem G J g₃ j
  let s₂ : MulAction.stabilizer G O.out := stabElemAt G J g₂ g₃ j
  let s₁ : MulAction.stabilizer G O.out :=
    ⟨r₃⁻¹ * g₁ * r₂, by
      have h := stab_mem G J g₁ ((g₂ * g₃) • j)
      have hr : g₁ • ((g₂ * g₃) • j) = ((g₁ * g₂) * g₃) • j := by rw [← mul_smul, mul_assoc]
      have ho : orb G J ((g₂ * g₃) • j) = O := orb_smul G J (g₂ * g₃) j
      rw [hr, ho] at h
      exact h⟩
  have hr₁s₃ : r₁ * s₃.1 = g₃ * r₀ := by
    change rep G J (g₃ • j) * ((rep G J (g₃ • j))⁻¹ * g₃ * rep G J j) = g₃ * rep G J j
    group
  have hr₂s₂ : r₂ * s₂.1 = g₂ * r₁ := by
    change rep G J ((g₂ * g₃) • j) * ((rep G J (g₂ • (g₃ • j)))⁻¹ * g₂ * rep G J (g₃ • j)) =
      g₂ * rep G J (g₃ • j)
    rw [← mul_smul]
    group
  have hr₃s₁ : r₃ * s₁.1 = g₁ * r₂ := by
    change r₃ * (r₃⁻¹ * g₁ * r₂) = g₁ * r₂
    group
  have hs₁₂ : stabElemAt G J (g₁ * g₂) g₃ j = s₁ * s₂ := by
    apply Subtype.ext
    change (rep G J ((g₁ * g₂) • (g₃ • j)))⁻¹ * (g₁ * g₂) * rep G J (g₃ • j) =
      (r₃⁻¹ * g₁ * r₂) * ((rep G J (g₂ • (g₃ • j)))⁻¹ * g₂ * rep G J (g₃ • j))
    simp only [r₃, r₂, ← mul_smul]
    group
  have hs₂₃ : stabElem G J (g₂ * g₃) j = s₂ * s₃ := by
    apply Subtype.ext
    change (rep G J ((g₂ * g₃) • j))⁻¹ * (g₂ * g₃) * rep G J j =
      ((rep G J (g₂ • (g₃ • j)))⁻¹ * g₂ * rep G J (g₃ • j)) *
        ((rep G J (g₃ • j))⁻¹ * g₃ * rep G J j)
    rw [← mul_smul]
    group
  have hs₁_at : stabElemAt G J g₁ (g₂ * g₃) j = s₁ := by
    apply Subtype.ext
    change (rep G J (g₁ • ((g₂ * g₃) • j)))⁻¹ * g₁ * rep G J ((g₂ * g₃) • j) = r₃⁻¹ * g₁ * r₂
    simp only [r₃, r₂, ← mul_smul, mul_assoc]
  have hω_12_3 : shapiroOmega G α J hα (g₁ * g₂) g₃ j =
      α.toFun (g₁ * g₂) g₃ r₀ * (α.toFun (g₁ * g₂) r₁ s₃.1)⁻¹ *
        α.toFun r₃ (s₁ * s₂).1 s₃.1 * orbBeta G α J hα O (s₁ * s₂) s₃ := by
    unfold shapiroOmega
    rw [hs₁₂]
  have hω_1_2 : shapiroOmega G α J hα g₁ g₂ (g₃ • j) =
      α.toFun g₁ g₂ r₁ * (α.toFun g₁ r₂ s₂.1)⁻¹ *
        α.toFun r₃ s₁.1 s₂.1 * orbBeta G α J hα O s₁ s₂ := by
    unfold shapiroOmega
    have hO : orb G J (g₃ • j) = O := orb_smul G J g₃ j
    have hsmul1 : g₂ • (g₃ • j) = (g₂ * g₃) • j := (mul_smul g₂ g₃ j).symm
    have hsmul2 : (g₁ * g₂) • (g₃ • j) = ((g₁ * g₂) * g₃) • j := (mul_smul (g₁ * g₂) g₃ j).symm
    have heq_beta :
        orbBeta G α J hα (orb G J (g₃ • j))
          (stabElemAt G J g₁ g₂ (g₃ • j)) (stabElem G J g₂ (g₃ • j)) =
          orbBeta G α J hα O s₁ s₂ := by
      have hcast : ∀ (O' : Quotient (MulAction.orbitRel G J)) (hOO : O' = O)
          (x y : MulAction.stabilizer G O'.out),
          x.1 = s₁.1 → y.1 = s₂.1 →
          orbBeta G α J hα O' x y = orbBeta G α J hα O s₁ s₂ := by
        intro O' hOO x y hx hy
        subst hOO
        have hx' : x = s₁ := Subtype.ext hx
        have hy' : y = s₂ := Subtype.ext hy
        rw [hx', hy']
      apply hcast (orb G J (g₃ • j)) hO
      · change (rep G J (g₁ • (g₂ • (g₃ • j))))⁻¹ * g₁ * rep G J (g₂ • (g₃ • j)) = r₃⁻¹ * g₁ * r₂
        rw [hsmul1, ← mul_smul, ← mul_assoc]
      · change (rep G J (g₂ • (g₃ • j)))⁻¹ * g₂ * rep G J (g₃ • j) =
          (rep G J (g₂ • (g₃ • j)))⁻¹ * g₂ * rep G J (g₃ • j)
        rfl
    have heq_s2 : (stabElem G J g₂ (g₃ • j)).1 = s₂.1 := rfl
    have heq_s1 : (stabElemAt G J g₁ g₂ (g₃ • j)).1 = s₁.1 := by
      change (rep G J (g₁ • (g₂ • (g₃ • j))))⁻¹ * g₁ * rep G J (g₂ • (g₃ • j)) = r₃⁻¹ * g₁ * r₂
      rw [hsmul1, ← mul_smul, ← mul_assoc]
    rw [heq_beta, heq_s2, heq_s1, hsmul1, hsmul2]
  have hω_1_23 : shapiroOmega G α J hα g₁ (g₂ * g₃) j =
      α.toFun g₁ (g₂ * g₃) r₀ * (α.toFun g₁ r₂ (s₂ * s₃).1)⁻¹ *
        α.toFun r₃ s₁.1 (s₂ * s₃).1 * orbBeta G α J hα O s₁ (s₂ * s₃) := by
    unfold shapiroOmega
    rw [hs₂₃, hs₁_at, ← mul_assoc]
  have hω_2_3 : shapiroOmega G α J hα g₂ g₃ j =
      α.toFun g₂ g₃ r₀ * (α.toFun g₂ r₁ s₃.1)⁻¹ *
        α.toFun r₂ s₂.1 s₃.1 * orbBeta G α J hα O s₂ s₃ := rfl
  rw [hω_12_3, hω_1_2, hω_1_23, hω_2_3]
  have E1 := congrArg Subtype.val (α.cocycle g₁ g₂ g₃ r₀)
  have E2 := congrArg Subtype.val (α.cocycle g₁ g₂ r₁ s₃.1)
  have E3 := congrArg Subtype.val (α.cocycle g₁ r₂ s₂.1 s₃.1)
  have E4 := congrArg Subtype.val (α.cocycle r₃ s₁.1 s₂.1 s₃.1)
  have Eβ := congrArg Subtype.val ((orbBeta_spec G α J hα O).1 s₁ s₂ s₃)
  simp only [circle_coe_mul, ← hr₁s₃, ← hr₂s₂, ← hr₃s₁] at E1 E2 E3 E4 Eβ
  apply Subtype.ext
  simp only [circle_coe_mul, circle_coe_inv, Subgroup.coe_mul]
  have hne := circle_ne_zero
  field_simp [hne]
  have hc1 : (α.toFun g₁ g₂ (r₁ * s₃.1) : ℂ) ≠ 0 := hne _
  have hc2 : (α.toFun g₁ (r₂ * s₂.1) s₃.1 : ℂ) ≠ 0 := hne _
  have hc3 : (α.toFun (r₃ * s₁.1) s₂.1 s₃.1 : ℂ) ≠ 0 := hne _
  have hc4 : (α.toFun s₁.1 s₂.1 s₃.1 : ℂ) ≠ 0 := hne _
  apply mul_right_cancel₀ hc1
  apply mul_right_cancel₀ hc2
  apply mul_right_cancel₀ hc3
  apply mul_right_cancel₀ hc4
  calc _ = ((α.toFun (g₁ * g₂) g₃ r₀ : ℂ) * α.toFun g₁ g₂ (r₁ * s₃.1)) *
        ((α.toFun g₂ r₁ s₃.1 : ℂ) * α.toFun g₁ (r₂ * s₂.1) s₃.1 * α.toFun g₁ g₂ r₁) *
        ((α.toFun (r₃ * s₁.1) s₂.1 s₃.1 : ℂ) * α.toFun g₁ r₂ (s₂.1 * s₃.1)) *
        ((α.toFun s₁.1 s₂.1 s₃.1 : ℂ) * α.toFun r₃ (s₁.1 * s₂.1) s₃.1 * α.toFun r₃ s₁.1 s₂.1) *
        ((orbBeta G α J hα O s₁ s₂ : ℂ) * orbBeta G α J hα O (s₁ * s₂) s₃) := by ring
    _ = ((α.toFun g₂ g₃ r₀ : ℂ) * α.toFun g₁ (g₂ * g₃) r₀ * α.toFun g₁ g₂ g₃) *
        ((α.toFun (g₁ * g₂) r₁ s₃.1 : ℂ) * α.toFun g₁ g₂ (r₁ * s₃.1)) *
        ((α.toFun r₂ s₂.1 s₃.1 : ℂ) * α.toFun g₁ (r₂ * s₂.1) s₃.1 * α.toFun g₁ r₂ s₂.1) *
        ((α.toFun (r₃ * s₁.1) s₂.1 s₃.1 : ℂ) * α.toFun r₃ s₁.1 (s₂.1 * s₃.1)) *
        ((α.toFun s₁.1 s₂.1 s₃.1 : ℂ) * orbBeta G α J hα O s₂ s₃ *
          orbBeta G α J hα O s₁ (s₂ * s₃)) := by
          rw [← E1, E2, ← E3, E4, ← Eβ]
    _ = _ := by ring

noncomputable def permModCat : VecGModCat G α where
  I := J
  fintypeI := inferInstance
  decEqI := inferInstance
  act g :=
    { obj := fun X => ⟨fun j => X.obj (g⁻¹ • j)⟩
      map := fun f j => f (g⁻¹ • j)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  actAdditive g := { map_add := fun {_ _ _ _} => rfl }
  actLinear g := { map_smul := fun _ _ => rfl }
  mulIso g₁ g₂ :=
    { hom :=
        { app := fun X j =>
            cVal (shapiroOmega G α J hα g₁ g₂ ((g₁ * g₂)⁻¹ • j)) •
              eqToHom (congrArg X.obj (show (g₁ * g₂)⁻¹ • j = g₂⁻¹ • (g₁⁻¹ • j) by
                rw [mul_inv_rev, mul_smul]))
          naturality := fun X Y f => funext fun j => by
            dsimp only [Functor.comp_obj, Functor.comp_map]
            change f ((g₁ * g₂)⁻¹ • j) ≫ ((_ : ℂ) • eqToHom _) =
              ((_ : ℂ) • eqToHom _) ≫ f (g₂⁻¹ • (g₁⁻¹ • j))
            rw [Linear.comp_smul, Linear.smul_comp]
            congr 1
            exact eqToHom_obj_nat f (show (g₁ * g₂)⁻¹ • j = g₂⁻¹ • (g₁⁻¹ • j) by
              rw [mul_inv_rev, mul_smul]) }
      inv :=
        { app := fun X j =>
            cVal (shapiroOmega G α J hα g₁ g₂ ((g₁ * g₂)⁻¹ • j))⁻¹ •
              eqToHom (congrArg X.obj (show g₂⁻¹ • (g₁⁻¹ • j) = (g₁ * g₂)⁻¹ • j by
                rw [mul_inv_rev, mul_smul]))
          naturality := fun X Y f => funext fun j => by
            dsimp only [Functor.comp_obj, Functor.comp_map]
            change f (g₂⁻¹ • (g₁⁻¹ • j)) ≫ ((_ : ℂ) • eqToHom _) =
              ((_ : ℂ) • eqToHom _) ≫ f ((g₁ * g₂)⁻¹ • j)
            rw [Linear.comp_smul, Linear.smul_comp]
            congr 1
            exact eqToHom_obj_nat f (show g₂⁻¹ • (g₁⁻¹ • j) = (g₁ * g₂)⁻¹ • j by
              rw [mul_inv_rev, mul_smul]) }
      hom_inv_id := NatTrans.ext (funext fun X => funext fun j => by
        dsimp only [NatTrans.comp_app, NatTrans.id_app]
        rw [vecCat_comp_app, vecCat_id_app, Linear.smul_comp, Linear.comp_smul, smul_smul,
          ← cVal_mul, mul_inv_cancel, cVal_one, one_smul, eqToHom_trans, eqToHom_refl])
      inv_hom_id := NatTrans.ext (funext fun X => funext fun j => by
        dsimp only [NatTrans.comp_app, NatTrans.id_app]
        rw [vecCat_comp_app, vecCat_id_app, Linear.smul_comp, Linear.comp_smul, smul_smul,
          ← cVal_mul, inv_mul_cancel, cVal_one, one_smul, eqToHom_trans, eqToHom_refl]) }
  oneIso :=
    { hom :=
        { app := fun X j => eqToHom (congrArg X.obj (show j = (1 : G)⁻¹ • j by
            rw [inv_one, one_smul]))
          naturality := fun X Y f => funext fun j => by
            dsimp only [Functor.id_obj, Functor.id_map]
            exact eqToHom_obj_nat f (show j = (1 : G)⁻¹ • j by rw [inv_one, one_smul]) }
      inv :=
        { app := fun X j => eqToHom (congrArg X.obj (show (1 : G)⁻¹ • j = j by
            rw [inv_one, one_smul]))
          naturality := fun X Y f => funext fun j => by
            dsimp only [Functor.id_obj, Functor.id_map]
            exact eqToHom_obj_nat f (show (1 : G)⁻¹ • j = j by rw [inv_one, one_smul]) }
      hom_inv_id := NatTrans.ext (funext fun X => funext fun j => by
        dsimp only [NatTrans.comp_app, NatTrans.id_app]
        rw [vecCat_comp_app, vecCat_id_app, eqToHom_trans, eqToHom_refl])
      inv_hom_id := NatTrans.ext (funext fun X => funext fun j => by
        dsimp only [NatTrans.comp_app, NatTrans.id_app]
        rw [vecCat_comp_app, vecCat_id_app, eqToHom_trans, eqToHom_refl]) }
  pentagon g₁ g₂ g₃ X := by
    funext j
    dsimp only []
    rw [vecCat_comp_app, vecCat_smul_app, vecCat_comp_app, vecCat_comp_app, eqToHom_vecCat_app]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_trans]
    let j₀ := ((g₁ * g₂) * g₃)⁻¹ • j
    have hj1 : (g₁ * g₂)⁻¹ • j = g₃ • j₀ := by
      calc (g₁ * g₂)⁻¹ • j = g₃ • (g₃⁻¹ • ((g₁ * g₂)⁻¹ • j)) := (smul_inv_smul g₃ _).symm
        _ = g₃ • j₀ := by dsimp only [j₀]; rw [mul_inv_rev (g₁ * g₂) g₃, mul_smul]
    have hj2 : (g₁ * (g₂ * g₃))⁻¹ • j = j₀ := by
      dsimp only [j₀]
      rw [mul_assoc]
    have hj3 : ((g₂ * g₃)⁻¹ * g₁⁻¹) • j = j₀ := by
      dsimp only [j₀]
      rw [← mul_inv_rev, mul_assoc]
    have hsc :
        cVal (shapiroOmega G α J hα g₁ g₂ ((g₁ * g₂)⁻¹ • j)) *
            cVal (shapiroOmega G α J hα (g₁ * g₂) g₃ (((g₁ * g₂) * g₃)⁻¹ • j)) =
          cVal (α.toFun g₁ g₂ g₃) *
            (cVal (shapiroOmega G α J hα g₂ g₃ (((g₂ * g₃)⁻¹ * g₁⁻¹) • j)) *
              cVal (shapiroOmega G α J hα g₁ (g₂ * g₃) ((g₁ * (g₂ * g₃))⁻¹ • j))) := by
      rw [hj1, hj2, hj3]
      have hp := congrArg cVal (shapiroOmega_pentagon G α J hα g₁ g₂ g₃ j₀)
      simp only [cVal_mul] at hp
      linear_combination hp
    exact congr_arg₂ (· • ·) hsc rfl
  unit_left g X := by
    funext j
    dsimp only []
    rw [vecCat_comp_app, shapiroOmega_one_left, cVal_one, one_smul,
      eqToHom_vecCat_app, eqToHom_trans]
  unit_right g X := by
    funext j
    dsimp only []
    rw [vecCat_comp_app, shapiroOmega_one_right, cVal_one, one_smul,
      eqToHom_vecCat_app, eqToHom_trans]

lemma permModCat_actOnIndex (g : G) (j : J) :
    actOnIndex (permModCat G α J hα) g j = g • j := by
  by_contra hne
  have h0 : Module.finrank ℂ
      ((((permModCat G α J hα).act g).obj (simpleObj j)).obj (g • j)) = 0 :=
    (actOnIndex_spec (permModCat G α J hα) g j).2 (g • j) (Ne.symm hne)
  have h1 : Module.finrank ℂ
      ((((permModCat G α J hα).act g).obj (simpleObj j)).obj (g • j)) = 1 := by
    change Module.finrank ℂ (simpleSpace j (g⁻¹ • (g • j))) = 1
    rw [inv_smul_smul]
    exact finrank_simpleSpace_self j
  omega

lemma permModCat_evCoevAct (g : G) (η : 𝟭 (VecCat J) ⟶ 𝟭 (VecCat J)) :
    endIdEquiv J (evCoevAct (permModCat G α J hα) g η) =
      fun j => endIdEquiv J η (g⁻¹ • j) := by
  have h := evCoevAct_eq_perm (permModCat G α J hα) g η
  funext j
  have hj := congr_fun h j
  rw [permModCat_actOnIndex G α J hα g⁻¹ j] at hj
  exact hj

end Shapiro

lemma backward_direction {G : Type} [Group G] (α : NormalizedThreeCocycle G)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAlphaAdmissiblePermRep α ρ) :
    ∃ M : VecGModCat G α, IsRealizedBy ρ M := by
  rcases hρ with ⟨J, hfinJ, hactJ, e, he, hα⟩
  let _ : DecidableEq J := Classical.decEq J
  refine ⟨permModCat G α J hα, (endIdEquiv J).trans e, fun g η => ?_⟩
  change e (endIdEquiv J (evCoevAct (permModCat G α J hα) g η)) = ρ g (e (endIdEquiv J η))
  rw [permModCat_evCoevAct G α J hα g η, he g (endIdEquiv J η)]

lemma q4_char (G : Type) [Group G] [Fintype G] (α : NormalizedThreeCocycle G)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    (∃ M : VecGModCat G α, IsRealizedBy ρ M) ↔ IsAlphaAdmissiblePermRep α ρ :=
  ⟨fun ⟨M, hM⟩ => forward_direction ρ M hM, backward_direction α ρ⟩

lemma q1_char (G : Type) [Group G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    (∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
      IsPermRep ρ := by
  rw [q4_char]
  constructor
  · rintro ⟨J, hfinJ, hactJ, e, he, _⟩
    exact ⟨J, hfinJ, hactJ, e, he⟩
  · rintro ⟨J, hfinJ, hactJ, e, he⟩
    refine ⟨J, hfinJ, hactJ, e, he, fun j => ⟨fun _ _ => 1, fun _ _ _ => ?_⟩⟩
    simp [NormalizedThreeCocycle.trivial]

/-- The augmentation ideal `{f : G → ℂ | ∑ x, f x = 0}` inside the regular representation. -/
def AugIdeal (G : Type) [Fintype G] : Submodule ℂ (G → ℂ) where
  carrier := { f | ∑ x : G, f x = 0 }
  add_mem' := fun {f₁ f₂} h₁ h₂ => by
    change ∑ x : G, (f₁ x + f₂ x) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by change ∑ _ : G, (0 : ℂ) = 0; simp
  smul_mem' := fun c {f} hf => by
    change ∑ x : G, c * f x = 0
    rw [← Finset.mul_sum, hf, mul_zero]

/-- Left regular `G`-representation restricted to `AugIdeal G`. -/
def augRep (G : Type) [Group G] [Fintype G] : Representation ℂ G (AugIdeal G) where
  toFun g :=
    { toFun := fun v => ⟨fun x => v.1 (g⁻¹ * x), by
        change ∑ x : G, v.1 (g⁻¹ * x) = 0
        rw [Fintype.sum_equiv (Equiv.mulLeft g⁻¹) (fun x => v.1 (g⁻¹ * x)) v.1 (fun _ => rfl)]
        exact v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v x
    change v.1 ((1 : G)⁻¹ * x) = v.1 x
    rw [inv_one, one_mul]
  map_mul' g h := by
    ext v x
    change v.1 ((g * h)⁻¹ * x) = v.1 (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

lemma q2_char (G : Type) [Group G] [Fintype G] :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V),
      ∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
    Subsingleton G := by
  constructor
  · intro hall
    by_contra hns
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hns
    rcases exists_ne (1 : G) with ⟨g₀, hg₀⟩
    have hperm : IsPermRep (augRep G) := (q1_char G (AugIdeal G) (augRep G)).mp (hall _ (augRep G))
    rcases hperm with ⟨J, hfinJ, hactJ, e, he⟩
    let _ : DecidableEq G := Classical.decEq G
    let f₀ : G → ℂ := fun x => if x = 1 then 1 else if x = g₀ then -1 else 0
    have hf₀_mem : f₀ ∈ AugIdeal G := by
      change ∑ x : G, f₀ x = 0
      have hsplit : ∑ x : G, f₀ x = f₀ 1 + f₀ g₀ := by
        rw [← Finset.sum_pair hg₀.symm]
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [f₀, hx.1, hx.2]
      rw [hsplit]
      simp [f₀, hg₀]
    let v₀ : AugIdeal G := ⟨f₀, hf₀_mem⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : v₀.1 1 = 0 := by rw [h0]; rfl
      simp [v₀, f₀] at h1
    have hJ : Nonempty J := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have : Subsingleton (J → ℂ) := inferInstance
      have hzero : e.symm v₀ = 0 := Subsingleton.elim _ _
      exact hv₀_ne (by rw [← e.apply_symm_apply v₀, hzero, map_zero])
    rcases hJ with ⟨j₀⟩
    let constOne : J → ℂ := fun _ => 1
    have hconst_ne : constOne ≠ 0 := by
      intro h0
      have h1 : constOne j₀ = 0 := congr_fun h0 j₀
      exact one_ne_zero h1
    let v := e constOne
    have hv_ne : v ≠ 0 := fun h0 => by
      dsimp only [v] at h0
      exact hconst_ne (e.injective (by rw [h0, map_zero]))
    have hv_fixed : ∀ g : G, augRep G g v = v := by
      intro g
      have h := (he g constOne).symm
      exact h
    have hv_const : ∀ x : G, v.1 x = v.1 1 := by
      intro x
      have h := congrArg (fun u : AugIdeal G => u.1 1) (hv_fixed x⁻¹)
      change v.1 ((x⁻¹)⁻¹ * 1) = v.1 1 at h
      simpa only [inv_inv, mul_one] using h
    have hsum : (Fintype.card G : ℂ) * v.1 1 = 0 := by
      have h0 : ∑ x : G, v.1 x = 0 := v.2
      simp only [hv_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
      exact h0
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv1 : v.1 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
    apply hv_ne
    apply Subtype.ext
    funext x
    rw [hv_const x, hv1]
    rfl
  · intro hsub V _ _ _ ρ
    rw [q1_char]
    let J := Fin (Module.finrank ℂ V)
    let _ : MulAction G J :=
      { smul := fun _ j => j
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    have hfin : Module.finrank ℂ (J → ℂ) = Module.finrank ℂ V := by
      simp [J]
    refine ⟨J, inferInstance, inferInstance, LinearEquiv.ofFinrankEq (J → ℂ) V hfin, ?_⟩
    intro g f
    have hg : g = 1 := Subsingleton.elim g 1
    subst hg
    simp [map_one]

theorem solve_main :
    (∀ (G : Type) [Group G] [Fintype G] (α : NormalizedThreeCocycle G) (M : VecGModCat G α),
      (∀ (g h l : G) (F : VecCat M.I ⥤ VecCat M.I) [F.Additive] [F.Linear ℂ] (X : VecCat M.I),
        (diagMulIso M (g * h) l F).hom.app X ≫
            (diagMulIso M g h (diagAct M l F)).hom.app X =
          eqToHom (congrArg (fun x => (diagAct M x F).obj X) (mul_assoc g h l)) ≫
            (diagMulIso M g (h * l) F).hom.app X ≫
            (M.act g).map ((diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X))) ∧
      (∀ (g h : G) (X : VecCat M.I),
        (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X ≫
            (M.act g).map ((coevModIso M h).hom.app ((M.act g⁻¹).obj X)) ≫
            (coevModIso M g).hom.app X =
          (coevModIso M (g * h)).hom.app X) ∧
      evCoevAct M 1 = LinearMap.id ∧
      (∀ g h : G, evCoevAct M (g * h) = (evCoevAct M g).comp (evCoevAct M h))) ∧
    (∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
      (∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
        IsPermRep ρ) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V),
        ∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
      Subsingleton G) ∧
    (∀ (G : Type) [Group G] [Fintype G] (α : NormalizedThreeCocycle G)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V),
      (∃ M : VecGModCat G α, IsRealizedBy ρ M) ↔ IsAlphaAdmissiblePermRep α ρ) :=
  ⟨fun _ _ _ _ M =>
    ⟨fun g h l F _ _ X => diagMulIso_pentagon M g h l F X,
     fun g h X => coevModIso_coherence M g h X,
     evCoevAct_one M,
     evCoevAct_mul M⟩,
   fun G _ _ V _ _ _ ρ => q1_char G V ρ,
   fun G _ _ => q2_char G,
   fun G _ _ α V _ _ _ ρ => q4_char G α V ρ⟩

end OMA.P_mo_337926

theorem OMA.solution : type_of% @OMA.S_mo_337926.main :=
  OMA.P_mo_337926.solve_main
