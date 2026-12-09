import OMAStatements.S_mo_144844

namespace OMA.P_mo_144844

open OMA.S_mo_144844

/-! ### Helper lemmas for `HEq` composition and `Sigma` equality -/

private lemma comp_heq_right (C : Cat) {X X' Y Z : C.Obj} (hX : X = X')
    (g : C.Hom Y Z) (f : C.Hom X Y) (f' : C.Hom X' Y) (hf : HEq f f') :
    HEq (C.comp g f) (C.comp g f') := by
  cases hX
  cases eq_of_heq hf
  exact HEq.rfl

private lemma sigma_hom_ext {G : Grp} {C : Cat} {A : CatAction G C} {X Y : C.Obj}
    {p q : Σ g : G.G, C.Hom ((A.F g).obj X) Y}
    (h1 : p.1 = q.1) (h2 : HEq p.2 q.2) : p = q := by
  cases p; cases q
  simp only at h1 h2
  subst h1
  cases eq_of_heq h2
  rfl

/-! ### Part 1: Explicit Pseudo 2-Colimit `orbitCat A` = `C // G` -/

private def orbitCat {G : Grp} {C : Cat} (A : CatAction G C) : Cat where
  Obj := C.Obj
  Hom X Y := Σ g : G.G, C.Hom ((A.F g).obj X) Y
  id X := ⟨G.one, A.u X⟩
  comp {X _ _} β α :=
    ⟨G.mul β.1 α.1, C.comp β.2 (C.comp ((A.F β.1).map α.2) (A.i β.1 α.1 X))⟩
  id_comp {X Y} α := by
    apply sigma_hom_ext (G.one_mul α.1)
    change HEq (C.comp (A.u Y) (C.comp ((A.F G.one).map α.2) (A.i G.one α.1 X))) α.2
    rw [← C.comp_assoc, A.u_nat α.2, C.comp_assoc]
    have h1 := comp_heq_right C (congrArg (fun g => (A.F g).obj X) (G.one_mul α.1))
      α.2 (C.comp (A.u ((A.F α.1).obj X)) (A.i G.one α.1 X)) (C.id ((A.F α.1).obj X))
      (A.i_unit_left α.1 X)
    rw [C.comp_id] at h1
    exact h1
  comp_id {X _} α := by
    apply sigma_hom_ext (G.mul_one α.1)
    change HEq (C.comp α.2 (C.comp ((A.F α.1).map (A.u X)) (A.i α.1 G.one X))) α.2
    have h1 := comp_heq_right C (congrArg (fun g => (A.F g).obj X) (G.mul_one α.1))
      α.2 (C.comp ((A.F α.1).map (A.u X)) (A.i α.1 G.one X)) (C.id ((A.F α.1).obj X))
      (A.i_unit_right α.1 X)
    rw [C.comp_id] at h1
    exact h1
  comp_assoc {W X Y _} γ β α := by
    apply sigma_hom_ext (G.mul_assoc γ.1 β.1 α.1)
    change HEq
      (C.comp (C.comp γ.2 (C.comp ((A.F γ.1).map β.2) (A.i γ.1 β.1 X)))
        (C.comp ((A.F (G.mul γ.1 β.1)).map α.2) (A.i (G.mul γ.1 β.1) α.1 W)))
      (C.comp γ.2 (C.comp ((A.F γ.1).map (C.comp β.2 (C.comp ((A.F β.1).map α.2) (A.i β.1 α.1 W))))
        (A.i γ.1 (G.mul β.1 α.1) W)))
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (A.i γ.1 β.1 X),
      A.i_nat γ.1 β.1 α.2, C.comp_assoc]
    rw [(A.F γ.1).map_comp, (A.F γ.1).map_comp, C.comp_assoc, C.comp_assoc]
    have h1 := comp_heq_right C
      (congrArg (fun g => (A.F g).obj W) (G.mul_assoc γ.1 β.1 α.1))
      (C.comp γ.2 (C.comp ((A.F γ.1).map β.2) ((A.F γ.1).map ((A.F β.1).map α.2))))
      (C.comp (A.i γ.1 β.1 ((A.F α.1).obj W)) (A.i (G.mul γ.1 β.1) α.1 W))
      (C.comp ((A.F γ.1).map (A.i β.1 α.1 W)) (A.i γ.1 (G.mul β.1 α.1) W))
      (A.i_cocycle γ.1 β.1 α.1 W)
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc] at h1
    exact h1

private def orbitIncl {G : Grp} {C : Cat} (A : CatAction G C) : Functor C (orbitCat A) where
  obj X := X
  map {X _} f := ⟨G.one, C.comp f (A.u X)⟩
  map_id X := congrArg (Sigma.mk G.one) (C.id_comp (A.u X))
  map_comp {X Y _} g f := by
    apply sigma_hom_ext (G.one_mul G.one).symm
    change HEq (C.comp (C.comp g f) (A.u X))
      (C.comp (C.comp g (A.u Y)) (C.comp ((A.F G.one).map (C.comp f (A.u X))) (A.i G.one G.one X)))
    rw [C.comp_assoc g f (A.u X), C.comp_assoc g (A.u Y), ← C.comp_assoc (A.u Y),
      A.u_nat (C.comp f (A.u X)), C.comp_assoc, C.comp_assoc]
    have h2 := comp_heq_right C (congrArg (fun k => (A.F k).obj X) (G.one_mul G.one))
      (C.comp g (C.comp f (A.u X)))
      (C.comp (A.u ((A.F G.one).obj X)) (A.i G.one G.one X))
      (C.id ((A.F G.one).obj X))
      (A.i_unit_left G.one X)
    rw [C.comp_id] at h2
    rw [C.comp_assoc, C.comp_assoc] at h2
    exact h2.symm

private def orbitJ {G : Grp} {C : Cat} (A : CatAction G C) (g : G.G) (X : C.Obj) :
    (orbitCat A).Hom X ((A.F g).obj X) :=
  ⟨g, C.id ((A.F g).obj X)⟩

private lemma orbitJ_isIso {G : Grp} {C : Cat} (A : CatAction G C) (g : G.G) (X : C.Obj) :
    IsIso (orbitCat A) (orbitJ A g X) := by
  let invM : (orbitCat A).Hom ((A.F g).obj X) X :=
    ⟨G.inv g, C.comp (A.u X) (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X))⟩
  refine ⟨invM, ?_, ?_⟩
  · apply sigma_hom_ext (G.inv_mul g)
    change HEq
      (C.comp (C.comp (A.u X) (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)))
        (C.comp ((A.F (G.inv g)).map (C.id ((A.F g).obj X))) (A.i (G.inv g) g X)))
      (A.u X)
    rw [(A.F (G.inv g)).map_id, C.id_comp, C.comp_assoc]
    have hc : HEq (C.comp (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)) (A.i (G.inv g) g X))
        (C.id ((A.F G.one).obj X)) := by
      have hcast : HEq (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)) (A.iInv (G.inv g) g X) :=
        cast_heq _ _
      have h1 : ∀ {Z₁ Z₂ : C.Obj} (hZ : Z₁ = Z₂) (p : C.Hom ((A.F (G.inv g)).obj ((A.F g).obj X)) Z₁)
          (q : C.Hom ((A.F (G.inv g)).obj ((A.F g).obj X)) Z₂),
          HEq p q → HEq (C.comp p (A.i (G.inv g) g X)) (C.comp q (A.i (G.inv g) g X)) := by
        intro Z₁ Z₂ hZ p q hpq
        cases hZ; cases eq_of_heq hpq; exact HEq.rfl
      have h2 := h1 (congrArg (fun k => (A.F k).obj X) (G.inv_mul g)).symm _ _ hcast
      rw [A.i_inv_left] at h2
      have hid : ∀ {k₁ k₂ : G.G}, k₁ = k₂ →
          HEq (C.id ((A.F k₁).obj X)) (C.id ((A.F k₂).obj X)) := by
        intro k₁ k₂ hk; subst hk; exact HEq.rfl
      exact h2.trans (hid (G.inv_mul g))
    have hfin := comp_heq_right C (congrArg (fun k => (A.F k).obj X) (G.inv_mul g))
      (A.u X) _ (C.id ((A.F G.one).obj X)) hc
    rw [C.comp_id] at hfin
    exact hfin
  · apply sigma_hom_ext (G.mul_inv g)
    change HEq
      (C.comp (C.id ((A.F g).obj X))
        (C.comp ((A.F g).map (C.comp (A.u X) (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X))))
          (A.i g (G.inv g) ((A.F g).obj X))))
      (A.u ((A.F g).obj X))
    rw [C.id_comp, (A.F g).map_comp, C.comp_assoc]
    -- Show the right composition is HEq to `(A.u ((A.F g).obj X))` by left-cancelling `iInv` via cocycle!
    -- Even simpler: prove `orbitJ A (G.inv g) ((A.F g).obj X)` has right-inverse? No, use `i_cocycle g (G.inv g) g X`!
    -- Let `c1 = cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X) : Hom (F (g⁻¹) (F g X)) (F 1 X)`.
    -- Actually, we can prove `HEq (C.comp ((A.F g).map (C.comp (A.u X) c1)) (A.i g (G.inv g) ((A.F g).obj X))) (A.u ((A.F g).obj X))`
    -- by composing on the right with `A.i (G.mul g (G.inv g)) g X` (which is an iso!)!
    have hCoc := A.i_cocycle g (G.inv g) g X
    -- `hCoc : HEq (C.comp (A.i g (G.inv g) (F g X)) (A.i (g * g⁻¹) g X)) (C.comp ((F g).map (A.i g⁻¹ g X)) (A.i g (g⁻¹ * g) X))`
    have hCancel : ∀ {Z₁ Z₂ : C.Obj} (hZ : Z₁ = Z₂)
        (f₁ : C.Hom Z₁ ((A.F g).obj X)) (f₂ : C.Hom Z₂ ((A.F g).obj X))
        (p : C.Hom ((A.F (G.mul (G.mul g (G.inv g)) g)).obj X) Z₁)
        (q : C.Hom ((A.F (G.mul (G.mul g (G.inv g)) g)).obj X) Z₂),
        HEq p q → IsIso C p → C.comp f₁ p = C.comp f₂ q → HEq f₁ f₂ := by
      intro Z₁ Z₂ hZ f₁ f₂ p q hpq ⟨pInv, _, hpR⟩ heq
      cases hZ
      have hp : p = q := eq_of_heq hpq
      rw [← hp] at heq
      have h2 := congrArg (fun k => C.comp k pInv) heq
      rw [C.comp_assoc, C.comp_assoc, hpR, C.comp_id, C.comp_id] at h2
      exact heq_of_eq h2
    -- Use `p := A.i (G.mul g (G.inv g)) g X` and `q := cast (by rw [G.mul_inv g]) (A.i G.one g X)`
    let q : C.Hom ((A.F (G.mul (G.mul g (G.inv g)) g)).obj X) ((A.F G.one).obj ((A.F g).obj X)) :=
      cast (by rw [G.mul_inv g]) (A.i G.one g X)
    -- Wait: `A.i (G.mul g (G.inv g)) g X` has domain `F ((g*g⁻¹)*g) X`, whereas `A.i G.one g X` has domain `F (1*g) X`.
    -- Better: just prove `comp (A.comp f1 p) = comp f2 q` after `cases (G.mul_inv g)`? No, `G.mul_inv g` is not a var.
    -- Use `HEq` version of cancellation!
    have hCancelHEq : ∀ {W₁ W₂ Z₁ Z₂ : C.Obj} (hW : W₁ = W₂) (hZ : Z₁ = Z₂)
        (f₁ : C.Hom Z₁ ((A.F g).obj X)) (f₂ : C.Hom Z₂ ((A.F g).obj X))
        (p : C.Hom W₁ Z₁) (q : C.Hom W₂ Z₂),
        HEq p q → IsIso C p → HEq (C.comp f₁ p) (C.comp f₂ q) → HEq f₁ f₂ := by
      intro W₁ W₂ Z₁ Z₂ hW hZ f₁ f₂ p q hpq ⟨pInv, _, hpR⟩ heq
      cases hW; cases hZ
      have hp : p = q := eq_of_heq hpq
      rw [← hp] at heq
      have h2 := congrArg (fun k => C.comp k pInv) (eq_of_heq heq)
      rw [C.comp_assoc, C.comp_assoc, hpR, C.comp_id, C.comp_id] at h2
      exact heq_of_eq h2
    have hPi : HEq (A.i (G.mul g (G.inv g)) g X) (A.i G.one g X) := by
      have hEq : G.mul g (G.inv g) = G.one := G.mul_inv g
      generalize hgg : G.mul g (G.inv g) = k at hEq ⊢
      subst hEq
      exact HEq.rfl
    apply hCancelHEq
      (congrArg (fun k => (A.F (G.mul k g)).obj X) (G.mul_inv g))
      (congrArg (fun k => (A.F k).obj ((A.F g).obj X)) (G.mul_inv g))
      _ (A.u ((A.F g).obj X))
      (A.i (G.mul g (G.inv g)) g X) (A.i G.one g X)
      hPi ⟨A.iInv (G.mul g (G.inv g)) g X, A.i_inv_left _ _ _, A.i_inv_right _ _ _⟩
    -- Goal: HEq (C.comp (C.comp ((F g).map (u X)) (C.comp ((F g).map c1) (i g g⁻¹ (F g X)))) (i (g*g⁻¹) g X))
    --           (C.comp (u (F g X)) (i 1 g X))
    -- RHS is HEq to `C.id ((A.F g).obj X)` by `A.i_unit_left g X`!
    -- LHS = C.comp ((F g).map (u X)) (C.comp ((F g).map c1) (C.comp (i g g⁻¹ (F g X)) (i (g*g⁻¹) g X)))
    --     ≍ C.comp ((F g).map (u X)) (C.comp ((F g).map c1) (C.comp ((F g).map (i g⁻¹ g X)) (i g (g⁻¹*g) X))) [by hCoc]
    --     ≍ C.comp ((F g).map (u X)) (C.comp ((F g).map (C.id (F 1 X))) (i g 1 X)) [by c1 ∘ i = id]
    --     = C.comp ((F g).map (u X)) (i g 1 X) ≍ C.id ((A.F g).obj X) [by A.i_unit_right g X]!
    rw [C.comp_assoc, C.comp_assoc]
    have hStep1 := comp_heq_right C
      (congrArg (fun k => (A.F k).obj X) (G.mul_assoc g (G.inv g) g))
      (C.comp ((A.F g).map (A.u X)) ((A.F g).map (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X))))
      (C.comp (A.i g (G.inv g) ((A.F g).obj X)) (A.i (G.mul g (G.inv g)) g X))
      (C.comp ((A.F g).map (A.i (G.inv g) g X)) (A.i g (G.mul (G.inv g) g) X))
      hCoc
    rw [C.comp_assoc, C.comp_assoc] at hStep1
    -- Now simplify `((F g).map c1) ∘ ((F g).map (i g⁻¹ g X)) ∘ (i g (g⁻¹*g) X)`
    have hStep2 : HEq
        (C.comp ((A.F g).map (A.u X))
          (C.comp ((A.F g).map (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)))
            (C.comp ((A.F g).map (A.i (G.inv g) g X)) (A.i g (G.mul (G.inv g) g) X))))
        (C.comp ((A.F g).map (A.u X)) (A.i g G.one X)) := by
      have hEq : G.mul (G.inv g) g = G.one := G.inv_mul g
      have hInner : HEq
          (C.comp ((A.F g).map (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)))
            (C.comp ((A.F g).map (A.i (G.inv g) g X)) (A.i g (G.mul (G.inv g) g) X)))
          (A.i g G.one X) := by
        rw [← C.comp_assoc, ← (A.F g).map_comp]
        have hcomp : HEq
            (C.comp (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)) (A.i (G.inv g) g X))
            (C.id ((A.F G.one).obj X)) := by
          have h1 : ∀ {Z₁ Z₂ : C.Obj} (hZ : Z₁ = Z₂)
              (p : C.Hom ((A.F (G.inv g)).obj ((A.F g).obj X)) Z₁)
              (q : C.Hom ((A.F (G.inv g)).obj ((A.F g).obj X)) Z₂),
              HEq p q → HEq (C.comp p (A.i (G.inv g) g X)) (C.comp q (A.i (G.inv g) g X)) := by
            intro Z₁ Z₂ hZ p q hpq
            cases hZ; cases eq_of_heq hpq; exact HEq.rfl
          have h2 := h1 (congrArg (fun k => (A.F k).obj X) hEq).symm
            (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X))
            (A.iInv (G.inv g) g X) (cast_heq _ _)
          rw [A.i_inv_left] at h2
          have hid : ∀ {k₁ k₂ : G.G}, k₁ = k₂ →
              HEq (C.id ((A.F k₁).obj X)) (C.id ((A.F k₂).obj X)) := by
            intro k₁ k₂ hk; subst hk; exact HEq.rfl
          exact h2.trans (hid hEq)
        have hmap : HEq
            ((A.F g).map (C.comp (cast (by rw [G.inv_mul g]) (A.iInv (G.inv g) g X)) (A.i (G.inv g) g X)))
            (C.id ((A.F g).obj ((A.F G.one).obj X))) := by
          have hF : ∀ {Z₁ Z₂ : C.Obj} (hZ : Z₁ = Z₂)
              (p : C.Hom Z₁ ((A.F G.one).obj X)) (q : C.Hom Z₂ ((A.F G.one).obj X)),
              HEq p q → HEq ((A.F g).map p) ((A.F g).map q) := by
            intro Z₁ Z₂ hZ p q hpq
            cases hZ; cases eq_of_heq hpq; exact HEq.rfl
          have h3 := hF (congrArg (fun k => (A.F k).obj X) hEq) _ (C.id ((A.F G.one).obj X)) hcomp
          rw [(A.F g).map_id] at h3
          exact h3
        have hIg : HEq (A.i g (G.mul (G.inv g) g) X) (A.i g G.one X) := by
          generalize hgg : G.mul (G.inv g) g = k at hEq ⊢
          subst hEq
          exact HEq.rfl
        have hBoth : ∀ {W₁ W₂ Z₁ Z₂ : C.Obj} (hW : W₁ = W₂) (hZ : Z₁ = Z₂)
            (p₁ : C.Hom Z₁ ((A.F g).obj ((A.F G.one).obj X)))
            (p₂ : C.Hom Z₂ ((A.F g).obj ((A.F G.one).obj X)))
            (q₁ : C.Hom W₁ Z₁) (q₂ : C.Hom W₂ Z₂),
            HEq p₁ p₂ → HEq q₁ q₂ → HEq (C.comp p₁ q₁) (C.comp p₂ q₂) := by
          intro W₁ W₂ Z₁ Z₂ hW hZ p₁ p₂ q₁ q₂ hp hq
          cases hW; cases hZ; cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl
        have h4 := hBoth
          (congrArg (fun k => (A.F (G.mul g k)).obj X) hEq)
          (congrArg (fun k => (A.F g).obj ((A.F k).obj X)) hEq)
          _ (C.id ((A.F g).obj ((A.F G.one).obj X)))
          (A.i g (G.mul (G.inv g) g) X) (A.i g G.one X)
          hmap hIg
        rw [C.id_comp] at h4
        exact h4
      exact comp_heq_right C
        (congrArg (fun k => (A.F (G.mul g k)).obj X) hEq)
        ((A.F g).map (A.u X)) _ (A.i g G.one X) hInner
    exact hStep1.trans (hStep2.trans ((A.i_unit_right g X).trans (A.i_unit_left g X).symm))

private lemma orbit_factor {G : Grp} {C : Cat} (A : CatAction G C) {X Y : C.Obj}
    (α : (orbitCat A).Hom X Y) :
    (orbitCat A).comp ((orbitIncl A).map α.2) (orbitJ A α.1 X) = α := by
  apply sigma_hom_ext (G.one_mul α.1)
  change HEq
    (C.comp (C.comp α.2 (A.u ((A.F α.1).obj X)))
      (C.comp ((A.F G.one).map (C.id ((A.F α.1).obj X))) (A.i G.one α.1 X)))
    α.2
  rw [(A.F G.one).map_id, C.id_comp, C.comp_assoc]
  have h1 := comp_heq_right C (congrArg (fun k => (A.F k).obj X) (G.one_mul α.1))
    α.2 (C.comp (A.u ((A.F α.1).obj X)) (A.i G.one α.1 X)) (C.id ((A.F α.1).obj X))
    (A.i_unit_left α.1 X)
  rw [C.comp_id] at h1
  exact h1

private lemma orbitJ_nat {G : Grp} {C : Cat} (A : CatAction G C) (g : G.G) {X Y : C.Obj}
    (f : C.Hom X Y) :
    (orbitCat A).comp ((orbitIncl A).map ((A.F g).map f)) (orbitJ A g X) =
    (orbitCat A).comp (orbitJ A g Y) ((orbitIncl A).map f) := by
  rw [orbit_factor A ⟨g, (A.F g).map f⟩]
  apply sigma_hom_ext ((G.mul_one g).symm)
  change HEq ((A.F g).map f)
    (C.comp (C.id ((A.F g).obj Y)) (C.comp ((A.F g).map (C.comp f (A.u X))) (A.i g G.one X)))
  rw [C.id_comp, (A.F g).map_comp, C.comp_assoc]
  have h1 := comp_heq_right C (congrArg (fun k => (A.F k).obj X) (G.mul_one g))
    ((A.F g).map f)
    (C.comp ((A.F g).map (A.u X)) (A.i g G.one X))
    (C.id ((A.F g).obj X))
    (A.i_unit_right g X)
  rw [C.comp_id] at h1
  exact h1.symm

private lemma orbitJ_mul {G : Grp} {C : Cat} (A : CatAction G C) (h g : G.G) (X : C.Obj) :
    (orbitCat A).comp ((orbitIncl A).map (A.i h g X)) (orbitJ A (G.mul h g) X) =
    (orbitCat A).comp (orbitJ A h ((A.F g).obj X)) (orbitJ A g X) := by
  rw [orbit_factor A ⟨G.mul h g, A.i h g X⟩]
  exact congrArg (Sigma.mk (G.mul h g)) (by dsimp only [orbitJ]; rw [(A.F h).map_id, C.id_comp, C.id_comp])

private def functorToCocone {G : Grp} {C : Cat} (A : CatAction G C) (D : Cat)
    (K : Functor (orbitCat A) D) : EquivCocone A D where
  H :=
    { obj := fun X => K.obj ((orbitIncl A).obj X)
      map := fun f => K.map ((orbitIncl A).map f)
      map_id := fun X => by rw [(orbitIncl A).map_id, K.map_id]
      map_comp := fun g f => by rw [(orbitIncl A).map_comp, K.map_comp] }
  eta g X := K.map (orbitJ A g X)
  eta_nat g {_ _} f :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (orbitJ_nat A g f)).trans (K.map_comp _ _))
  eta_one X :=
    (K.map_comp _ _).symm.trans
      ((congrArg K.map (orbit_factor A ⟨G.one, A.u X⟩)).trans (K.map_id X))
  eta_mul h g X :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (orbitJ_mul A h g X)).trans (K.map_comp _ _))

private def coconeToFunctor {G : Grp} {C : Cat} (A : CatAction G C) (D : Cat)
    (E : EquivCocone A D) : Functor (orbitCat A) D where
  obj X := E.H.obj X
  map {X _} α := D.comp (E.H.map α.2) (E.eta α.1 X)
  map_id X := E.eta_one X
  map_comp {X Y Z} β α := by
    have hX : ∀ (x y z : C.Obj) (b : (orbitCat A).Hom y z) (a : (orbitCat A).Hom x y),
        D.comp (E.H.map (C.comp b.2 (C.comp ((A.F b.1).map a.2) (A.i b.1 a.1 x))))
          (E.eta (G.mul b.1 a.1) x) =
        D.comp (D.comp (E.H.map b.2) (E.eta b.1 y)) (D.comp (E.H.map a.2) (E.eta a.1 x)) := by
      intro x y z b a
      rw [E.H.map_comp, E.H.map_comp, D.comp_assoc, D.comp_assoc, E.eta_mul b.1 a.1 x]
      rw [← D.comp_assoc (E.H.map ((A.F b.1).map a.2)), E.eta_nat b.1 a.2, D.comp_assoc, D.comp_assoc]
    exact hX X Y Z β α

private lemma equivCocone_ext {G : Grp} {C : Cat} {A : CatAction G C} {D : Cat}
    {E₁ E₂ : EquivCocone A D} (hH : E₁.H = E₂.H) (heta : HEq E₁.eta E₂.eta) : E₁ = E₂ := by
  cases E₁; cases E₂
  simp only at hH heta
  subst hH
  cases eq_of_heq heta
  rfl

private lemma orbit_univ_equiv {G : Grp} {C : Cat} (A : CatAction G C) (D : Cat) :
    Nonempty (Functor (orbitCat A) D ≃ EquivCocone A D) := by
  refine ⟨⟨functorToCocone A D, coconeToFunctor A D, ?_, ?_⟩⟩
  · intro K
    cases K with
    | mk Kobj Kmap Kmap_id Kmap_comp =>
      simp only [coconeToFunctor, functorToCocone]
      congr 1
      funext X Y α
      exact (Kmap_comp _ _).symm.trans (congrArg Kmap (orbit_factor A α))
  · intro E
    apply equivCocone_ext
    · cases E with
      | mk H eta _ eta_one _ =>
        cases H with
        | mk Hobj Hmap Hmap_id Hmap_comp =>
          dsimp only [functorToCocone, coconeToFunctor, orbitIncl]
          congr 1
          funext X Y f
          rw [Hmap_comp, D.comp_assoc, eta_one X, D.comp_id]
    · apply heq_of_eq
      funext g X
      dsimp only [functorToCocone, coconeToFunctor, orbitJ, orbitIncl]
      rw [E.H.map_id, D.id_comp]

private lemma part1 (G : Grp) (C : Cat) (A : CatAction G C) :
    ∃ (Q : Cat) (ι : Functor C Q) (j : ∀ (g : G.G) (X : C.Obj), Q.Hom (ι.obj X) (ι.obj ((A.F g).obj X))),
      (∀ (g : G.G) (X : C.Obj), IsIso Q (j g X)) ∧
      (∀ D : Cat, Nonempty (Functor Q D ≃ EquivCocone A D)) :=
  ⟨orbitCat A, orbitIncl A, orbitJ A, orbitJ_isIso A, orbit_univ_equiv A⟩

/-! ### Part 2: Equivariantization `equivCat A` = `C^G` & Preadditive Preservation -/

private def equivCat {G : Grp} {C : Cat} (A : CatAction G C) : Cat where
  Obj := EquivObj A
  Hom E₁ E₂ := EquivHom E₁ E₂
  id E :=
    { f := C.id E.X
      comm := fun g => by rw [(A.F g).map_id, C.comp_id, C.id_comp] }
  comp α β :=
    { f := C.comp α.f β.f
      comm := fun g => by
        rw [(A.F g).map_comp, ← C.comp_assoc, α.comm g, C.comp_assoc, β.comm g, C.comp_assoc] }
  id_comp α := by
    cases α; simp only [EquivHom.mk.injEq]; exact C.id_comp _
  comp_id α := by
    cases α; simp only [EquivHom.mk.injEq]; exact C.comp_id _
  comp_assoc γ β α := by
    cases γ; cases β; cases α; simp only [EquivHom.mk.injEq]; exact C.comp_assoc _ _ _

private def equivForget {G : Grp} {C : Cat} (A : CatAction G C) : Functor (equivCat A) C where
  obj E := E.X
  map α := α.f
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma part2a (G : Grp) (C : Cat) (A : CatAction G C) :
    ∃ (E : Cat) (U : Functor E C),
      E.Obj = EquivObj A ∧
      (∀ (X Y : E.Obj) (f₁ f₂ : E.Hom X Y), U.map f₁ = U.map f₂ → f₁ = f₂) := by
  refine ⟨equivCat A, equivForget A, rfl, ?_⟩
  intro X Y f₁ f₂ h
  cases f₁; cases f₂
  simp only [equivForget] at h
  subst h
  rfl

private lemma add_func_neg {C D : PreAddCat} (F : Functor C.toCat D.toCat)
    (hAdd : IsAdditiveFunctor F) {X Y : C.Obj} (f : C.Hom X Y) :
    F.map (C.neg f) = D.neg (F.map f) := by
  have h1 : D.add (F.map (C.neg f)) (F.map f) = D.zero (F.obj X) (F.obj Y) := by
    rw [← hAdd.2, C.add_left_neg, hAdd.1]
  have h2 := congrArg (fun k => D.add k (D.neg (F.map f))) h1
  rw [D.zero_add, D.add_assoc, D.add_comm (F.map f), D.add_left_neg, D.add_zero] at h2
  exact h2

private def equivPreAddCat {G : Grp} {C : PreAddCat} (A : CatAction G C.toCat)
    (hAdd : ∀ g : G.G, IsAdditiveFunctor (A.F g)) : PreAddCat where
  toCat := equivCat A
  zero E₁ E₂ :=
    { f := C.zero E₁.X E₂.X
      comm := fun g => by rw [(hAdd g).1, C.comp_zero, C.zero_comp] }
  add α β :=
    { f := C.add α.f β.f
      comm := fun g => by rw [(hAdd g).2, C.comp_add, α.comm g, β.comm g, C.add_comp] }
  neg α :=
    { f := C.neg α.f
      comm := fun g => by
        rw [add_func_neg (A.F g) (hAdd g) α.f]
        have hcomp_neg_r : ∀ {X Y Z : C.Obj} (p : C.Hom Y Z) (q : C.Hom X Y),
            C.comp p (C.neg q) = C.neg (C.comp p q) := by
          intro X Y Z p q
          have h1 : C.add (C.comp p (C.neg q)) (C.comp p q) = C.zero X Z := by
            rw [← C.comp_add, C.add_left_neg, C.comp_zero]
          have h2 := congrArg (fun k => C.add k (C.neg (C.comp p q))) h1
          rw [C.zero_add, C.add_assoc, C.add_comm (C.comp p q), C.add_left_neg, C.add_zero] at h2
          exact h2
        have hcomp_neg_l : ∀ {X Y Z : C.Obj} (p : C.Hom Y Z) (q : C.Hom X Y),
            C.comp (C.neg p) q = C.neg (C.comp p q) := by
          intro X Y Z p q
          have h1 : C.add (C.comp (C.neg p) q) (C.comp p q) = C.zero X Z := by
            rw [← C.add_comp, C.add_left_neg, C.zero_comp]
          have h2 := congrArg (fun k => C.add k (C.neg (C.comp p q))) h1
          rw [C.zero_add, C.add_assoc, C.add_comm (C.comp p q), C.add_left_neg, C.add_zero] at h2
          exact h2
        rw [hcomp_neg_r, hcomp_neg_l, α.comm g] }
  add_assoc α β γ := by cases α; cases β; cases γ; congr 1; exact C.add_assoc _ _ _
  zero_add α := by cases α; congr 1; exact C.zero_add _
  add_zero α := by cases α; congr 1; exact C.add_zero _
  add_left_neg α := by cases α; congr 1; exact C.add_left_neg _
  add_comm α β := by cases α; cases β; congr 1; exact C.add_comm _ _
  comp_zero α := by cases α; dsimp only [equivCat]; congr 1; exact C.comp_zero _
  zero_comp α := by cases α; dsimp only [equivCat]; congr 1; exact C.zero_comp _
  comp_add γ α β := by cases γ; cases α; cases β; dsimp only [equivCat]; congr 1; exact C.comp_add _ _ _
  add_comp γ β α := by cases γ; cases β; cases α; dsimp only [equivCat]; congr 1; exact C.add_comp _ _ _

private lemma part2b (G : Grp) (C : PreAddCat) (A : CatAction G C.toCat)
    (hAdd : ∀ g : G.G, IsAdditiveFunctor (A.F g)) :
    ∃ (E : PreAddCat) (U : Functor E.toCat C.toCat),
      E.Obj = EquivObj A ∧ IsAdditiveFunctor U :=
  ⟨equivPreAddCat A hAdd, equivForget A, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-! ### Part 3: Concrete Non-Degenerate Positive & Negative Witnesses -/

private def z2Grp : Grp where
  G := Bool
  one := false
  mul := xor
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

private def discBoolCat : Cat where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def swapAction : CatAction z2Grp discBoolCat where
  F g :=
    { obj := fun x => xor g x
      map := fun h => ⟨congrArg (xor g) h.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  u x := ⟨by cases x <;> rfl⟩
  uInv x := ⟨by cases x <;> rfl⟩
  u_inv_left _ := rfl
  u_inv_right _ := rfl
  u_nat {_ _} _ := rfl
  i g h x := ⟨by cases g <;> cases h <;> cases x <;> rfl⟩
  iInv g h x := ⟨by cases g <;> cases h <;> cases x <;> rfl⟩
  i_inv_left _ _ _ := rfl
  i_inv_right _ _ _ := rfl
  i_nat _ _ {_ _} _ := rfl
  i_unit_left g x := by cases g <;> cases x <;> exact HEq.rfl
  i_unit_right g x := by cases g <;> cases x <;> exact HEq.rfl
  i_cocycle k h g x := by cases k <;> cases h <;> cases g <;> cases x <;> exact HEq.rfl

private lemma part3a :
    ∃ (G : Grp) (C : Cat) (A : CatAction G C) (x y : C.Obj),
      IsEmpty (C.Hom x y) ∧
      IsEmpty (EquivObj A) ∧
      ∃ (Q : Cat) (ι : Functor C Q),
        (∀ D : Cat, Nonempty (Functor Q D ≃ EquivCocone A D)) ∧
        ∃ f : Q.Hom (ι.obj x) (ι.obj y), IsIso Q f := by
  refine ⟨z2Grp, discBoolCat, swapAction, false, true, ?_, ?_,
    orbitCat swapAction, orbitIncl swapAction, orbit_univ_equiv swapAction,
    show (orbitCat swapAction).Hom ((orbitIncl swapAction).obj false) ((orbitIncl swapAction).obj true) from
      orbitJ swapAction true false,
    orbitJ_isIso swapAction true false⟩
  · exact ⟨fun h => Bool.false_ne_true h.down⟩
  · refine ⟨fun E => ?_⟩
    have h : xor true E.X = E.X := (E.phi true).down
    cases hx : E.X <;> rw [hx] at h <;> cases h

private def intRingCat : PreAddCat where
  Obj := Unit
  Hom _ _ := Int
  id _ := 1
  comp := Int.mul
  id_comp := Int.one_mul
  comp_id := Int.mul_one
  comp_assoc := Int.mul_assoc
  zero _ _ := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  comp_zero := Int.mul_zero
  zero_comp := Int.zero_mul
  comp_add := Int.mul_add
  add_comp := Int.add_mul

private def trivZ2Action : CatAction z2Grp intRingCat.toCat where
  F _ :=
    { obj := fun _ => ()
      map := fun x => x
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  u _ := show Int from 1
  uInv _ := show Int from 1
  u_inv_left _ := rfl
  u_inv_right _ := rfl
  u_nat {_ _} f := (Int.one_mul f).trans (Int.mul_one f).symm
  i _ _ _ := show Int from 1
  iInv _ _ _ := show Int from 1
  i_inv_left _ _ _ := rfl
  i_inv_right _ _ _ := rfl
  i_nat _ _ {_ _} f := (Int.one_mul f).trans (Int.mul_one f).symm
  i_unit_left _ _ := HEq.rfl
  i_unit_right _ _ := HEq.rfl
  i_cocycle _ _ _ _ := HEq.rfl

private def signEquivObj : EquivObj trivZ2Action where
  X := ()
  phi g := show Int from match g with | true => -1 | false => 1
  phi_iso g := by
    cases g
    · exact ⟨show Int from 1, rfl, rfl⟩
    · exact ⟨show Int from -1, rfl, rfl⟩
  phi_one := rfl
  phi_mul g h := by cases g <;> cases h <;> rfl

private def trivEquivObj : EquivObj trivZ2Action where
  X := ()
  phi _ := show Int from 1
  phi_iso _ := ⟨show Int from 1, rfl, rfl⟩
  phi_one := rfl
  phi_mul _ _ := rfl

private lemma part3b :
    ∃ (G : Grp) (C : PreAddCat) (A : CatAction G C.toCat),
      (∀ g : G.G, IsAdditiveFunctor (A.F g)) ∧
      ∃ (E₁ E₂ : EquivObj A), E₁.X = E₂.X ∧ E₁ ≠ E₂ := by
  refine ⟨z2Grp, intRingCat, trivZ2Action,
    fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    trivEquivObj, signEquivObj, rfl, ?_⟩
  intro h
  have hphi : trivEquivObj.phi true = signEquivObj.phi true :=
    congrArg (fun E : EquivObj trivZ2Action => E.phi true) h
  exact (by decide : (1 : Int) ≠ -1) hphi

end OMA.P_mo_144844

theorem OMA.solution : type_of% @OMA.S_mo_144844.main :=
  ⟨OMA.P_mo_144844.part1,
   OMA.P_mo_144844.part2a,
   OMA.P_mo_144844.part2b,
   OMA.P_mo_144844.part3a,
   OMA.P_mo_144844.part3b⟩
