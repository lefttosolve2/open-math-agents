import OMAStatements.S_mo_383061

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

private def z4ToZ2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private lemma z4_mul_two_eq_zero_or_two (r : ZMod 4) (hr : (2 : ZMod 4) * r = 0) :
    r = 0 ∨ r = 2 := by
  revert r hr
  decide

private local instance : Algebra (ZMod 4) (ZMod 2) := z4ToZ2.toAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_383061.main := by
  intro hall
  classical
  let A : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 2)
  have hsmul_def : ∀ (r : ZMod 4) (a : ZMod 2), r • a = z4ToZ2 r * a := fun _ _ => rfl
  have h2_smul_A : ∀ a : ZMod 2, (2 : ZMod 4) • a = 0 := fun a => by
    rw [hsmul_def]
    fin_cases a <;> decide
  let oneHom : 𝟙_ (ModuleCat.{0} (ZMod 4)) ⟶ A := ModuleCat.ofHom (Algebra.linearMap (ZMod 4) (ZMod 2))
  let mulHom : A ⊗ A ⟶ A := ModuleCat.ofHom (LinearMap.mul' (ZMod 4) (ZMod 2))
  let alg : MonObj A :=
    { one := oneHom
      mul := mulHom
      one_mul := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro (r : ZMod 4) (a : ZMod 2)
        change z4ToZ2 r * a = r • a
        rfl
      mul_one := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro (a : ZMod 2) (r : ZMod 4)
        change a * z4ToZ2 r = r • a
        rw [mul_comm]; rfl
      mul_assoc := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext_threefold
        intro x y z
        change (x * y) * z = x * (y * z)
        exact mul_assoc x y z }
  have hcomm : (β_ A A).hom ≫ @MonObj.mul (ModuleCat.{0} (ZMod 4)) _ _ A alg =
      @MonObj.mul (ModuleCat.{0} (ZMod 4)) _ _ A alg := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change y * x = x * y
    exact mul_comm y x
  let pLin : ZMod 2 →ₗ[ZMod 4] ZMod 4 :=
    { toFun := fun x => if x = 0 then 0 else 2
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide
      map_smul' := fun r x => by
        change (if z4ToZ2 r * x = 0 then (0 : ZMod 4) else 2) = r * (if x = 0 then 0 else 2)
        fin_cases r <;> fin_cases x <;> decide }
  let p : A ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)) := ModuleCat.ofHom pLin
  have hiso : IsIso (MonoidalClosed.curry (@MonObj.mul (ModuleCat.{0} (ZMod 4)) _ _ A alg ≫ p)) := by
    let f := MonoidalClosed.curry (@MonObj.mul (ModuleCat.{0} (ZMod 4)) _ _ A alg ≫ p)
    have hf_apply : ∀ a b : ZMod 2, (f.hom a).hom b = pLin (a * b) := by
      intro a b
      rw [ModuleCat.monoidalClosed_curry]
      change pLin (b * a) = pLin (a * b)
      rw [mul_comm]
    have hdual_val : ∀ g : A ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)), g.hom 1 = 0 ∨ g.hom 1 = 2 := by
      intro g
      apply z4_mul_two_eq_zero_or_two
      calc (2 : ZMod 4) * g.hom 1 = (2 : ZMod 4) • g.hom 1 := rfl
        _ = g.hom ((2 : ZMod 4) • (1 : ZMod 2)) := (g.hom.map_smul 2 1).symm
        _ = g.hom 0 := by rw [h2_smul_A 1]
        _ = 0 := g.hom.map_zero
    let invLin : (A ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4))) →ₗ[ZMod 4] ZMod 2 :=
      { toFun := fun g => if g.hom 1 = 0 then 0 else 1
        map_add' := fun g₁ g₂ => by
          change (if g₁.hom 1 + g₂.hom 1 = 0 then (0 : ZMod 2) else 1) =
            (if g₁.hom 1 = 0 then 0 else 1) + (if g₂.hom 1 = 0 then 0 else 1)
          rcases hdual_val g₁ with h1 | h1 <;> rcases hdual_val g₂ with h2 | h2
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, show (2 : ZMod 4) + 2 = 0 by decide,
              show (2 : ZMod 4) ≠ 0 by decide, ↓reduceIte]
            decide
        map_smul' := fun r g => by
          simp only [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
            hsmul_def]
          rcases hdual_val g with hg | hg
          · simp only [hg, mul_zero, ↓reduceIte]
          · simp only [hg, show (2 : ZMod 4) ≠ 0 by decide, ↓reduceIte, mul_one]
            fin_cases r <;> split_ifs with h <;>
              first | rfl | (exfalso; exact h rfl) | (exfalso; cases h) }
    let invHom : (ihom A).obj (𝟙_ (ModuleCat.{0} (ZMod 4))) ⟶ A := ModuleCat.ofHom invLin
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · apply ModuleCat.hom_ext
      ext a
      change (if (f.hom a).hom 1 = 0 then (0 : ZMod 2) else 1) = a
      simp only [hf_apply a 1, mul_one, pLin, LinearMap.coe_mk, AddHom.coe_mk]
      have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hZ2 a with rfl | rfl
      · simp
      · simp [show (2 : ZMod 4) ≠ 0 by decide]
    · apply ModuleCat.hom_ext
      ext g
      apply ModuleCat.hom_ext
      ext b
      change (f.hom (invLin g)).hom b = g.hom b
      rw [hf_apply]
      change pLin ((if g.hom 1 = 0 then (0 : ZMod 2) else 1) * b) = g.hom b
      have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hdual_val g with hg | hg
      · simp only [hg, ↓reduceIte, zero_mul, pLin, LinearMap.coe_mk, AddHom.coe_mk]
        rcases hZ2 b with rfl | rfl
        · exact g.hom.map_zero.symm
        · exact hg.symm
      · simp only [hg, show (2 : ZMod 4) ≠ 0 by decide, ↓reduceIte, one_mul,
          pLin, LinearMap.coe_mk, AddHom.coe_mk]
        rcases hZ2 b with rfl | rfl
        · rw [if_pos rfl]; exact g.hom.map_zero.symm
        · rw [if_neg (by decide : (1 : ZMod 2) ≠ 0)]; exact hg.symm
  obtain ⟨d, hFrobL, _⟩ := hall (ModuleCat.{0} (ZMod 4)) A alg p hcomm hiso
  let δ := @ComonObj.comul (ModuleCat.{0} (ZMod 4)) _ _ A d
  let ε := @ComonObj.counit (ModuleCat.{0} (ZMod 4)) _ _ A d
  let m := @MonObj.mul (ModuleCat.{0} (ZMod 4)) _ _ A alg
  let η := @MonObj.one (ModuleCat.{0} (ZMod 4)) _ _ A alg
  have hlhs : (λ_ A).inv ≫ (η ▷ A) ≫ (m ≫ δ) ≫ (A ◁ ε) ≫ (ρ_ A).hom = 𝟙 A := by
    have h1 : (λ_ A).inv ≫ (η ▷ A) ≫ m = 𝟙 A := by
      rw [alg.one_mul, Iso.inv_hom_id]
    have h2 : δ ≫ (A ◁ ε) ≫ (ρ_ A).hom = 𝟙 A := by
      rw [← Category.assoc, d.comul_counit, Iso.inv_hom_id]
    calc (λ_ A).inv ≫ (η ▷ A) ≫ (m ≫ δ) ≫ (A ◁ ε) ≫ (ρ_ A).hom
        = ((λ_ A).inv ≫ (η ▷ A) ≫ m) ≫ (δ ≫ (A ◁ ε) ≫ (ρ_ A).hom) := by simp only [Category.assoc]
      _ = 𝟙 A ≫ 𝟙 A := by rw [h1, h2]
      _ = 𝟙 A := Category.id_comp _
  have hev_zero : (A ◁ (m ≫ ε)) ≫ (ρ_ A).hom = 0 := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (a : ZMod 2) z
    let r : ZMod 4 := (m ≫ ε).hom z
    change r • a = 0
    have h2z : (2 : ZMod 4) • z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.smul_tmul', h2_smul_A x, TensorProduct.zero_tmul]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [smul_add, ih₁, ih₂, add_zero]
    have h2ev : (2 : ZMod 4) * r = 0 := by
      calc (2 : ZMod 4) * r = (2 : ZMod 4) • (m ≫ ε).hom z := rfl
        _ = (m ≫ ε).hom ((2 : ZMod 4) • z) := ((m ≫ ε).hom.map_smul 2 z).symm
        _ = (m ≫ ε).hom 0 := by rw [h2z]
        _ = 0 := (m ≫ ε).hom.map_zero
    rcases z4_mul_two_eq_zero_or_two r h2ev with h0 | h2
    · rw [h0, zero_smul]
    · rw [h2, h2_smul_A a]
  have hid_zero : (𝟙 A : A ⟶ A) = 0 := by
    rw [← hlhs, hFrobL]
    have hfactor : (λ_ A).inv ≫ (η ▷ A) ≫ ((δ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ m)) ≫
        (A ◁ ε) ≫ (ρ_ A).hom =
        ((λ_ A).inv ≫ (η ▷ A) ≫ (δ ▷ A) ≫ (α_ A A A).hom) ≫ ((A ◁ (m ≫ ε)) ≫ (ρ_ A).hom) := by
      simp only [Category.assoc, whiskerLeft_comp]
    rw [hfactor, hev_zero, Limits.comp_zero]
  have h10 : (1 : ZMod 2) = 0 := ConcreteCategory.congr_hom hid_zero (1 : ZMod 2)
  exact absurd h10 (by decide)
