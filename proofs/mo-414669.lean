import OMAStatements.S_mo_414669

/-!
# Proof of MathOverflow 414669

Joyal's fat join functor `fatJoin : SSet.{u} × SSet.{u} ⥤ SSet.{u}` is not associative up to
natural isomorphism (`IsEmpty (leftAssoc ≅ rightAssoc)`).

Suppose `e : leftAssoc ≅ rightAssoc`. Let `T` be the terminal simplicial set (`PUnit`) and `E` the
empty simplicial set (`PEmpty`).
1. By naturality along the inclusions `(T, (E, E)) ⟶ (T, (T, T))` and `(E, (E, T)) ⟶ (T, (T, T))`,
   where the left and right associations on `(T, (E, E))` and `(E, (E, T))` have a unique
   0-simplex, `e.hom.app (T, (T, T))` at degree 0 must send the unique `T`-vertex from the first
   factor (`vAL`) to `vAR` and the unique `T`-vertex from the third factor (`vCL`) to `vCR`.
2. In degree 2 of `leftAssoc.obj (T, (T, T))`, there are at least 3 distinct 2-simplices whose
   vertex vector `(δ₀, δ₁, δ₂)` is `(vAL, vCL, vCL)`: one from the `(T ♢ ∅) ♢ T` face (`t₀₁₁`) and
   two from the interior `(t₁, t₂) ∈ {(t₀₀₁, t₀₁₁), (t₀₁₁, t₀₁₁)}`.
3. In degree 2 of `rightAssoc.obj (T, (T, T))`, any 2-simplex with vertex vector `(vAR, vCR, vCR)`
   must lie in `{y₁, y₂}` of size at most 2, because the middle vertex `vCR` forces both interval
   coordinates (when present) to take value `1` at vertex `1` and hence equal `t₀₁₁`.
4. Since `(e.hom.app (T, (T, T))).app (op ⦋2⦌)` is injective and preserves vertex projections,
   mapping those 3 distinct 2-simplices into `{y₁, y₂}` yields a contradiction.
-/

namespace OMA.S_mo_414669_proof

open CategoryTheory Simplicial Opposite
open OMA.S_mo_414669

universe u

private def termSSet : SSet.{u} where
  obj _ := PUnit.{u + 1}
  map _ := ↾(fun _ => PUnit.unit)

private def emptySSet : SSet.{u} where
  obj _ := PEmpty.{u + 1}
  map _ := ↾PEmpty.elim

private def emptyToTerm : emptySSet.{u} ⟶ termSSet.{u} where
  app _ := ↾PEmpty.elim

private abbrev TripleSSet := SSet.{u} × (SSet.{u} × SSet.{u})

private def Xtop : TripleSSet.{u} := (termSSet.{u}, (termSSet.{u}, termSSet.{u}))
private def XA : TripleSSet.{u} := (termSSet.{u}, (emptySSet.{u}, emptySSet.{u}))
private def XC : TripleSSet.{u} := (emptySSet.{u}, (emptySSet.{u}, termSSet.{u}))

private def inclA : XA.{u} ⟶ Xtop.{u} := (𝟙 termSSet.{u}, (emptyToTerm.{u}, emptyToTerm.{u}))
private def inclC : XC.{u} ⟶ Xtop.{u} := (emptyToTerm.{u}, (emptyToTerm.{u}, 𝟙 termSSet.{u}))

private def pt0 : PUnit.{u + 1} := PUnit.unit

private def vAL : (leftAssoc.obj Xtop.{u}).obj (op ⦋0⦌) := Sum.inl (Sum.inl pt0)
private def vAR : (rightAssoc.obj Xtop.{u}).obj (op ⦋0⦌) := Sum.inl pt0

private def vCL : (leftAssoc.obj Xtop.{u}).obj (op ⦋0⦌) := Sum.inr (Sum.inl pt0)
private def vCR : (rightAssoc.obj Xtop.{u}).obj (op ⦋0⦌) :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl pt0)))

private lemma unique_XA_right (y : (rightAssoc.obj XA.{u}).obj (op ⦋0⦌)) :
    y = Sum.inl pt0 := by
  rcases y with a | (b | ⟨_, _, b⟩)
  · rfl
  · rcases b with e | (e | ⟨e, _, _⟩) <;> exact e.elim
  · rcases b with e | (e | ⟨e, _, _⟩) <;> exact e.elim

private lemma unique_XC_right (y : (rightAssoc.obj XC.{u}).obj (op ⦋0⦌)) :
    y = Sum.inr (Sum.inl (Sum.inr (Sum.inl pt0))) := by
  rcases y with e | (b | ⟨e, _, _⟩)
  · exact e.elim
  · rcases b with e | (c | ⟨e, _, _⟩)
    · exact e.elim
    · rfl
    · exact e.elim
  · exact e.elim

private lemma e_hom_vAL (e : leftAssoc.{u} ≅ rightAssoc.{u}) :
    (e.hom.app Xtop.{u}).app (op ⦋0⦌) vAL = vAR := by
  have hnat := NatTrans.congr_app (e.hom.naturality inclA.{u}) (op ⦋0⦌)
  have hpt : (e.hom.app Xtop.{u}).app (op ⦋0⦌)
      ((leftAssoc.map inclA.{u}).app (op ⦋0⦌) (Sum.inl (Sum.inl pt0))) =
    (rightAssoc.map inclA.{u}).app (op ⦋0⦌)
      ((e.hom.app XA.{u}).app (op ⦋0⦌) (Sum.inl (Sum.inl pt0))) := by
    exact congrArg (fun m => (ConcreteCategory.hom m) (Sum.inl (Sum.inl pt0))) hnat
  have hL : (leftAssoc.map inclA.{u}).app (op ⦋0⦌) (Sum.inl (Sum.inl pt0)) = vAL := rfl
  have hR : (rightAssoc.map inclA.{u}).app (op ⦋0⦌) (Sum.inl pt0) = vAR := rfl
  rw [hL, unique_XA_right ((e.hom.app XA.{u}).app (op ⦋0⦌) (Sum.inl (Sum.inl pt0)))] at hpt
  exact hpt.trans hR

private lemma e_hom_vCL (e : leftAssoc.{u} ≅ rightAssoc.{u}) :
    (e.hom.app Xtop.{u}).app (op ⦋0⦌) vCL = vCR := by
  have hnat := NatTrans.congr_app (e.hom.naturality inclC.{u}) (op ⦋0⦌)
  have hpt : (e.hom.app Xtop.{u}).app (op ⦋0⦌)
      ((leftAssoc.map inclC.{u}).app (op ⦋0⦌) (Sum.inr (Sum.inl pt0))) =
    (rightAssoc.map inclC.{u}).app (op ⦋0⦌)
      ((e.hom.app XC.{u}).app (op ⦋0⦌) (Sum.inr (Sum.inl pt0))) := by
    exact congrArg (fun m => (ConcreteCategory.hom m) (Sum.inr (Sum.inl pt0))) hnat
  have hL : (leftAssoc.map inclC.{u}).app (op ⦋0⦌) (Sum.inr (Sum.inl pt0)) = vCL := rfl
  have hR : (rightAssoc.map inclC.{u}).app (op ⦋0⦌)
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl pt0)))) = vCR := rfl
  rw [hL, unique_XC_right ((e.hom.app XC.{u}).app (op ⦋0⦌) (Sum.inr (Sum.inl pt0)))] at hpt
  exact hpt.trans hR

private def t001 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.1 < 2 then 0 else 1, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def t011 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.1 = 0 then 0 else 1, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma t001_ne_0 : t001 ≠ ⦋2⦌.const ⦋1⦌ 0 := by
  intro h
  have h' := SimplexCategory.congr_toOrderHom_apply h 2
  exact (by decide : (1 : Fin 2) ≠ 0) h'

private lemma t001_ne_1 : t001 ≠ ⦋2⦌.const ⦋1⦌ 1 := by
  intro h
  have h' := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private lemma t011_ne_0 : t011 ≠ ⦋2⦌.const ⦋1⦌ 0 := by
  intro h
  have h' := SimplexCategory.congr_toOrderHom_apply h 1
  exact (by decide : (1 : Fin 2) ≠ 0) h'

private lemma t011_ne_1 : t011 ≠ ⦋2⦌.const ⦋1⦌ 1 := by
  intro h
  have h' := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private def i001 : Interior ⦋2⦌ := ⟨t001, t001_ne_0, t001_ne_1⟩
private def i011 : Interior ⦋2⦌ := ⟨t011, t011_ne_0, t011_ne_1⟩

private def δ (i : Fin 3) : op ⦋2⦌ ⟶ op ⦋0⦌ := (⦋0⦌.const ⦋2⦌ i).op

private lemma const_0_ne_1 : ⦋0⦌.const ⦋1⦌ 0 ≠ ⦋0⦌.const ⦋1⦌ 1 := by
  intro h
  have h' := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private lemma δ0_t001 : (δ 0).unop ≫ t001 = ⦋0⦌.const ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext x
  fin_cases x
  rfl

private lemma δ0_t011 : (δ 0).unop ≫ t011 = ⦋0⦌.const ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext x
  fin_cases x
  rfl

private lemma δ1_t011 : (δ 1).unop ≫ t011 = ⦋0⦌.const ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext x
  fin_cases x
  rfl

private lemma δ2_t011 : (δ 2).unop ≫ t011 = ⦋0⦌.const ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext x
  fin_cases x
  rfl

private def x1 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌) :=
  Sum.inr (Sum.inr (Sum.inl pt0, i011, pt0))

private def x2 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌) :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (pt0, i001, pt0)), i011, pt0))

private def x3 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌) :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (pt0, i011, pt0)), i011, pt0))

private lemma x1_ne_x2 : (x1 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌)) ≠ x2 := by
  intro h
  cases h

private lemma x1_ne_x3 : (x1 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌)) ≠ x3 := by
  intro h
  cases h

private lemma x2_ne_x3 : (x2 : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌)) ≠ x3 := by
  intro h
  have h1 := congrArg
    (fun x : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌) =>
      match x with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, t, _)), _, _)) => t.val.toOrderHom 1
      | _ => 1) h
  exact (by decide : (0 : Fin 2) ≠ 1) h1

private lemma x1_verts :
    (leftAssoc.obj Xtop.{u}).map (δ 0) x1 = vAL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 1) x1 = vCL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 2) x1 = vCL := by
  refine ⟨?_, ?_, ?_⟩
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      (Sum.inl pt0) ((δ 0).unop ≫ t011) pt0 = vAL
    rw [δ0_t011]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      (Sum.inl pt0) ((δ 1).unop ≫ t011) pt0 = vCL
    rw [δ1_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      (Sum.inl pt0) ((δ 2).unop ≫ t011) pt0 = vCL
    rw [δ2_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl

private lemma x2_verts :
    (leftAssoc.obj Xtop.{u}).map (δ 0) x2 = vAL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 1) x2 = vCL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 2) x2 = vCL := by
  refine ⟨?_, ?_, ?_⟩
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 0) (Sum.inr (Sum.inr (pt0, i001, pt0))))
      ((δ 0).unop ≫ t011) pt0 = vAL
    rw [δ0_t011]
    simp only [collapse, ↓reduceDIte]
    change Sum.inl (collapse (A := termSSet) (B := termSSet) pt0 ((δ 0).unop ≫ t001) pt0) = vAL
    rw [δ0_t001]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 1) (Sum.inr (Sum.inr (pt0, i001, pt0))))
      ((δ 1).unop ≫ t011) pt0 = vCL
    rw [δ1_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 2) (Sum.inr (Sum.inr (pt0, i001, pt0))))
      ((δ 2).unop ≫ t011) pt0 = vCL
    rw [δ2_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl

private lemma x3_verts :
    (leftAssoc.obj Xtop.{u}).map (δ 0) x3 = vAL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 1) x3 = vCL ∧
    (leftAssoc.obj Xtop.{u}).map (δ 2) x3 = vCL := by
  refine ⟨?_, ?_, ?_⟩
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 0) (Sum.inr (Sum.inr (pt0, i011, pt0))))
      ((δ 0).unop ≫ t011) pt0 = vAL
    rw [δ0_t011]
    simp only [collapse, ↓reduceDIte]
    change Sum.inl (collapse (A := termSSet) (B := termSSet) pt0 ((δ 0).unop ≫ t011) pt0) = vAL
    rw [δ0_t011]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 1) (Sum.inr (Sum.inr (pt0, i011, pt0))))
      ((δ 1).unop ≫ t011) pt0 = vCL
    rw [δ1_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl
  · change collapse (A := joinObj termSSet termSSet) (B := termSSet)
      ((joinObj termSSet termSSet).map (δ 2) (Sum.inr (Sum.inr (pt0, i011, pt0))))
      ((δ 2).unop ≫ t011) pt0 = vCL
    rw [δ2_t011]
    simp [collapse, const_0_ne_1.symm, vCL]
    rfl

private def y1 : (rightAssoc.obj Xtop.{u}).obj (op ⦋2⦌) :=
  Sum.inr (Sum.inr (pt0, i011, Sum.inr (Sum.inl pt0)))

private def y2 : (rightAssoc.obj Xtop.{u}).obj (op ⦋2⦌) :=
  Sum.inr (Sum.inr (pt0, i011, Sum.inr (Sum.inr (pt0, i011, pt0))))

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private lemma interior2_eq_i011 (t : Interior ⦋2⦌)
    (h1 : t.val.toOrderHom 1 = 1) : t = i011 := by
  have hle : t.val.toOrderHom 1 ≤ t.val.toOrderHom 2 := t.val.toOrderHom.monotone (by decide)
  have h2 : t.val.toOrderHom 2 = 1 := by
    rcases fin2_cases (t.val.toOrderHom 2) with hv | hv
    · exfalso
      rw [h1, hv] at hle
      exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle
    · exact hv
  have h0 : t.val.toOrderHom 0 = 0 := by
    rcases fin2_cases (t.val.toOrderHom 0) with hv | hv
    · exact hv
    · exfalso
      apply t.property.2
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext x
      fin_cases x
      · exact hv
      · exact h1
      · exact h2
  apply Subtype.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private lemma comp_δ_eq_const_0 {t : ⦋2⦌ ⟶ ⦋1⦌} {i : Fin 3}
    (h : (δ i).unop ≫ t = ⦋0⦌.const ⦋1⦌ 0) : t.toOrderHom i = 0 :=
  SimplexCategory.congr_toOrderHom_apply h 0

private lemma comp_δ_eq_const_1 {t : ⦋2⦌ ⟶ ⦋1⦌} {i : Fin 3}
    (h : (δ i).unop ≫ t = ⦋0⦌.const ⦋1⦌ 1) : t.toOrderHom i = 1 :=
  SimplexCategory.congr_toOrderHom_apply h 0

private lemma right_verts_dichotomy (y : (rightAssoc.obj Xtop.{u}).obj (op ⦋2⦌))
    (h0 : (rightAssoc.obj Xtop.{u}).map (δ 0) y = vAR)
    (h1 : (rightAssoc.obj Xtop.{u}).map (δ 1) y = vCR) :
    y = y1 ∨ y = y2 := by
  rcases y with a | (z | ⟨a, t1, z⟩)
  · change Sum.inl pt0 = vCR at h1
    cases h1
  · change Sum.inr (Sum.inl ((joinObj termSSet termSSet).map (δ 0) z)) = vAR at h0
    cases h0
  · rcases a with ⟨⟩
    have hz1 : (joinObj termSSet termSSet).map (δ 1) z = Sum.inr (Sum.inl pt0) ∧
        t1.val.toOrderHom 1 = 1 := by
      change collapse (A := termSSet) (B := joinObj termSSet termSSet)
        pt0 ((δ 1).unop ≫ t1.val) ((joinObj termSSet termSSet).map (δ 1) z) = vCR at h1
      dsimp only [collapse] at h1
      by_cases hc0 : (δ 1).unop ≫ t1.val = ⦋0⦌.const ⦋1⦌ 0
      · rw [dif_pos hc0] at h1
        cases h1
      · by_cases hc1 : (δ 1).unop ≫ t1.val = ⦋0⦌.const ⦋1⦌ 1
        · rw [dif_neg hc0, dif_pos hc1] at h1
          refine ⟨?_, comp_δ_eq_const_1 hc1⟩
          injection h1 with h1'
          injection h1' with h1''
        · rw [dif_neg hc0, dif_neg hc1] at h1
          cases h1
    have ht1 : t1 = i011 := interior2_eq_i011 t1 hz1.2
    subst ht1
    rcases z with b | (c | ⟨b, t2, c⟩)
    · rcases b with ⟨⟩
      have hz1' := hz1.1
      change Sum.inl pt0 = Sum.inr (Sum.inl pt0) at hz1'
      cases hz1'
    · rcases c with ⟨⟩
      left
      rfl
    · rcases b with ⟨⟩
      rcases c with ⟨⟩
      right
      have ht2_1 : t2.val.toOrderHom 1 = 1 := by
        have hz1' := hz1.1
        change collapse (A := termSSet) (B := termSSet) pt0 ((δ 1).unop ≫ t2.val) pt0 =
          Sum.inr (Sum.inl pt0) at hz1'
        by_cases hc0 : (δ 1).unop ≫ t2.val = ⦋0⦌.const ⦋1⦌ 0
        · simp only [collapse, hc0, ↓reduceDIte] at hz1'
          cases hz1'
        · by_cases hc1 : (δ 1).unop ≫ t2.val = ⦋0⦌.const ⦋1⦌ 1
          · exact comp_δ_eq_const_1 hc1
          · simp only [collapse, hc0, hc1, ↓reduceDIte] at hz1'
            cases hz1'
      have ht2 : t2 = i011 := interior2_eq_i011 t2 ht2_1
      subst ht2
      rfl

private theorem main_proof : IsEmpty (leftAssoc.{u} ≅ rightAssoc.{u}) := by
  refine ⟨fun e => ?_⟩
  let f := ConcreteCategory.hom ((e.hom.app Xtop.{u}).app (op ⦋2⦌))
  let g := ConcreteCategory.hom ((e.inv.app Xtop.{u}).app (op ⦋2⦌))
  have hgf : ∀ x, g (f x) = x := fun x => by
    have hcomp := NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id Xtop.{u}) (op ⦋2⦌)
    exact ConcreteCategory.congr_hom hcomp x
  have hf_inj : Function.Injective f := fun a b hab => by
    have := congrArg g hab
    rwa [hgf a, hgf b] at this
  have hmap : ∀ (x : (leftAssoc.obj Xtop.{u}).obj (op ⦋2⦌)) (i : Fin 3),
      (rightAssoc.obj Xtop.{u}).map (δ i) (f x) =
        (e.hom.app Xtop.{u}).app (op ⦋0⦌) ((leftAssoc.obj Xtop.{u}).map (δ i) x) :=
    fun x i => ConcreteCategory.congr_hom ((e.hom.app Xtop.{u}).naturality (δ i)).symm x
  have hfx_in : ∀ x,
      (leftAssoc.obj Xtop.{u}).map (δ 0) x = vAL →
      (leftAssoc.obj Xtop.{u}).map (δ 1) x = vCL →
      f x = y1 ∨ f x = y2 := by
    intro x hx0 hx1
    refine right_verts_dichotomy (f x) ?_ ?_
    · rw [hmap x 0, hx0, e_hom_vAL e]
    · rw [hmap x 1, hx1, e_hom_vCL e]
  have hy_x1 := hfx_in x1 x1_verts.1 x1_verts.2.1
  have hy_x2 := hfx_in x2 x2_verts.1 x2_verts.2.1
  have hy_x3 := hfx_in x3 x3_verts.1 x3_verts.2.1
  rcases hy_x1 with h1 | h1 <;> rcases hy_x2 with h2 | h2 <;> rcases hy_x3 with h3 | h3
  · exact x1_ne_x2 (hf_inj (h1.trans h2.symm))
  · exact x1_ne_x2 (hf_inj (h1.trans h2.symm))
  · exact x1_ne_x3 (hf_inj (h1.trans h3.symm))
  · exact x2_ne_x3 (hf_inj (h2.trans h3.symm))
  · exact x2_ne_x3 (hf_inj (h2.trans h3.symm))
  · exact x1_ne_x3 (hf_inj (h1.trans h3.symm))
  · exact x1_ne_x2 (hf_inj (h1.trans h2.symm))
  · exact x1_ne_x2 (hf_inj (h1.trans h2.symm))

end OMA.S_mo_414669_proof

theorem OMA.solution : type_of% @OMA.S_mo_414669.main := OMA.S_mo_414669_proof.main_proof
