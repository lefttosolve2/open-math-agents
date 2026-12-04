import OMAStatements.S_mo_123694
open OMA.S_mo_123694
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma OMA.mo123694_trans_structure (A : IndSchemeOverC) (n k : ℕ) :
    A.trans n k ≫ A.structureMap (n + k) = A.structureMap n := by
  induction k with
  | zero => simp [IndSchemeOverC.trans]
  | succ k ih =>
    change (A.trans n k ≫ A.map (n + k)) ≫ A.structureMap (n + k + 1) = _
    rw [Category.assoc, A.w, ih]

lemma OMA.mo123694_transLE_structure (A : IndSchemeOverC) {n m : ℕ} (h : n ≤ m) :
    A.transLE h ≫ A.structureMap m = A.structureMap n := by
  unfold IndSchemeOverC.transLE
  rw [Category.assoc]
  have aux (i j : ℕ) (e : i = j) :
      eqToHom (congrArg A.obj e) ≫ A.structureMap j = A.structureMap i := by
    subst j
    simp
  rw [aux (n + (m - n)) m (Nat.add_sub_of_le h)]
  exact OMA.mo123694_trans_structure A n (m - n)

noncomputable def OMA.mo123694_point_structure (A : IndSchemeOverC) (p : A.CPoints) :
    CSpec ⟶ CSpec :=
  Quot.lift (fun a : Σ n, SchemeCPoints (A.obj n) => a.2 ≫ A.structureMap a.1)
    (by
      intro a b hab
      obtain ⟨N, ha, hb, h⟩ := hab
      simpa only [Category.assoc, OMA.mo123694_transLE_structure] using
        congrArg (fun f => f ≫ A.structureMap N) h) p

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123694.main) := by
  intro h
  have ha : IsAffine CSpec := by
    unfold CSpec
    infer_instance
  obtain ⟨A, e, he⟩ := h CSpec (𝟙 CSpec) ha inferInstance inferInstance
  obtain ⟨φ, hφ⟩ := he 0 0
  have hc (p q : SchemeCPoints (fiberPowProd (𝟙 CSpec) 0 0)) :
      p ≫ fiberPowProdStructure (𝟙 CSpec) 0 0 =
        q ≫ fiberPowProdStructure (𝟙 CSpec) 0 0 := by
    have hh : A.mkPoint φ.1 (p ≫ φ.2.1) = A.mkPoint φ.1 (q ≫ φ.2.1) := by
      apply e.injective
      rw [hφ p, hφ q]
      simp [naturalFreeAb]
    have hh' := congrArg (OMA.mo123694_point_structure A) hh
    change (p ≫ φ.2.1) ≫ A.structureMap φ.1 =
      (q ≫ φ.2.1) ≫ A.structureMap φ.1 at hh'
    simpa only [Category.assoc, φ.2.2] using hh'
  let j : CSpec ⟶ fiberPowProd (𝟙 CSpec) 0 0 :=
    pullback.lift (𝟙 CSpec) (𝟙 CSpec) rfl
  have hj : j ≫ fiberPowProdStructure (𝟙 CSpec) 0 0 = 𝟙 CSpec := by
    have hk : pullback.lift (𝟙 CSpec) (𝟙 CSpec)
        (rfl : 𝟙 CSpec ≫ 𝟙 CSpec = 𝟙 CSpec ≫ 𝟙 CSpec) ≫
          pullback.fst (𝟙 CSpec) (𝟙 CSpec) ≫ 𝟙 CSpec = 𝟙 CSpec := by
      simp only [Category.comp_id, pullback.lift_fst]
    exact hk
  have hall (f g : CSpec ⟶ CSpec) : f = g := by
    simpa only [Category.assoc, hj, Category.comp_id] using hc (f ≫ j) (g ≫ j)
  have hcj := hall (Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom)) (𝟙 CSpec)
  have hr : CommRingCat.ofHom Complex.conjAe.toRingHom = 𝟙 (CommRingCat.of ℂ) := by
    apply Spec.map_injective
    simpa [CSpec] using hcj
  have hi := congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f Complex.I) hr
  have hi' : -Complex.I = Complex.I := by simpa using hi
  have him := congrArg Complex.im hi'
  norm_num at him
