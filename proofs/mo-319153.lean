import OMAStatements.S_mo_319153

open CategoryTheory CategoryTheory.Limits


namespace OMAH319153

abbrev A : TopCat.{0} := TopCat.of {p : ℚ × ℚ // ((0:ℚ) < p.1 ↔ (0:ℚ) < p.2)}
abbrev B : TopCat.{0} := TopCat.of ℚ
abbrev P : TopCat.{0} := TopCat.of Prop

noncomputable def f : A ⟶ B := TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩
noncomputable def g : A ⟶ B := TopCat.ofHom ⟨fun p => p.1.2, by fun_prop⟩
noncomputable def s : B ⟶ A :=
  TopCat.ofHom ⟨fun q => ⟨(q, q), Iff.rfl⟩, by fun_prop⟩
noncomputable def h : B ⟶ P :=
  TopCat.ofHom ⟨fun q => 0 < q, continuous_Prop.2 (isOpen_lt continuous_const continuous_id)⟩

lemma hw : f ≫ h = g ≫ h := by
  ext p
  exact p.2

noncomputable def cof : Cofork f g := Cofork.ofπ h hw

lemma key (t : Cofork f g) (q : ℚ) (hq : 0 < q) : t.π q = t.π 1 := by
  have := ConcreteCategory.congr_hom t.condition (⟨(q, 1), by simp [hq]⟩ : A)
  simpa [f, g] using this

lemma key0 (t : Cofork f g) (q : ℚ) (hq : ¬ 0 < q) : t.π q = t.π 0 := by
  have := ConcreteCategory.congr_hom t.condition (⟨(q, 0), by simp [hq]⟩ : A)
  simpa [f, g] using this

noncomputable def descFun (t : Cofork f g) : Prop → t.pt := fun Q => by
  classical exact if Q then t.π 1 else t.π 0

lemma descFun_cont (t : Cofork f g) : Continuous (descFun t) := by
  rw [continuous_def]
  intro V hV
  by_cases h0 : t.π 0 ∈ V
  · have hW : IsOpen ((t.π : ℚ → t.pt) ⁻¹' V) := hV.preimage t.π.hom.continuous
    have hmem : (0:ℚ) ∈ (t.π : ℚ → t.pt) ⁻¹' V := h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 hmem
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have hq0' : (0:ℚ) < q := by exact_mod_cast hq0
    have hqin : q ∈ Metric.ball (0:ℚ) ε := by
      rw [Metric.mem_ball, Rat.dist_eq]
      simp only [Rat.cast_zero, sub_zero]
      rw [abs_of_pos hq0]
      exact hqε
    have h1 : t.π 1 ∈ V := by
      rw [← key t q hq0']
      exact hball hqin
    have : descFun t ⁻¹' V = Set.univ := by
      ext Q
      by_cases hQ : Q <;> simp [descFun, hQ, h1, h0]
    rw [this]
    exact isOpen_univ
  · by_cases h1 : t.π 1 ∈ V
    · have : descFun t ⁻¹' V = {Q : Prop | Q} := by
        ext Q
        by_cases hQ : Q <;> simp [descFun, hQ, h1, h0]
      rw [this]
      exact continuous_Prop.1 continuous_id
    · have : descFun t ⁻¹' V = ∅ := by
        ext Q
        by_cases hQ : Q <;> simp [descFun, hQ, h1, h0]
      rw [this]
      exact isOpen_empty

noncomputable def isC : IsColimit cof :=
  Cofork.IsColimit.mk _ (fun t => TopCat.ofHom ⟨descFun t, descFun_cont t⟩)
    (by
      intro t
      ext q
      change descFun t (0 < q) = t.π q
      by_cases hq : 0 < q
      · simp [descFun, hq, key t q hq]
      · simp [descFun, hq, key0 t q hq])
    (by
      classical
      intro t m hm
      ext Q
      change m Q = descFun t Q
      rcases Classical.em Q with hQ | hQ
      · have e : Q = (0 < (1:ℚ)) := propext ⟨fun _ => one_pos, fun _ => hQ⟩
        have h1 : descFun t Q = t.π 1 := by unfold descFun; exact if_pos hQ
        rw [h1]
        have := ConcreteCategory.congr_hom hm (1:ℚ)
        calc m Q = (cof.π ≫ m) (1:ℚ) := by rw [e]; rfl
          _ = t.π 1 := this
      · have e : Q = (0 < (0:ℚ)) :=
          propext ⟨fun h' => absurd h' hQ, fun h' => absurd h' (lt_irrefl _)⟩
        have h0 : descFun t Q = t.π 0 := by unfold descFun; exact if_neg hQ
        rw [h0]
        have := ConcreteCategory.congr_hom hm (0:ℚ)
        calc m Q = (cof.π ≫ m) (0:ℚ) := by rw [e]; rfl
          _ = t.π 0 := this)

noncomputable def pth : C(stdSimplex ℝ (Fin 2), Prop) :=
  ⟨fun x => (1:ℝ)/2 < x.1 0, continuous_Prop.2 (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val))⟩

lemma nolift (Z : TopCat.{0}) [TotallyDisconnectedSpace Z] (k : Z ⟶ P)
    (y : (TopCat.toSSet.obj Z).obj (Opposite.op (SimplexCategory.mk 1))) :
    (TopCat.toSSet.map k).app _ y ≠
      (TopCat.toSSetObjEquiv P (Opposite.op (SimplexCategory.mk 1))).symm pth := by
  intro hy
  have e := congrArg (TopCat.toSSetObjEquiv P (Opposite.op (SimplexCategory.mk 1))) hy
  rw [Equiv.apply_symm_apply] at e
  set c := TopCat.toSSetObjEquiv Z (Opposite.op (SimplexCategory.mk 1)) y with hcdef
  have e2 : ∀ x, pth x = k (c x) := by
    intro x
    rw [← e]
    rfl
  have hsub := (isPreconnected_range c.continuous).subsingleton
  let v0 : stdSimplex ℝ (Fin 2) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  let v1 : stdSimplex ℝ (Fin 2) := ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩
  have hc : c v0 = c v1 := hsub (Set.mem_range_self _) (Set.mem_range_self _)
  have a0 : pth v0 := by
    show (1:ℝ)/2 < (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
    simp; norm_num
  have a1 : ¬ pth v1 := by
    show ¬ (1:ℝ)/2 < (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
    simp
  rw [e2, hc, ← e2] at a0
  exact a1 a0

end OMAH319153

open OMAH319153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro H
  have hr : IsReflexivePair f g := IsReflexivePair.mk' s (by ext; rfl) (by ext; rfl)
  have := H A B f g hr
  have hc := isColimitOfPreserves TopCat.toSSet isC
  have hc1 := isColimitOfPreserves ((evaluation _ _).obj (Opposite.op (SimplexCategory.mk 1))) hc
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective _ hc1
    ((TopCat.toSSetObjEquiv P (Opposite.op (SimplexCategory.mk 1))).symm pth)
  cases j
  · exact nolift A (f ≫ h) y hy
  · exact nolift B h y hy
