import OMAStatements.S_mo_405665

/-!
Cohomology of the internal Hom over a field.
The split-complex argument follows Gregory Arone's comment on MathOverflow 405665.
https://mathoverflow.net/questions/405665/is-there-a-kunneth-isomorphism-for-internal-hom-of-chain-complexes
-/

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace OMA.MO405665

variable {C : Type*} [Category C] [Preadditive C]
variable {X Y : CochainComplex C ℤ}

/-- The signed telescoping identity for a closed cochain and two homotopies. -/
theorem projection_boundary {n : ℤ} (f : Cochain X Y n)
    (hf : δ n (n + 1) f = 0) (p : X ⟶ X) (q : Y ⟶ Y)
    (hp : Homotopy (𝟙 X) p) (hq : Homotopy (𝟙 Y) q) :
    ∃ b : Cochain X Y (n - 1),
      δ (n - 1) n b =
        f - (Cochain.ofHom p).comp (f.comp (Cochain.ofHom q) (add_zero n)) (zero_add n) := by
  let g := f.comp (Cochain.ofHom q) (add_zero n)
  have hg : δ n (n + 1) g = 0 := by
    change δ n (n + 1) (f.comp (Cochain.ofHom q) (add_zero n)) = 0
    rw [δ_comp_ofHom, hf, Cochain.zero_comp]
  have hy : δ (n - 1) n (f.comp (Cochain.ofHomotopy hq) (by omega)) = f - g := by
    rw [δ_comp f (Cochain.ofHomotopy hq) (by omega) (n + 1) 0 n
      (by omega) rfl (by decide), hf, δ_ofHomotopy]
    simp [g, Cochain.comp_sub]
  have hx : δ (n - 1) n (n.negOnePow • (Cochain.ofHomotopy hp).comp g (by omega)) =
      g - (Cochain.ofHom p).comp g (zero_add n) := by
    rw [δ_units_smul, δ_comp (Cochain.ofHomotopy hp) g (by omega) 0 (n + 1) n
      (by omega) (by decide) rfl, hg, δ_ofHomotopy]
    simp [Cochain.sub_comp, smul_smul, Int.units_mul_self]
  refine ⟨f.comp (Cochain.ofHomotopy hq) (by omega) +
    n.negOnePow • (Cochain.ofHomotopy hp).comp g (by omega), ?_⟩
  rw [δ_add, hy, hx]
  abel

end OMA.MO405665



open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CochainComplex.HomComplex Homotopy

namespace OMA.MO405665

universe u
variable {k : Type u} [Field k]

/-- The cohomology modules with zero differential. -/
noncomputable def gradedHomology (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X i := X.homology i
  d _ _ := 0
  shape _ _ _ := rfl

theorem splitArrow {V W : ModuleCat.{u} k} (d : V ⟶ W) :
    ∃ g : W ⟶ V, d ≫ g ≫ d = d := by
  let D := d.hom
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨p, hp⟩ := D.range.subtype.exists_leftInverse_of_injective D.range.ker_subtype
  refine ⟨ModuleCat.ofHom (s.comp p), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change D (s (p (D x))) = D x
  have hx : p (D x) = D.rangeRestrict x := DFunLike.congr_fun hp (D.rangeRestrict x)
  rw [hx]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (D.rangeRestrict x))

/-- Every complex of vector spaces retracts onto its cohomology by a homotopy. -/
theorem splitComplex (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    ∃ (p : X ⟶ gradedHomology X) (s : gradedHomology X ⟶ X),
      s ≫ p = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 X) (p ≫ s)) := by
  classical
  choose g hg using fun i j : ℤ => splitArrow (X.d i j)
  let a (i : ℤ) : X.X i ⟶ X.X i := 𝟙 _ - X.d i (i + 1) ≫ g i (i + 1)
  let b (i : ℤ) : X.X i ⟶ X.X i := 𝟙 _ - g (i - 1) i ≫ X.d (i - 1) i
  have ha (i : ℤ) : a i ≫ X.d i (i + 1) = 0 := by
    simp [a, sub_comp, Category.assoc, hg]
  have hb (i : ℤ) : X.d (i - 1) i ≫ b i = 0 := by
    simp [b, comp_sub, hg]
  let r (i : ℤ) : X.X i ⟶ X.cycles i := X.liftCycles (a i) (i + 1) (by simp) (ha i)
  have hr (i : ℤ) : r i ≫ X.iCycles i = a i := X.liftCycles_i ..
  have hi (i : ℤ) : X.toCycles (i - 1) i ≫ (X.iCycles i ≫ b i) = 0 := by
    rw [← Category.assoc, X.toCycles_i, hb]
  let isoC (i : ℤ) := X.homologyIsCokernel (i - 1) i (by simp)
  let j (i : ℤ) : X.homology i ⟶ X.X i :=
    (CokernelCofork.IsColimit.desc' (isoC i) _ (hi i)).1
  have hj (i : ℤ) : X.homologyπ i ≫ j i = X.iCycles i ≫ b i :=
    (CokernelCofork.IsColimit.desc' (isoC i) _ (hi i)).2
  have hrd (i j : ℤ) : X.d i j ≫ r j = X.toCycles i j := by
    rw [← cancel_mono (X.iCycles j), Category.assoc, hr, X.toCycles_i]
    simp [a, comp_sub, X.d_comp_d_assoc]
  have hri (i : ℤ) : X.iCycles i ≫ r i = 𝟙 _ := by
    rw [← cancel_mono (X.iCycles i), Category.assoc, hr]
    simp [a, comp_sub]
  let p : X ⟶ gradedHomology X :=
    { f := fun i => r i ≫ X.homologyπ i
      comm' := by
        intro i j _
        change (r i ≫ X.homologyπ i) ≫ 0 = X.d i j ≫ r j ≫ X.homologyπ j
        rw [comp_zero, ← Category.assoc, hrd, X.toCycles_comp_homologyπ] }
  let s : gradedHomology X ⟶ X :=
    { f := j
      comm' := by
        intro i l _
        change j i ≫ X.d i l = 0 ≫ j l
        rw [zero_comp, ← cancel_epi (X.homologyπ i), comp_zero, ← Category.assoc, hj]
        simp [b, comp_sub, sub_comp, X.iCycles_d, Category.assoc] }
  refine ⟨p, s, ?_, ?_⟩
  · ext i : 1
    change j i ≫ r i ≫ X.homologyπ i = 𝟙 _
    rw [← cancel_epi (X.homologyπ i), Category.comp_id, ← Category.assoc, hj]
    simp only [b, comp_sub, sub_comp, Category.comp_id, Category.assoc]
    rw [← Category.assoc (X.iCycles i) (r i), hri, Category.id_comp,
      ← Category.assoc (X.d (i - 1) i) (r i), hrd, X.toCycles_comp_homologyπ,
      comp_zero, comp_zero, sub_zero]
  · let h (i j : ℤ) : X.X i ⟶ X.X j :=
      if j + 1 = i then a i ≫ g j i else 0
    refine ⟨{hom := h, zero := ?_, comm := ?_}⟩
    · intro i j hij
      have e : ¬j + 1 = i := by simpa using hij
      simp [h, e]
    · intro i
      rw [dNext_eq h (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
          prevD_eq h (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
      have he : i - 1 + 1 = i := by omega
      change 𝟙 _ = _ + _ + ((r i ≫ X.homologyπ i) ≫ j i)
      rw [Category.assoc, hj, ← Category.assoc, hr]
      simp [h, he, a, b, comp_sub, sub_comp, Category.assoc, X.d_comp_d_assoc]

end OMA.MO405665






open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open OMA.S_mo_405665 (linearHomComplex)

namespace OMA.MO405665

universe u
variable {k : Type u} [Field k]
variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{u} k) ℤ}

/-- Precomposition and postcomposition by chain maps. -/
noncomputable def comparison (f : X' ⟶ X) (g : Y ⟶ Y') :
    linearHomComplex X Y ⟶ linearHomComplex X' Y' where
  f n := ModuleCat.ofHom
    { toFun := fun a => (Cochain.ofHom f).comp (a.comp (Cochain.ofHom g) (add_zero n)) (zero_add n)
      map_add' := by intros; simp [Cochain.comp_add, Cochain.add_comp]
      map_smul' := by intros; simp [Cochain.comp_smul, Cochain.smul_comp] }
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun a => by
    change Cochain X Y i at a
    change (δ i j ((Cochain.ofHom f).comp (a.comp (Cochain.ofHom g) (add_zero i)) (zero_add i))) =
      (Cochain.ofHom f).comp ((δ i j a).comp (Cochain.ofHom g) (add_zero j)) (zero_add j)
    rw [δ_ofHom_comp f (a.comp (Cochain.ofHom g) (add_zero i)) j, δ_comp_ofHom a g j])

theorem comparison_comp (f : X' ⟶ X) (g : Y ⟶ Y') (f' : X'' ⟶ X') (g' : Y' ⟶ Y'') :
    comparison f g ≫ comparison f' g' = comparison (f' ≫ f) (g ≫ g') := by
  ext n : 1
  apply ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change Cochain X Y n at a
  change (Cochain.ofHom f').comp
    (((Cochain.ofHom f).comp (a.comp (Cochain.ofHom g) (add_zero n))
      (zero_add n)).comp (Cochain.ofHom g') (add_zero n)) (zero_add n) =
    (Cochain.ofHom (f' ≫ f)).comp (a.comp (Cochain.ofHom (g ≫ g')) (add_zero n)) (zero_add n)
  apply Cochain.ext
  intro i j hij
  simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, Category.assoc]

theorem comparison_id :
    comparison (𝟙 X) (𝟙 Y) = 𝟙 (linearHomComplex X Y) := by
  ext n : 1
  apply ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change Cochain X Y n at a
  change (Cochain.ofHom (𝟙 X)).comp (a.comp (Cochain.ofHom (𝟙 Y)) (add_zero n))
    (zero_add n) = a
  simp

/-- A difference in the image of the preceding differential vanishes in homology. -/
theorem homologyMap_eq_of_boundaries {K L : CochainComplex (ModuleCat.{u} k) ℤ}
    (f g : K ⟶ L) (n : ℤ)
    (h : ∀ z : K.cycles n, ∃ w : L.X (n - 1),
      (f.f n).hom ((K.iCycles n).hom z) - (g.f n).hom ((K.iCycles n).hom z) =
        (L.d (n - 1) n).hom w) :
    HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n := by
  rw [← cancel_epi (K.homologyπ n), K.homologyπ_naturality, K.homologyπ_naturality]
  apply ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨w, hw⟩ := h z
  have e : (HomologicalComplex.cyclesMap f n).hom z -
      (HomologicalComplex.cyclesMap g n).hom z = (L.toCycles (n - 1) n).hom w := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (L.iCycles n))
    have hf := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i f n)) z
    have hg := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i g n)) z
    have ht := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (n - 1) n)) w
    change (L.iCycles n).hom _ = (L.iCycles n).hom _
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hf hg ht
    rw [map_sub, hf, hg, ht]
    exact hw
  change (L.homologyπ n).hom ((HomologicalComplex.cyclesMap f n).hom z) =
    (L.homologyπ n).hom ((HomologicalComplex.cyclesMap g n).hom z)
  apply sub_eq_zero.mp
  rw [← map_sub, e]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (L.toCycles_comp_homologyπ (n - 1) n)) w

end OMA.MO405665




open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open OMA.S_mo_405665 (linearHomComplex)

namespace OMA.MO405665

universe u
variable {k : Type u} [Field k]
variable {X Y : CochainComplex (ModuleCat.{u} k) ℤ}

/-- A homogeneous cochain is determined by its component in each source degree. -/
def cochainEquiv (n : ℤ) :
    Cochain X Y n ≃ₗ[k] (∀ i : ℤ, X.X i →ₗ[k] Y.X (i + n)) where
  toFun a i := (a.v i (i + n) rfl).hom
  invFun b := Cochain.mk fun p q h => h ▸ ModuleCat.ofHom (b p)
  left_inv a := by
    apply Cochain.ext
    intro p q h
    subst q
    rfl
  right_inv b := by
    funext i
    rfl
  map_add' a b := by
    funext i
    rfl
  map_smul' c a := by
    funext i
    rfl

/-- Cohomology of the Hom complex of two zero-differential complexes. -/
noncomputable def zeroHomEquiv
    (hX : ∀ i j, X.d i j = 0) (hY : ∀ i j, Y.d i j = 0) (n : ℤ) :
    (linearHomComplex X Y).homology n ≃ₗ[k] (∀ i : ℤ, X.X i →ₗ[k] Y.X (i + n)) := by
  have hz (i j : ℤ) : (linearHomComplex X Y).d i j = 0 := by
    apply ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change Cochain X Y i at a
    change δ i j a = 0
    apply Cochain.ext
    intro p q hpq
    simp [δ, hX, hY]
  let S := (linearHomComplex X Y).sc n
  have h₁ : S.f = 0 := hz _ _
  have h₂ : S.g = 0 := hz _ _
  let e : (linearHomComplex X Y).homology n ≅ (linearHomComplex X Y).X n :=
    (ShortComplex.HomologyData.ofZeros S h₁ h₂).left.homologyIso
  exact e.toLinearEquiv.trans (cochainEquiv n)

end OMA.MO405665

namespace OMA.MO405665

open OMA.S_mo_405665 (linearHomComplex)
open HomologicalComplex (homologyMap homologyMap_comp homologyMap_id)

universe u
variable {k : Type u} [Field k]

theorem comparison_homology_id {X Y : CochainComplex (ModuleCat.{u} k) ℤ}
    (p : X ⟶ X) (q : Y ⟶ Y) (hp : Homotopy (𝟙 X) p) (hq : Homotopy (𝟙 Y) q) (n : ℤ) :
    homologyMap (𝟙 (linearHomComplex X Y)) n = homologyMap (comparison p q) n := by
  apply homologyMap_eq_of_boundaries
  intro z
  let a : Cochain X Y n := ((linearHomComplex X Y).iCycles n).hom z
  have hz : δ n (n + 1) a = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((linearHomComplex X Y).iCycles_d n (n + 1))) z
  obtain ⟨b, hb⟩ := projection_boundary a hz p q hp hq
  exact ⟨b, hb.symm⟩

end OMA.MO405665

open OMA.MO405665

theorem OMA.solution : type_of% @OMA.S_mo_405665.main := by
  intro k _ X Y n
  obtain ⟨px, sx, ex, ⟨hx⟩⟩ := splitComplex X
  obtain ⟨py, sy, ey, ⟨hy⟩⟩ := splitComplex Y
  let F := comparison sx py
  let G := comparison px sy
  have hFG : F ≫ G = comparison (px ≫ sx) (py ≫ sy) := comparison_comp sx py px sy
  have hGF : G ≫ F = 𝟙 _ := by
    change comparison px sy ≫ comparison sx py = 𝟙 _
    rw [comparison_comp, ex, ey, comparison_id]
  let e : (OMA.S_mo_405665.linearHomComplex X Y).homology n ≅
      (OMA.S_mo_405665.linearHomComplex (gradedHomology X) (gradedHomology Y)).homology n :=
    { hom := HomologicalComplex.homologyMap F n
      inv := HomologicalComplex.homologyMap G n
      hom_inv_id := by
        rw [← HomologicalComplex.homologyMap_comp, hFG,
          ← comparison_homology_id _ _ hx hy, HomologicalComplex.homologyMap_id]
      inv_hom_id := by
        rw [← HomologicalComplex.homologyMap_comp, hGF, HomologicalComplex.homologyMap_id] }
  exact ⟨e.toLinearEquiv.trans (zeroHomEquiv (fun _ _ => rfl) (fun _ _ => rfl) n)⟩
