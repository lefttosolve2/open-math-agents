import OMAStatements.S_mo_412833

namespace OMA.Proof_mo_412833

open CategoryTheory OMA.S_mo_412833

section LeftAcyclicity

universe v u

theorem left_transfer_map_acyclic_fib {D : Type u} [Category.{v} D] {M : Type u} [Category.{v} M]
    {W Cof Fib : MorphismProperty M}
    (hCof : ∀ ⦃A B X Y : M⦄ (i : A ⟶ B) (q : X ⟶ Y),
      Cof i → Fib q → W q → HasLiftingProperty i q)
    {L : D ⥤ M} {R : M ⥤ D} (adj : L ⊣ R)
    (hms : IsModelStructure (LeftTransferredWeakEquiv W L)
      (LeftTransferredCofibration Cof L) (LeftTransferredFibration W Cof L))
    {X Y : M} (q : X ⟶ Y) (hqF : Fib q) (hqW : W q) :
    W (L.map (R.map q)) := by
  obtain ⟨Z, i, p, hfac, hiCof, _, hpW⟩ := hms.factor_cof_trivialFib (R.map q)
  have hliftM : HasLiftingProperty (L.map i) q := hCof (L.map i) q hiCof hqF hqW
  have hsqM : CommSq ((adj.homEquiv (R.obj X) X).symm (𝟙 (R.obj X))) (L.map i) q
      ((adj.homEquiv Z Y).symm p) := by
    refine ⟨?_⟩
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
      Category.id_comp, hfac]
  have hlM := (hliftM.sq_hasLift hsqM).exists_lift.some
  let l : Z ⟶ R.obj X := adj.homEquiv Z X hlM.l
  have hil : i ≫ l = 𝟙 (R.obj X) := by
    change i ≫ adj.homEquiv Z X hlM.l = 𝟙 (R.obj X)
    rw [← Adjunction.homEquiv_naturality_left, hlM.fac_left, Equiv.apply_symm_apply]
  have hlp : l ≫ R.map q = p := by
    change adj.homEquiv Z X hlM.l ≫ R.map q = p
    rw [← Adjunction.homEquiv_naturality_right, hlM.fac_right, Equiv.apply_symm_apply]
  have hret : RetractArrow (R.map q) p :=
    { i := Arrow.homMk i (𝟙 (R.obj Y)) (by simp [hfac])
      r := Arrow.homMk l (𝟙 (R.obj Y)) (by simp [hlp])
      retract := by
        ext
        · exact hil
        · exact Category.id_comp (𝟙 (R.obj Y)) }
  exact hms.weakEquiv_retract.of_retract hret hpW

end LeftAcyclicity

-- The cyclic group G2 of order 2 and its orbit category

abbrev G2 : Type := Multiplicative (ZMod 2)

def g1 : G2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem g1_ne_one : g1 ≠ (1 : G2) := fun h =>
  one_ne_zero (congrArg Multiplicative.toAdd h : (1 : ZMod 2) = 0)

theorem g1_mul_g1 : g1 * g1 = (1 : G2) :=
  Multiplicative.toAdd.injective (CharTwo.add_self_eq_zero (1 : ZMod 2))

theorem g2_eq_one_or_g1 (g : G2) : g = 1 ∨ g = g1 := by
  fin_cases g
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem g2_subgroup_dichotomy (H : Subgroup G2) : H = ⊥ ∨ H = ⊤ := by
  by_cases h : g1 ∈ H
  · refine Or.inr ((Subgroup.eq_top_iff' H).mpr fun g => ?_)
    rcases g2_eq_one_or_g1 g with rfl | rfl
    · exact H.one_mem
    · exact h
  · refine Or.inl ((Subgroup.eq_bot_iff_forall H).mpr fun g hg => ?_)
    rcases g2_eq_one_or_g1 g with rfl | rfl
    · rfl
    · exact False.elim (h hg)

abbrev oBot : OrbitCategory G2 := ⟨⊥⟩
abbrev oTop : OrbitCategory G2 := ⟨⊤⟩

theorem orbit_eq_bot_or_top (H : OrbitCategory G2) : H = oBot ∨ H = oTop := by
  rcases H with ⟨S⟩
  rcases g2_subgroup_dichotomy S with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bot_quot_eq_iff (a b : G2) :
    (QuotientGroup.mk a : G2 ⧸ (⊥ : Subgroup G2)) = QuotientGroup.mk b ↔ a = b := by
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

theorem top_quot_subsingleton : Subsingleton (G2 ⧸ (⊤ : Subgroup G2)) :=
  ⟨fun x y =>
    Quotient.inductionOn₂' x y (fun _ _ =>
      Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_top _)))⟩

theorem orbit_hom_ext {H K : OrbitCategory G2} {f g : H ⟶ K}
    (h1 : f.toFun (QuotientGroup.mk 1) = g.toFun (QuotientGroup.mk 1)) : f = g := by
  apply MulActionHom.ext
  intro c
  refine Quotient.inductionOn' c (fun a => ?_)
  have ha : (Quotient.mk'' a : G2 ⧸ H.subgroup) = a • QuotientGroup.mk 1 := by
    change QuotientGroup.mk a = QuotientGroup.mk (a * 1)
    rw [mul_one]
  change f.toFun _ = g.toFun _
  rw [ha, f.map_smul', g.map_smul', h1]

def tauHom : oBot ⟶ oBot where
  toFun c :=
    Quotient.liftOn' c (fun a : G2 => (QuotientGroup.mk (a * g1) : G2 ⧸ (⊥ : Subgroup G2)))
      (fun a b hab => by
        have hm : a⁻¹ * b ∈ (⊥ : Subgroup G2) := QuotientGroup.leftRel_apply.mp hab
        rw [inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)])
  map_smul' a c :=
    Quotient.inductionOn' c (fun b =>
      congrArg (QuotientGroup.mk : G2 → G2 ⧸ (⊥ : Subgroup G2)) (mul_assoc a b g1))

def rhoHom : oBot ⟶ oTop where
  toFun _ := QuotientGroup.mk 1
  map_smul' _ _ := top_quot_subsingleton.elim _ _

theorem tauHom_ne_id : tauHom ≠ 𝟙 oBot := by
  intro h
  have h1 : tauHom.toFun (QuotientGroup.mk 1) = (QuotientGroup.mk 1 : G2 ⧸ (⊥ : Subgroup G2)) :=
    congrArg (fun φ : oBot ⟶ oBot => φ.toFun (QuotientGroup.mk 1)) h
  change QuotientGroup.mk (1 * g1) = QuotientGroup.mk 1 at h1
  rw [one_mul, bot_quot_eq_iff] at h1
  exact g1_ne_one h1

theorem tauHom_comp_tauHom : tauHom ≫ tauHom = 𝟙 oBot := by
  apply orbit_hom_ext
  change QuotientGroup.mk (1 * g1 * g1) = QuotientGroup.mk 1
  rw [one_mul, g1_mul_g1]

theorem bot_end_dichotomy (φ : oBot ⟶ oBot) : φ = 𝟙 oBot ∨ φ = tauHom := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ.toFun (QuotientGroup.mk 1))
  rcases g2_eq_one_or_g1 a with rfl | rfl
  · exact Or.inl (orbit_hom_ext ha.symm)
  · refine Or.inr (orbit_hom_ext ?_)
    rw [← ha]
    change QuotientGroup.mk g1 = QuotientGroup.mk (1 * g1)
    rw [one_mul]

theorem top_to_bot_false (φ : oTop ⟶ oBot) : False := by
  have hc : g1 • (QuotientGroup.mk 1 : G2 ⧸ (⊤ : Subgroup G2)) = QuotientGroup.mk 1 :=
    top_quot_subsingleton.elim _ _
  have hmap : g1 • φ.toFun (QuotientGroup.mk 1) = φ.toFun (QuotientGroup.mk 1) :=
    (φ.map_smul' g1 (QuotientGroup.mk 1)).symm.trans (congrArg φ.toFun hc)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ.toFun (QuotientGroup.mk 1))
  rw [← ha] at hmap
  change (QuotientGroup.mk (g1 * a) : G2 ⧸ (⊥ : Subgroup G2)) = QuotientGroup.mk a at hmap
  rw [bot_quot_eq_iff] at hmap
  exact g1_ne_one (mul_right_cancel (hmap.trans (one_mul a).symm))

theorem bot_to_top_unique (φ : oBot ⟶ oTop) : φ = rhoHom :=
  orbit_hom_ext (top_quot_subsingleton.elim _ _)

theorem top_end_unique (φ : oTop ⟶ oTop) : φ = 𝟙 oTop :=
  orbit_hom_ext (top_quot_subsingleton.elim _ _)

theorem tauHom_comp_rhoHom : tauHom ≫ rhoHom = rhoHom :=
  bot_to_top_unique _

/-- Explicit two-object indexing category equivalent to `OrbitCategory G2`, with definitional
evaluation on `oBot` and `oTop`. -/
noncomputable def isBotDec (H : OrbitCategory G2) : Decidable (H = oBot) :=
  Classical.propDecidable (H = oBot)

noncomputable def orbObj {C : Type 1} (Xbot Xtop : C) (H : OrbitCategory G2) : C :=
  @ite C (H = oBot) (isBotDec H) Xbot Xtop

theorem orbObj_bot {C : Type 1} (Xbot Xtop : C) : orbObj Xbot Xtop oBot = Xbot :=
  @if_pos (oBot = oBot) (isBotDec oBot) rfl C Xbot Xtop

theorem oTop_ne_oBot : (oTop : OrbitCategory G2) ≠ oBot := fun h =>
  top_ne_bot (congrArg OrbitCategory.subgroup h)

theorem orbObj_top {C : Type 1} (Xbot Xtop : C) : orbObj Xbot Xtop oTop = Xtop :=
  @if_neg (oTop = oBot) (isBotDec oTop) oTop_ne_oBot C Xbot Xtop

noncomputable def orbMap {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop)
    {H K : OrbitCategory G2} (φ : H ⟶ K) :
    orbObj Xbot Xtop H ⟶ orbObj Xbot Xtop K :=
  @dite _ (H = oBot) (isBotDec H)
    (fun hH =>
      @dite _ (K = oBot) (isBotDec K)
        (fun hK =>
          eqToHom (hH ▸ orbObj_bot Xbot Xtop) ≫
            (@ite _ (eqToHom hH.symm ≫ φ ≫ eqToHom hK = 𝟙 oBot)
              (Classical.propDecidable _) (𝟙 Xbot) t) ≫
            eqToHom (hK ▸ orbObj_bot Xbot Xtop).symm)
        (fun hK =>
          have hKT : K = oTop := (orbit_eq_bot_or_top K).resolve_left hK
          eqToHom (hH ▸ orbObj_bot Xbot Xtop) ≫ r ≫
            eqToHom (hKT ▸ orbObj_top Xbot Xtop).symm))
    (fun hH =>
      have hHT : H = oTop := (orbit_eq_bot_or_top H).resolve_left hH
      @dite _ (K = oBot) (isBotDec K)
        (fun hK => False.elim (top_to_bot_false (eqToHom hHT.symm ≫ φ ≫ eqToHom hK)))
        (fun hK =>
          have hKT : K = oTop := (orbit_eq_bot_or_top K).resolve_left hK
          eqToHom (hHT ▸ orbObj_top Xbot Xtop) ≫
            eqToHom (hKT ▸ orbObj_top Xbot Xtop).symm))

theorem orbMap_bot_id {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop) :
    orbMap Xbot Xtop t r (𝟙 oBot) = 𝟙 (orbObj Xbot Xtop oBot) := by
  unfold orbMap
  rw [dif_pos rfl, dif_pos rfl]
  have hcond : (eqToHom (rfl : oBot = oBot) ≫ 𝟙 oBot ≫ eqToHom (rfl : oBot = oBot)) = 𝟙 oBot := by
    simp
  rw [@if_pos _ (Classical.propDecidable _) hcond]
  simp

theorem orbMap_bot_tau {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop) :
    orbMap Xbot Xtop t r tauHom =
      eqToHom (orbObj_bot Xbot Xtop) ≫ t ≫ eqToHom (orbObj_bot Xbot Xtop).symm := by
  unfold orbMap
  rw [dif_pos rfl, dif_pos rfl]
  have hcond : (eqToHom (rfl : oBot = oBot) ≫ tauHom ≫ eqToHom (rfl : oBot = oBot)) ≠ 𝟙 oBot := by
    simpa using tauHom_ne_id
  rw [@if_neg _ (Classical.propDecidable _) hcond]

theorem orbMap_bot_top {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop) (φ : oBot ⟶ oTop) :
    orbMap Xbot Xtop t r φ =
      eqToHom (orbObj_bot Xbot Xtop) ≫ r ≫ eqToHom (orbObj_top Xbot Xtop).symm := by
  unfold orbMap
  rw [dif_pos rfl, dif_neg oTop_ne_oBot]

theorem orbMap_top_top {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop) (φ : oTop ⟶ oTop) :
    orbMap Xbot Xtop t r φ = 𝟙 (orbObj Xbot Xtop oTop) := by
  unfold orbMap
  rw [dif_neg oTop_ne_oBot, dif_neg oTop_ne_oBot, eqToHom_trans, eqToHom_refl]

noncomputable def mkOrbitDiagram {C : Type 1} [LargeCategory C]
    (Xbot Xtop : C) (t : Xbot ⟶ Xbot) (r : Xbot ⟶ Xtop)
    (ht : t ≫ t = 𝟙 Xbot) (htr : t ≫ r = r) : OrbitCategory G2 ⥤ C where
  obj := orbObj Xbot Xtop
  map := orbMap Xbot Xtop t r
  map_id H := by
    rcases orbit_eq_bot_or_top H with rfl | rfl
    · exact orbMap_bot_id Xbot Xtop t r
    · exact orbMap_top_top Xbot Xtop t r (𝟙 oTop)
  map_comp {H K L} φ ψ := by
    rcases orbit_eq_bot_or_top H with rfl | rfl <;>
      rcases orbit_eq_bot_or_top K with rfl | rfl <;>
      rcases orbit_eq_bot_or_top L with rfl | rfl
    · rcases bot_end_dichotomy φ with rfl | rfl <;>
        rcases bot_end_dichotomy ψ with rfl | rfl
      · simp [orbMap_bot_id]
      · simp [orbMap_bot_id]
      · simp [orbMap_bot_id]
      · rw [tauHom_comp_tauHom, orbMap_bot_id, orbMap_bot_tau]
        simp [reassoc_of% ht]
    · rcases bot_end_dichotomy φ with rfl | rfl
      · simp [orbMap_bot_id, orbMap_bot_top]
      · rw [orbMap_bot_top, orbMap_bot_tau, orbMap_bot_top]
        simp [reassoc_of% htr]
    · exact False.elim (top_to_bot_false ψ)
    · simp [orbMap_bot_top, orbMap_top_top]
    · exact False.elim (top_to_bot_false φ)
    · exact False.elim (top_to_bot_false φ)
    · exact False.elim (top_to_bot_false ψ)
    · simp [orbMap_top_top]

noncomputable def mkOrbitHomTo {C : Type 1} [LargeCategory C]
    {Xbot Xtop : C} {t : Xbot ⟶ Xbot} {r : Xbot ⟶ Xtop} {ht} {htr}
    (Z : OrbitCategory G2 ⥤ C)
    (fbot : Xbot ⟶ Z.obj oBot) (ftop : Xtop ⟶ Z.obj oTop)
    (hft : t ≫ fbot = fbot ≫ Z.map tauHom) (hfr : r ≫ ftop = fbot ≫ Z.map rhoHom) :
    mkOrbitDiagram Xbot Xtop t r ht htr ⟶ Z where
  app H :=
    @dite _ (H = oBot) (isBotDec H)
      (fun hH =>
        eqToHom (hH ▸ orbObj_bot Xbot Xtop) ≫ fbot ≫ eqToHom (congrArg Z.obj hH.symm))
      (fun hH =>
        have hHT : H = oTop := (orbit_eq_bot_or_top H).resolve_left hH
        eqToHom (hHT ▸ orbObj_top Xbot Xtop) ≫ ftop ≫ eqToHom (congrArg Z.obj hHT.symm))
  naturality {H K} φ := by
    dsimp only [mkOrbitDiagram]
    rcases orbit_eq_bot_or_top H with rfl | rfl <;>
      rcases orbit_eq_bot_or_top K with rfl | rfl
    · rw [dif_pos rfl, eqToHom_refl, Category.comp_id]
      rcases bot_end_dichotomy φ with rfl | rfl
      · rw [orbMap_bot_id, Z.map_id, Category.id_comp, Category.comp_id]
      · rw [orbMap_bot_tau]; simp [hft]
    · rw [bot_to_top_unique φ, dif_pos rfl, dif_neg oTop_ne_oBot, eqToHom_refl, Category.comp_id,
        orbMap_bot_top]
      simp [hfr]
    · exact False.elim (top_to_bot_false φ)
    · rw [top_end_unique φ, dif_neg oTop_ne_oBot, eqToHom_refl, Category.comp_id,
        orbMap_top_top, Z.map_id, Category.id_comp, Category.comp_id]

theorem mkOrbitHomTo_app_bot {C : Type 1} [LargeCategory C]
    {Xbot Xtop : C} {t : Xbot ⟶ Xbot} {r : Xbot ⟶ Xtop}
    {ht : t ≫ t = 𝟙 Xbot} {htr : t ≫ r = r}
    (Z : OrbitCategory G2 ⥤ C) (fbot : Xbot ⟶ Z.obj oBot) (ftop : Xtop ⟶ Z.obj oTop)
    (hft : t ≫ fbot = fbot ≫ Z.map tauHom) (hfr : r ≫ ftop = fbot ≫ Z.map rhoHom) :
    (mkOrbitHomTo (ht := ht) (htr := htr) Z fbot ftop hft hfr).app oBot =
      eqToHom (orbObj_bot Xbot Xtop) ≫ fbot := by
  dsimp [mkOrbitHomTo]; rw [dif_pos rfl]
  exact congrArg (eqToHom (orbObj_bot Xbot Xtop) ≫ ·) (Category.comp_id fbot)

theorem mkOrbitHomTo_app_top {C : Type 1} [LargeCategory C]
    {Xbot Xtop : C} {t : Xbot ⟶ Xbot} {r : Xbot ⟶ Xtop}
    {ht : t ≫ t = 𝟙 Xbot} {htr : t ≫ r = r}
    (Z : OrbitCategory G2 ⥤ C) (fbot : Xbot ⟶ Z.obj oBot) (ftop : Xtop ⟶ Z.obj oTop)
    (hft : t ≫ fbot = fbot ≫ Z.map tauHom) (hfr : r ≫ ftop = fbot ≫ Z.map rhoHom) :
    (mkOrbitHomTo (ht := ht) (htr := htr) Z fbot ftop hft hfr).app oTop =
      eqToHom (orbObj_top Xbot Xtop) ≫ ftop := by
  dsimp [mkOrbitHomTo]; rw [dif_neg oTop_ne_oBot]
  exact congrArg (eqToHom (orbObj_top Xbot Xtop) ≫ ·) (Category.comp_id ftop)

noncomputable def mkOrbitNatTrans {C : Type 1} [LargeCategory C]
    {Xbot Xtop Ybot Ytop : C}
    {tX : Xbot ⟶ Xbot} {rX : Xbot ⟶ Xtop} {htX : tX ≫ tX = 𝟙 Xbot} {htrX : tX ≫ rX = rX}
    {tY : Ybot ⟶ Ybot} {rY : Ybot ⟶ Ytop} {htY : tY ≫ tY = 𝟙 Ybot} {htrY : tY ≫ rY = rY}
    (fbot : Xbot ⟶ Ybot) (ftop : Xtop ⟶ Ytop)
    (ht : tX ≫ fbot = fbot ≫ tY) (hr : rX ≫ ftop = fbot ≫ rY) :
    mkOrbitDiagram Xbot Xtop tX rX htX htrX ⟶ mkOrbitDiagram Ybot Ytop tY rY htY htrY :=
  mkOrbitHomTo (mkOrbitDiagram Ybot Ytop tY rY htY htrY)
    (fbot ≫ eqToHom (orbObj_bot Ybot Ytop).symm)
    (ftop ≫ eqToHom (orbObj_top Ybot Ytop).symm)
    (by
      change tX ≫ fbot ≫ eqToHom _ = (fbot ≫ eqToHom _) ≫ orbMap Ybot Ytop tY rY tauHom
      rw [orbMap_bot_tau]; simp [reassoc_of% ht])
    (by
      change rX ≫ ftop ≫ eqToHom _ = (fbot ≫ eqToHom _) ≫ orbMap Ybot Ytop tY rY rhoHom
      rw [orbMap_bot_top]; simp [reassoc_of% hr])

theorem mkOrbitNatTrans_app_bot {C : Type 1} [LargeCategory C]
    {Xbot Xtop Ybot Ytop : C}
    {tX : Xbot ⟶ Xbot} {rX : Xbot ⟶ Xtop} {htX : tX ≫ tX = 𝟙 Xbot} {htrX : tX ≫ rX = rX}
    {tY : Ybot ⟶ Ybot} {rY : Ybot ⟶ Ytop} {htY : tY ≫ tY = 𝟙 Ybot} {htrY : tY ≫ rY = rY}
    (fbot : Xbot ⟶ Ybot) (ftop : Xtop ⟶ Ytop)
    (ht : tX ≫ fbot = fbot ≫ tY) (hr : rX ≫ ftop = fbot ≫ rY) :
    (mkOrbitNatTrans (htX := htX) (htrX := htrX) (htY := htY) (htrY := htrY)
      fbot ftop ht hr).app oBot =
      eqToHom (orbObj_bot Xbot Xtop) ≫ fbot ≫ eqToHom (orbObj_bot Ybot Ytop).symm :=
  mkOrbitHomTo_app_bot _ _ _ _ _

theorem mkOrbitNatTrans_app_top {C : Type 1} [LargeCategory C]
    {Xbot Xtop Ybot Ytop : C}
    {tX : Xbot ⟶ Xbot} {rX : Xbot ⟶ Xtop} {htX : tX ≫ tX = 𝟙 Xbot} {htrX : tX ≫ rX = rX}
    {tY : Ybot ⟶ Ybot} {rY : Ybot ⟶ Ytop} {htY : tY ≫ tY = 𝟙 Ybot} {htrY : tY ≫ rY = rY}
    (fbot : Xbot ⟶ Ybot) (ftop : Xtop ⟶ Ytop)
    (ht : tX ≫ fbot = fbot ≫ tY) (hr : rX ≫ ftop = fbot ≫ rY) :
    (mkOrbitNatTrans (htX := htX) (htrX := htrX) (htY := htY) (htrY := htrY)
      fbot ftop ht hr).app oTop =
      eqToHom (orbObj_top Xbot Xtop) ≫ ftop ≫ eqToHom (orbObj_top Ybot Ytop).symm :=
  mkOrbitHomTo_app_top _ _ _ _ _

-- Injective objects in OrbitCategory G2 ⥤ ModuleCat ℚ

theorem injective_of_all_subsingleton (F : OrbitCategory G2 ⥤ ModuleCat ℚ)
    (hsub : ∀ H : OrbitCategory G2, Subsingleton (F.obj H)) : Injective F where
  factors _ _ _ :=
    ⟨0, by
      apply NatTrans.ext; funext H; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact (hsub H).elim _ _⟩

def coindBotMod : OrbitCategory G2 ⥤ ModuleCat ℚ where
  obj H := ModuleCat.of ℚ ((H ⟶ oBot) → ℚ)
  map φ := ModuleCat.ofHom
    { toFun := fun l ψ => l (φ ≫ ψ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun l => funext fun ψ =>
    congrArg l (Category.id_comp ψ))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun l => funext fun ψ =>
    congrArg l (Category.assoc _ _ ψ))

theorem injective_coindBotMod : Injective coindBotMod where
  factors {U V} g i hi := by
    have hiBot : Mono (i.app oBot) := (NatTrans.mono_iff_mono_app i).mp hi oBot
    have hinj : Function.Injective (i.app oBot).hom :=
      (ModuleCat.mono_iff_injective (i.app oBot)).mp hiBot
    obtain ⟨ret, hret⟩ :=
      LinearMap.exists_leftInverse_of_injective (i.app oBot).hom (LinearMap.ker_eq_bot.mpr hinj)
    let evalId : (U.obj oBot : Type) →ₗ[ℚ] ℚ :=
      { toFun := fun u => (g.app oBot).hom u (𝟙 oBot)
        map_add' := fun u₁ u₂ => by rw [map_add]; rfl
        map_smul' := fun q u => by rw [map_smul]; rfl }
    let extFun : (V.obj oBot : Type) →ₗ[ℚ] ℚ := evalId.comp ret
    refine ⟨{
      app := fun H => ModuleCat.ofHom
        { toFun := fun v ψ => extFun ((V.map ψ).hom v)
          map_add' := fun v₁ v₂ => by funext ψ; simp
          map_smul' := fun q v => by funext ψ; simp }
      naturality := fun _ _ φ => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext ψ
        change extFun ((V.map ψ).hom ((V.map φ).hom v)) = extFun ((V.map (φ ≫ ψ)).hom v)
        rw [V.map_comp]; rfl }, ?_⟩
    apply NatTrans.ext; funext H; apply ModuleCat.hom_ext; apply LinearMap.ext; intro u; funext ψ
    change evalId (ret ((V.map ψ).hom ((i.app H).hom u))) = (g.app H).hom u ψ
    have hnat : (V.map ψ).hom ((i.app H).hom u) = (i.app oBot).hom ((U.map ψ).hom u) :=
      (congrArg (fun h : U.obj H ⟶ V.obj oBot => h.hom u) (i.naturality ψ)).symm
    have hru : ret ((i.app oBot).hom ((U.map ψ).hom u)) = (U.map ψ).hom u :=
      LinearMap.congr_fun hret _
    rw [hnat, hru]
    have hgnat : (g.app oBot).hom ((U.map ψ).hom u) = (coindBotMod.map ψ).hom ((g.app H).hom u) :=
      congrArg (fun h : U.obj H ⟶ coindBotMod.obj oBot => h.hom u) (g.naturality ψ)
    change (g.app oBot).hom ((U.map ψ).hom u) (𝟙 oBot) = (g.app H).hom u ψ
    exact (congrFun hgnat (𝟙 oBot)).trans (congrArg ((g.app H).hom u) (Category.comp_id ψ))

theorem injective_of_signed_pair (F : OrbitCategory G2 ⥤ ModuleCat ℚ)
    (hTop : Subsingleton (F.obj oTop))
    (e : (F.obj oBot : Type) ≃ₗ[ℚ] ℚ × ℚ)
    (htau : ∀ v : F.obj oBot, e ((F.map tauHom).hom v) = ((e v).1, -(e v).2)) :
    Injective F := by
  let decId : ∀ ψ : oBot ⟶ oBot, Decidable (ψ = 𝟙 oBot) := fun ψ => Classical.propDecidable _
  let toBot : (F.obj oBot : Type) →ₗ[ℚ] ((oBot ⟶ oBot) → ℚ) :=
    { toFun := fun v ψ =>
        @ite ℚ (ψ = 𝟙 oBot) (decId ψ) ((e v).1 + (e v).2) ((e v).1 - (e v).2)
      map_add' := fun v₁ v₂ => by
        funext ψ; dsimp
        by_cases h : ψ = 𝟙 oBot
        · simp [@if_pos _ (decId ψ) h, map_add]; ring
        · simp [@if_neg _ (decId ψ) h, map_add]; ring
      map_smul' := fun q v => by
        funext ψ; dsimp
        by_cases h : ψ = 𝟙 oBot
        · simp [@if_pos _ (decId ψ) h, map_smul]; ring
        · simp [@if_neg _ (decId ψ) h, map_smul]; ring }
  let fromBot : ((oBot ⟶ oBot) → ℚ) →ₗ[ℚ] (F.obj oBot : Type) :=
    { toFun := fun l =>
        e.symm ((l (𝟙 oBot) + l tauHom) / 2, (l (𝟙 oBot) - l tauHom) / 2)
      map_add' := fun l₁ l₂ => by
        rw [← e.symm.map_add]; congr 1; ext <;> dsimp <;> ring
      map_smul' := fun q l => by
        rw [← e.symm.map_smul]; congr 1; ext <;> dsimp <;> ring }
  let fwd : F ⟶ coindBotMod :=
    { app := fun H =>
        @dite _ (H = oBot) (isBotDec H)
          (fun hH => by subst hH; exact ModuleCat.ofHom toBot)
          (fun _ => 0)
      naturality := fun {H K} φ => by
        rcases orbit_eq_bot_or_top H with rfl | rfl <;>
          rcases orbit_eq_bot_or_top K with rfl | rfl
        · rw [dif_pos rfl]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext ψ
          rcases bot_end_dichotomy φ with rfl | rfl
          · change toBot ((F.map (𝟙 oBot)).hom v) ψ = toBot v (𝟙 oBot ≫ ψ)
            rw [F.map_id, Category.id_comp]; rfl
          · rcases bot_end_dichotomy ψ with rfl | rfl
            · change toBot ((F.map tauHom).hom v) (𝟙 oBot) = toBot v (tauHom ≫ 𝟙 oBot)
              rw [Category.comp_id]
              dsimp [toBot]
              rw [@if_pos _ (decId _) rfl, @if_neg _ (decId _) tauHom_ne_id, htau]
              dsimp; ring
            · change toBot ((F.map tauHom).hom v) tauHom = toBot v (tauHom ≫ tauHom)
              rw [tauHom_comp_tauHom]
              dsimp [toBot]
              rw [@if_neg _ (decId _) tauHom_ne_id, @if_pos _ (decId _) rfl, htau]
              dsimp; ring
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
          funext ψ; exact False.elim (top_to_bot_false ψ)
        · exact False.elim (top_to_bot_false φ)
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
          funext ψ; exact False.elim (top_to_bot_false ψ) }
  let bwd : coindBotMod ⟶ F :=
    { app := fun H =>
        @dite _ (H = oBot) (isBotDec H)
          (fun hH => by subst hH; exact ModuleCat.ofHom fromBot)
          (fun _ => 0)
      naturality := fun {H K} φ => by
        rcases orbit_eq_bot_or_top H with rfl | rfl <;>
          rcases orbit_eq_bot_or_top K with rfl | rfl
        · rw [dif_pos rfl]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro l
          rcases bot_end_dichotomy φ with rfl | rfl
          · change fromBot ((coindBotMod.map (𝟙 oBot)).hom l) = (F.map (𝟙 oBot)).hom (fromBot l)
            rw [coindBotMod.map_id, F.map_id]; rfl
          · apply e.injective
            change e (fromBot ((coindBotMod.map tauHom).hom l)) =
              e ((F.map tauHom).hom (fromBot l))
            rw [htau]
            have h1 : ((coindBotMod.map tauHom).hom l) (𝟙 oBot) = l tauHom :=
              congrArg l (Category.comp_id tauHom)
            have h2 : ((coindBotMod.map tauHom).hom l) tauHom = l (𝟙 oBot) :=
              congrArg l tauHom_comp_tauHom
            simp only [fromBot, LinearMap.coe_mk, AddHom.coe_mk,
              LinearEquiv.apply_symm_apply, h1, h2]
            exact Prod.ext (by dsimp; ring) (by dsimp; ring)
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; exact hTop.elim _ _
        · exact False.elim (top_to_bot_false φ)
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; exact hTop.elim _ _ }
  have hfb : fwd ≫ bwd = 𝟙 F := by
    apply NatTrans.ext; funext H; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    rcases orbit_eq_bot_or_top H with rfl | rfl
    · apply e.injective
      have hf0 : fwd.app oBot = ModuleCat.ofHom toBot := dif_pos rfl
      have hb0 : bwd.app oBot = ModuleCat.ofHom fromBot := dif_pos rfl
      have hcomp : ((fwd ≫ bwd).app oBot).hom v = fromBot (toBot v) := by
        rw [NatTrans.comp_app, hf0, hb0]; rfl
      rw [hcomp]
      change e (fromBot (toBot v)) = e v
      have ht1 : toBot v (𝟙 oBot) = (e v).1 + (e v).2 := @if_pos _ (decId _) rfl _ _ _
      have ht2 : toBot v tauHom = (e v).1 - (e v).2 := @if_neg _ (decId _) tauHom_ne_id _ _ _
      simp only [fromBot, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ht1, ht2]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    · exact hTop.elim _ _
  refine ⟨fun g i hi => ?_⟩
  have : Mono i := hi
  obtain ⟨h, hh⟩ := injective_coindBotMod.factors (g ≫ fwd) i
  exact ⟨h ≫ bwd, by rw [← Category.assoc, hh, Category.assoc, hfb, Category.comp_id]⟩

-- Explicit finite-dimensional rational CDGAs M_⊥, N_⊥, Q_M, Q_N

theorem degCast_heq {E : ℕ → Type} {m n : ℕ} (h : m = n) (x : E m) : degCast h x ≍ x := by
  subst h; rfl

theorem degCast_zero {E : ℕ → Type} [∀ n, AddCommGroup (E n)] {m n : ℕ} (h : m = n) :
    degCast (E := E) h 0 = 0 := by
  subst h; rfl

theorem degCast_add {E : ℕ → Type} [∀ n, AddCommGroup (E n)] {m n : ℕ} (h : m = n)
    (x y : E m) : degCast h (x + y) = degCast h x + degCast h y := by
  subst h; rfl

theorem degCast_smul {E : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    {m n : ℕ} (h : m = n) (q : ℚ) (x : E m) : degCast h (q • x) = q • degCast h x := by
  subst h; rfl

theorem heq_add_of_heq {E : ℕ → Type} [∀ n, AddCommGroup (E n)] {a b : ℕ} (h : a = b)
    {x₁ x₂ : E a} {y₁ y₂ : E b} (h1 : x₁ ≍ y₁) (h2 : x₂ ≍ y₂) : x₁ + x₂ ≍ y₁ + y₂ := by
  subst h; cases h1; cases h2; rfl

theorem heq_smul_of_heq {E : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    {a b : ℕ} (h : a = b) (q : ℚ) {x : E a} {y : E b} (hxy : x ≍ y) : q • x ≍ q • y := by
  subst h; cases hxy; rfl

theorem heq_zero_of_eq {E : ℕ → Type} [∀ n, AddCommGroup (E n)] {a b : ℕ} (h : a = b) :
    (0 : E a) ≍ (0 : E b) := by
  subst h; rfl

/-- Direct constructor for `trivCDGA` (`ℚ` in degree `0`), `qmCDGA` (`ℚ ⊕ ℚ·w_+`, `|w_+| = 3`),
`nbotCDGA` (`ℚ[x]/(x^2)`, `|x| = 2`), and the 6-dimensional `mbotCDGA` (`x^2 = c_+`,
`d(w_±) = c_±`). -/
abbrev connDeg (P : ℕ → Type) : ℕ → Type
  | 0 => ℚ
  | n + 1 => P n

instance instConnAddCommGroup (P : ℕ → Type) [∀ n, AddCommGroup (P n)] :
    ∀ n, AddCommGroup (connDeg P n)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | m + 1 => inferInstanceAs (AddCommGroup (P m))

instance instConnModule (P : ℕ → Type) [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)] :
    ∀ n, Module ℚ (connDeg P n)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | m + 1 => inferInstanceAs (Module ℚ (P m))

def connMul (P : ℕ → Type) [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1)) :
    ∀ {m n : ℕ}, connDeg P m → connDeg P n → connDeg P (m + n)
  | 0, 0, (x : ℚ), (y : ℚ) => (x * y : ℚ)
  | 0, n + 1, (q : ℚ), y =>
    degCast (E := connDeg P) (Nat.zero_add (n + 1)).symm (q • y)
  | _ + 1, 0, x, (q : ℚ) => q • x
  | m + 1, n + 1, x, y =>
    degCast (E := connDeg P) (Nat.succ_add m (n + 1)).symm (pmul x y)

def connDiff (P : ℕ → Type) [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pdiff : ∀ n : ℕ, P n →ₗ[ℚ] P (n + 1)) :
    (n : ℕ) → connDeg P n →ₗ[ℚ] connDeg P (n + 1)
  | 0 => 0
  | n + 1 => pdiff n

theorem connMul_zero_succ_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1))
    {a b : ℕ} (h : a = b + 1) (q : ℚ) (u : connDeg P a) (v : P b) (huv : u ≍ v) :
    connMul P pmul (m := 0) (n := a) q u ≍ (q • v : P b) := by
  subst h; cases huv; exact degCast_heq _ _

theorem connMul_succ_zero_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1))
    {a b : ℕ} (h : a = b + 1) (u : connDeg P a) (v : P b) (q : ℚ) (huv : u ≍ v) :
    connMul P pmul (m := a) (n := 0) u q ≍ (q • v : P b) := by
  subst h; cases huv; exact HEq.rfl

theorem connMul_ss_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1)) {b d : ℕ} (v : P b) (z : P d) :
    connMul P pmul (m := b + 1) (n := d + 1) v z ≍ pmul v z :=
  degCast_heq (E := connDeg P) (Nat.succ_add b (d + 1)).symm (pmul v z)

theorem connMul_0s_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1)) {b : ℕ} (q : ℚ) (v : P b) :
    connMul P pmul (m := 0) (n := b + 1) q v ≍ (q • v : P b) :=
  degCast_heq (E := connDeg P) (Nat.zero_add (b + 1)).symm (q • v)

theorem connMul_succ_succ_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1))
    {a b c d : ℕ} (ha : a = b + 1) (hc : c = d + 1)
    (u : connDeg P a) (v : P b) (w : connDeg P c) (z : P d) (huv : u ≍ v) (hwz : w ≍ z) :
    connMul P pmul (m := a) (n := c) u w ≍ pmul v z := by
  subst ha; subst hc; cases huv; cases hwz; exact connMul_ss_heq (P := P) pmul v z

theorem connDiff_succ_heq {P : ℕ → Type} [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pdiff : ∀ n : ℕ, P n →ₗ[ℚ] P (n + 1))
    {a b : ℕ} (ha : a = b + 1) (u : connDeg P a) (v : P b) (huv : u ≍ v) :
    connDiff P pdiff a u ≍ pdiff b v := by
  subst ha; cases huv; exact HEq.rfl

def mkConnCDGA (P : ℕ → Type) [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    (pmul : ∀ {m n : ℕ}, P m → P n → P (m + n + 1))
    (pdiff : ∀ n : ℕ, P n →ₗ[ℚ] P (n + 1))
    (pmul_add : ∀ {m n} (x : P m) (y z : P n), pmul x (y + z) = pmul x y + pmul x z)
    (padd_mul : ∀ {m n} (x y : P m) (z : P n), pmul (x + y) z = pmul x z + pmul y z)
    (pmul_smul : ∀ {m n} (q : ℚ) (x : P m) (y : P n), pmul x (q • y) = q • pmul x y)
    (psmul_mul : ∀ {m n} (q : ℚ) (x : P m) (y : P n), pmul (q • x) y = q • pmul x y)
    (pmul_triple_r : ∀ {k m n} (x : P k) (y : P m) (z : P n), pmul x (pmul y z) = 0)
    (pmul_triple_l : ∀ {k m n} (x : P k) (y : P m) (z : P n), pmul (pmul x y) z = 0)
    (pmul_comm : ∀ {m n} (x : P m) (y : P n),
      pmul x y = ((-1 : ℚ) ^ ((m + 1) * (n + 1))) • degCast (E := P) (by omega) (pmul y x))
    (pdiff_sq : ∀ {n} (x : P n), pdiff (n + 1) (pdiff n x) = 0)
    (pleibniz : ∀ {m n} (x : P m) (y : P n),
      pdiff (m + n + 1) (pmul x y) =
        degCast (E := P) (by omega) (pmul (pdiff m x) y) +
          ((-1 : ℚ) ^ (m + 1)) • pmul x (pdiff n y)) : RatCDGA where
  deg := connDeg P
  instAddCommGroup := instConnAddCommGroup P
  instModule := instConnModule P
  one := (1 : ℚ)
  mul := connMul P pmul
  diff := connDiff P pdiff
  mul_add {m n} x y z := by
    cases m <;> cases n
    · exact mul_add (x : ℚ) y z
    · dsimp [connMul]; rw [smul_add, degCast_add]
    · exact add_smul (y : ℚ) z x
    · dsimp [connMul]; rw [pmul_add, degCast_add]
  add_mul {m n} x y z := by
    cases m <;> cases n
    · exact add_mul (x : ℚ) y z
    · dsimp [connMul]; rw [add_smul, degCast_add]
    · exact smul_add (z : ℚ) x y
    · dsimp [connMul]; rw [padd_mul, degCast_add]
  mul_smul {m n} q x y := by
    cases m <;> cases n
    · exact mul_left_comm (x : ℚ) q y
    · dsimp [connMul]; rw [smul_comm, degCast_smul]
    · exact mul_smul q (y : ℚ) x
    · dsimp [connMul]; rw [pmul_smul, degCast_smul]
  smul_mul {m n} q x y := by
    cases m <;> cases n
    · exact mul_assoc q (x : ℚ) y
    · dsimp [connMul]; rw [mul_smul, degCast_smul]
    · exact smul_comm (y : ℚ) q x
    · dsimp [connMul]; rw [psmul_mul, degCast_smul]
  one_mul {n} x := by
    apply eq_of_heq
    refine (degCast_heq _ _).trans ?_
    cases n
    · exact heq_of_eq (one_mul (x : ℚ))
    · exact (degCast_heq _ _).trans (heq_of_eq (one_smul ℚ x))
  mul_one {n} x := by
    cases n
    · exact mul_one (x : ℚ)
    · exact one_smul ℚ x
  mul_assoc {k m n} x y z := by
    apply eq_of_heq
    refine (degCast_heq _ _).trans ?_
    cases k <;> cases m <;> cases n
    · exact heq_of_eq (mul_assoc (x : ℚ) y z)
    · rename_i n
      refine (connMul_zero_succ_heq pmul (b := n) rfl ((x : ℚ) * y) z z HEq.rfl).trans ?_
      refine (heq_of_eq (mul_smul (x : ℚ) y z)).trans ?_
      exact (connMul_zero_succ_heq pmul (b := n) (Nat.zero_add _) x _ ((y : ℚ) • z)
        (connMul_0s_heq (P := P) pmul y z)).symm
    · rename_i m
      refine (connMul_succ_zero_heq pmul (b := m) (Nat.zero_add _) _ ((x : ℚ) • y) z
        (connMul_0s_heq (P := P) pmul x y)).trans ?_
      exact (heq_of_eq (smul_comm (z : ℚ) (x : ℚ) y)).trans (connMul_0s_heq (P := P) pmul x _).symm
    · rename_i m n
      refine (connMul_succ_succ_heq pmul (b := m) (d := n) (Nat.zero_add _) rfl
        _ ((x : ℚ) • y) z z (connMul_0s_heq (P := P) pmul x y) HEq.rfl).trans ?_
      refine (heq_of_eq (psmul_mul (x : ℚ) y z)).trans ?_
      exact (connMul_zero_succ_heq pmul (b := m + n + 1) (Nat.succ_add m (n + 1)) x _ (pmul y z)
        (connMul_ss_heq (P := P) pmul y z)).symm
    · rename_i k
      let xp : P k := x; let yq : ℚ := y; let zq : ℚ := z
      change zq • (yq • xp) ≍ (yq * zq) • xp
      exact heq_of_eq ((mul_smul zq yq xp).symm.trans (congrArg (· • xp) (mul_comm zq yq)))
    · rename_i k n
      let xp : P k := x; let yq : ℚ := y; let zp : P n := z
      refine (connMul_ss_heq (P := P) pmul (yq • xp) zp).trans ?_
      refine (heq_of_eq ((psmul_mul yq xp zp).trans (pmul_smul yq xp zp).symm)).trans ?_
      exact (connMul_succ_succ_heq pmul (b := k) (d := n) rfl (Nat.zero_add _) x x _ ((y : ℚ) • z)
        HEq.rfl (connMul_0s_heq (P := P) pmul y z)).symm
    · rename_i k m
      refine (connMul_succ_zero_heq pmul (b := k + m + 1) (Nat.succ_add k (m + 1)) _ (pmul x y) z
        (connMul_ss_heq (P := P) pmul x y)).trans ?_
      exact (heq_of_eq (pmul_smul (z : ℚ) x y).symm).trans
        (connMul_ss_heq (P := P) pmul x ((z : ℚ) • y)).symm
    · rename_i k m n
      have hL : connMul P pmul (m := (k + 1) + (m + 1)) (n := n + 1)
          (connMul P pmul (m := k + 1) (n := m + 1) x y) z ≍ (0 : P (k + m + 1 + n + 1)) :=
        (connMul_succ_succ_heq pmul (b := k + m + 1) (d := n) (Nat.succ_add k (m + 1)) rfl
          _ (pmul x y) z z (connMul_ss_heq (P := P) pmul x y) HEq.rfl).trans
          (heq_of_eq (pmul_triple_l x y z))
      have hR : connMul P pmul (m := k + 1) (n := (m + 1) + (n + 1))
          x (connMul P pmul (m := m + 1) (n := n + 1) y z) ≍ (0 : P (k + (m + n + 1) + 1)) :=
        (connMul_succ_succ_heq pmul (b := k) (d := m + n + 1) rfl (Nat.succ_add m (n + 1))
          x x _ (pmul y z) HEq.rfl (connMul_ss_heq (P := P) pmul y z)).trans
          (heq_of_eq (pmul_triple_r x y z))
      have h0eq : k + m + 1 + n + 1 = k + (m + n + 1) + 1 := by omega
      exact hL.trans ((heq_zero_of_eq (E := P) h0eq).trans hR.symm)
  mul_comm_graded {m n} x y := by
    apply eq_of_heq
    cases m <;> cases n
    · exact heq_of_eq (by
        change (x : ℚ) * y = (-1 : ℚ) ^ 0 • ((y : ℚ) * x)
        rw [pow_zero, one_smul, mul_comm])
    · rename_i n
      have h1 : (-1 : ℚ) ^ (0 * (n + 1)) = 1 := by rw [zero_mul, pow_zero]
      rw [h1, one_smul]
      exact (degCast_heq _ _).trans (degCast_heq _ _).symm
    · rename_i m
      have h1 : (-1 : ℚ) ^ ((m + 1) * 0) = 1 := by rw [mul_zero, pow_zero]
      rw [h1, one_smul]
      exact ((degCast_heq _ _).trans (degCast_heq _ _)).symm
    · rename_i m n
      refine (connMul_ss_heq (P := P) pmul x y).trans ((heq_of_eq (pmul_comm x y)).trans ?_)
      exact heq_smul_of_heq (E := connDeg P) (a := (m + n + 1) + 1) (b := (m + 1) + (n + 1))
        (Nat.succ_add m (n + 1)).symm ((-1 : ℚ) ^ ((m + 1) * (n + 1)))
        ((degCast_heq (E := P) _ _).trans
          ((degCast_heq _ _).trans (connMul_ss_heq (P := P) pmul y x)).symm)
  diff_sq {n} x := by
    cases n
    · exact (pdiff 0).map_zero
    · exact pdiff_sq x
  leibniz {m n} x y := by
    cases m <;> cases n
    · change (0 : P 0) = degCast (E := connDeg P) (Nat.succ_add 0 0) ((y : ℚ) • (0 : P 0)) +
        (-1 : ℚ) ^ 0 • degCast (E := connDeg P) (Nat.zero_add 1).symm ((x : ℚ) • (0 : P 0))
      simp [degCast_zero]
    · rename_i n
      have hz : pmul (0 : P 0) y = 0 := by simpa using psmul_mul 0 (0 : P 0) y
      have h1 : degCast (E := connDeg P) (Nat.succ_add 0 (n + 1))
          (connMul P pmul (m := 1) (n := n + 1) (connDiff P pdiff 0 x) y) = 0 := by
        apply eq_of_heq
        refine (degCast_heq _ _).trans ?_
        refine (connMul_succ_succ_heq pmul (b := 0) (d := n) rfl rfl
          (0 : P 0) (0 : P 0) y y HEq.rfl HEq.rfl).trans ?_
        exact (heq_of_eq hz).trans
          (heq_zero_of_eq (E := connDeg P) (a := (0 + n + 1) + 1)
            (b := (0 + (n + 1)) + 1) (by omega))
      have hadd0 : ∀ {T : Type} [AddCommGroup T] [Module ℚ T] (a b : T), a = 0 →
          a + (-1 : ℚ) ^ 0 • b = b := fun a b ha => by rw [ha, zero_add, pow_zero, one_smul]
      refine Eq.trans ?_ (hadd0 _ _ h1).symm
      apply eq_of_heq
      refine (connDiff_succ_heq pdiff (b := n) (Nat.zero_add _) _ ((x : ℚ) • y)
        (connMul_0s_heq (P := P) pmul x y)).trans ?_
      exact (heq_of_eq ((pdiff n).map_smul (x : ℚ) y)).trans
        (connMul_0s_heq (P := P) pmul x (pdiff n y)).symm
    · rename_i m
      have hz : pmul x (0 : P 0) = 0 := by simpa using pmul_smul 0 x (0 : P 0)
      have h2 : connMul P pmul (m := m + 1) (n := 1) x (connDiff P pdiff 0 y) = 0 := by
        apply eq_of_heq
        exact (connMul_ss_heq (P := P) pmul x (0 : P 0)).trans
          ((heq_of_eq hz).trans
            (heq_zero_of_eq (E := connDeg P) (a := (m + 0 + 1) + 1) (b := (m + 1) + 1)
              (Nat.succ_add m 1).symm))
      have hadd2 : ∀ {T : Type} [AddCommGroup T] [Module ℚ T] (q : ℚ) (a b : T), b = 0 →
          a + q • b = a := fun q a b hb => by rw [hb, smul_zero, add_zero]
      refine Eq.trans ?_ (hadd2 _ _ _ h2).symm
      apply eq_of_heq
      exact (heq_of_eq ((pdiff m).map_smul (y : ℚ) x)).trans
        (degCast_heq (E := connDeg P) (Nat.succ_add (m + 1) 0) ((y : ℚ) • pdiff m x)).symm
    · rename_i m n
      apply eq_of_heq
      have he1 : (m + 1) + (n + 1) = (m + n + 1) + 1 := Nat.succ_add m (n + 1)
      have he2 : (m + n + 2) + 1 = ((m + 1) + (n + 1)) + 1 := congrArg (· + 1) he1.symm
      refine (connDiff_succ_heq pdiff (b := m + n + 1) he1 _ (pmul x y)
        (connMul_ss_heq (P := P) pmul x y)).trans ?_
      refine (heq_of_eq (pleibniz x y)).trans ?_
      refine heq_add_of_heq (E := connDeg P) (a := (m + n + 2) + 1) he2 ?_ ?_
      · exact (degCast_heq (E := P) _ _).trans
          ((degCast_heq _ _).trans (connMul_ss_heq (P := P) pmul (pdiff m x) y)).symm
      · exact heq_smul_of_heq (E := connDeg P) (a := (m + n + 2) + 1) he2 _
          (connMul_ss_heq (P := P) pmul x (pdiff n y)).symm

def mkConnHom {P Q : ℕ → Type}
    [∀ n, AddCommGroup (P n)] [∀ n, Module ℚ (P n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module ℚ (Q n)]
    {pmulP : ∀ {m n}, P m → P n → P (m + n + 1)} {pdiffP : ∀ n, P n →ₗ[ℚ] P (n + 1)}
    {pmulQ : ∀ {m n}, Q m → Q n → Q (m + n + 1)} {pdiffQ : ∀ n, Q n →ₗ[ℚ] Q (n + 1)}
    {hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hP9}
    {hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ8 hQ9}
    (fp : ∀ n : ℕ, P n →ₗ[ℚ] Q n)
    (hmul : ∀ {m n} (x : P m) (y : P n), fp (m + n + 1) (pmulP x y) = pmulQ (fp m x) (fp n y))
    (hdiff : ∀ {n} (x : P n), fp (n + 1) (pdiffP n x) = pdiffQ n (fp n x)) :
    mkConnCDGA P pmulP pdiffP hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hP9 ⟶
      mkConnCDGA Q pmulQ pdiffQ hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ8 hQ9 :=
  let fn : (n : ℕ) → connDeg P n →ₗ[ℚ] connDeg Q n
    | 0 => LinearMap.id
    | n + 1 => fp n
  have hfn : ∀ {a b} (ha : a = b + 1) (u : connDeg P a) (v : P b),
      u ≍ v → fn a u ≍ fp b v := by
    intro a b ha u v huv; subst ha; cases huv; rfl
  { toFun := fn
    map_one := rfl
    map_mul := fun {m n} x y => by
      apply eq_of_heq
      cases m <;> cases n
      · exact HEq.rfl
      · rename_i n
        let xq : ℚ := x; let yp : P n := y
        refine (hfn (b := n) (Nat.zero_add _) _ (xq • yp)
          (connMul_0s_heq (P := P) pmulP xq yp)).trans ?_
        exact (heq_of_eq ((fp n).map_smul xq yp)).trans
          (connMul_0s_heq (P := Q) pmulQ xq (fp n yp)).symm
      · rename_i m
        exact heq_of_eq ((fp m).map_smul (y : ℚ) x)
      · rename_i m n
        refine (hfn (b := m + n + 1) (Nat.succ_add m (n + 1)) _ (pmulP x y)
          (connMul_ss_heq (P := P) pmulP x y)).trans ?_
        exact (heq_of_eq (hmul x y)).trans (connMul_ss_heq (P := Q) pmulQ (fp m x) (fp n y)).symm
    map_diff := fun {n} x => by
      cases n
      · exact (fp 0).map_zero
      · exact hdiff x }

def trivCDGA : RatCDGA :=
  mkConnCDGA (fun _ => PUnit) (fun _ _ => PUnit.unit) (fun _ => 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

def qmPos : ℕ → Type
  | 2 => ℚ
  | _ => PUnit

instance instAddCommGroupQmPos : ∀ n, AddCommGroup (qmPos n)
  | 0 => PUnit.addCommGroup
  | 1 => PUnit.addCommGroup
  | 2 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 3 => PUnit.addCommGroup

instance instModuleQmPos : ∀ n, Module ℚ (qmPos n)
  | 0 => PUnit.module
  | 1 => PUnit.module
  | 2 => inferInstanceAs (Module ℚ ℚ)
  | _ + 3 => PUnit.module

def qmCDGA : RatCDGA :=
  mkConnCDGA qmPos (fun _ _ => 0) (fun _ => 0)
    (fun _ _ _ => (zero_add 0).symm) (fun _ _ _ => (zero_add 0).symm)
    (fun q _ _ => (smul_zero q).symm) (fun q _ _ => (smul_zero q).symm)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => by rw [degCast_zero, smul_zero])
    (fun _ => rfl) (fun _ _ => by simp [degCast_zero])

def nbotPos : ℕ → Type
  | 1 => ℚ
  | _ => PUnit

instance instAddCommGroupNbotPos : ∀ n, AddCommGroup (nbotPos n)
  | 0 => PUnit.addCommGroup
  | 1 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 2 => PUnit.addCommGroup

instance instModuleNbotPos : ∀ n, Module ℚ (nbotPos n)
  | 0 => PUnit.module
  | 1 => inferInstanceAs (Module ℚ ℚ)
  | _ + 2 => PUnit.module

def nbotCDGA : RatCDGA :=
  mkConnCDGA nbotPos (fun _ _ => 0) (fun _ => 0)
    (fun _ _ _ => (zero_add 0).symm) (fun _ _ _ => (zero_add 0).symm)
    (fun q _ _ => (smul_zero q).symm) (fun q _ _ => (smul_zero q).symm)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => by rw [degCast_zero, smul_zero])
    (fun _ => rfl) (fun _ _ => by simp [degCast_zero])

def mbotPos : ℕ → Type
  | 1 => ℚ
  | 2 => ℚ × ℚ
  | 3 => ℚ × ℚ
  | _ => PUnit

instance instAddCommGroupMbotPos : ∀ n, AddCommGroup (mbotPos n)
  | 0 => PUnit.addCommGroup
  | 1 => inferInstanceAs (AddCommGroup ℚ)
  | 2 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | 3 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | _ + 4 => PUnit.addCommGroup

instance instModuleMbotPos : ∀ n, Module ℚ (mbotPos n)
  | 0 => PUnit.module
  | 1 => inferInstanceAs (Module ℚ ℚ)
  | 2 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | 3 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | _ + 4 => PUnit.module

def mbotPmul : ∀ {m n : ℕ}, mbotPos m → mbotPos n → mbotPos (m + n + 1)
  | 1, 1, (x : ℚ), (y : ℚ) => (x * y, (0 : ℚ))
  | 0, _, _, _ => 0
  | 1, 0, _, _ => 0
  | 1, _ + 2, _, _ => 0
  | _ + 2, _, _, _ => 0

theorem mbotPmul_zero_of_ne {m n : ℕ} (h : ¬ (m = 1 ∧ n = 1)) (x : mbotPos m) (y : mbotPos n) :
    mbotPmul x y = 0 := by
  match m, n with
  | 1, 1 => exact False.elim (h ⟨rfl, rfl⟩)
  | 0, _ => rfl
  | 1, 0 => rfl
  | 1, _ + 2 => rfl
  | _ + 2, _ => rfl

def mbotPdiff : (n : ℕ) → mbotPos n →ₗ[ℚ] mbotPos (n + 1)
  | 2 => LinearMap.id
  | 0 => 0
  | 1 => 0
  | 3 => 0
  | _ + 4 => 0

def mbotCDGA : RatCDGA :=
  mkConnCDGA mbotPos mbotPmul mbotPdiff
    (fun {m n} x y z => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        let x' : ℚ := x; let y' : ℚ := y; let z' : ℚ := z
        exact Prod.ext (mul_add x' y' z') (add_zero (0 : ℚ)).symm
      · simp [mbotPmul_zero_of_ne h])
    (fun {m n} x y z => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        let x' : ℚ := x; let y' : ℚ := y; let z' : ℚ := z
        exact Prod.ext (add_mul x' y' z') (add_zero (0 : ℚ)).symm
      · simp [mbotPmul_zero_of_ne h])
    (fun {m n} q x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        let x' : ℚ := x; let y' : ℚ := y
        exact Prod.ext (mul_left_comm x' q y') (mul_zero q).symm
      · simp [mbotPmul_zero_of_ne h])
    (fun {m n} q x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        let x' : ℚ := x; let y' : ℚ := y
        exact Prod.ext (mul_assoc q x' y') (mul_zero q).symm
      · simp [mbotPmul_zero_of_ne h])
    (fun {k m n} x y z => by
      by_cases h : k = 1 ∧ m + n + 1 = 1
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        rcases h with ⟨rfl, _⟩; subst hm0; subst hn0
        let x' : ℚ := x
        exact Prod.ext (mul_zero x') rfl
      · exact mbotPmul_zero_of_ne h x (mbotPmul y z))
    (fun {k m n} x y z => by
      by_cases h : k + m + 1 = 1 ∧ n = 1
      · have hk0 : k = 0 := by omega
        have hm0 : m = 0 := by omega
        rcases h with ⟨_, rfl⟩; subst hk0; subst hm0
        let z' : ℚ := z
        exact Prod.ext (zero_mul z') rfl
      · exact mbotPmul_zero_of_ne h (mbotPmul x y) z)
    (fun {m n} x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        have h1 : ((-1 : ℚ) ^ ((1 + 1) * (1 + 1))) = 1 := by norm_num
        rw [h1, one_smul]
        let x' : ℚ := x; let y' : ℚ := y
        exact Prod.ext (mul_comm x' y') rfl
      · have h' : ¬ (n = 1 ∧ m = 1) := by omega
        rw [mbotPmul_zero_of_ne h, mbotPmul_zero_of_ne h', degCast_zero, smul_zero])
    (fun {n} _ => by
      match n with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl)
    (fun {m n} x y => by
      have h1 : mbotPdiff (m + n + 1) (mbotPmul x y) = 0 := by
        by_cases h : m = 1 ∧ n = 1
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rw [mbotPmul_zero_of_ne h, map_zero]
      have h2 : mbotPmul (mbotPdiff m x) y = 0 := by
        by_cases hm : m = 0
        · subst hm; change mbotPmul (0 : mbotPos 1) y = 0
          by_cases hn : n = 1
          · subst hn; let y' : ℚ := y; exact Prod.ext (zero_mul y') rfl
          · exact mbotPmul_zero_of_ne (fun h => hn h.2) _ _
        · exact mbotPmul_zero_of_ne (fun h => hm (Nat.succ.inj h.1)) _ _
      have h3 : mbotPmul x (mbotPdiff n y) = 0 := by
        by_cases hn : n = 0
        · subst hn; change mbotPmul x (0 : mbotPos 1) = 0
          by_cases hm : m = 1
          · subst hm; let x' : ℚ := x; exact Prod.ext (mul_zero x') rfl
          · exact mbotPmul_zero_of_ne (fun h => hm h.1) _ _
        · exact mbotPmul_zero_of_ne (fun h => hn (Nat.succ.inj h.2)) _ _
      rw [h1, h2, h3, degCast_zero, smul_zero, add_zero])

theorem cdga_hom_ext {A B : RatCDGA} {f g : A ⟶ B}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  have hf : f.toFun = g.toFun := funext fun n => LinearMap.ext (h n)
  exact RatCDGAHom.rec (fun _ _ _ _ =>
    RatCDGAHom.rec (fun _ _ _ _ he => by subst he; rfl) g) f hf

def mbotAug : mbotCDGA ⟶ trivCDGA := mkConnHom (fun _ => 0) (fun _ _ => rfl) (fun _ => rfl)
def nbotAug : nbotCDGA ⟶ trivCDGA := mkConnHom (fun _ => 0) (fun _ _ => rfl) (fun _ => rfl)
def qmToTriv : qmCDGA ⟶ trivCDGA := mkConnHom (fun _ => 0) (fun _ _ => rfl) (fun _ => rfl)

def signedSwap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := Prod.ext rfl (mul_neg r p.2).symm

def mbotTauPos : (n : ℕ) → mbotPos n →ₗ[ℚ] mbotPos n
  | 1 => -LinearMap.id
  | 2 => signedSwap
  | 3 => signedSwap
  | 0 => 0
  | _ + 4 => 0

def mbotTau : mbotCDGA ⟶ mbotCDGA :=
  mkConnHom mbotTauPos
    (fun {m n} x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩
        let x' : ℚ := x; let y' : ℚ := y
        exact Prod.ext (neg_mul_neg x' y').symm neg_zero
      · simp [mbotPmul_zero_of_ne h])
    (fun {n} _ => by match n with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl)

def nbotTauPos : (n : ℕ) → nbotPos n →ₗ[ℚ] nbotPos n
  | 1 => -LinearMap.id
  | 0 => 0
  | _ + 2 => 0

def nbotTau : nbotCDGA ⟶ nbotCDGA :=
  mkConnHom nbotTauPos (fun _ _ => map_zero _) (fun _ => map_zero _)

def betaBotPos : (n : ℕ) → mbotPos n →ₗ[ℚ] nbotPos n
  | 1 => LinearMap.id
  | 0 => 0
  | _ + 2 => 0

def betaBot : mbotCDGA ⟶ nbotCDGA :=
  mkConnHom betaBotPos
    (fun {m n} x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩; rfl
      · simp [mbotPmul_zero_of_ne h])
    (fun {n} _ => by match n with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl)

def mbotToQMPos : (n : ℕ) → mbotPos n →ₗ[ℚ] qmPos n
  | 2 => LinearMap.fst ℚ ℚ ℚ
  | 0 => 0
  | 1 => 0
  | _ + 3 => 0

def mbotToQM : mbotCDGA ⟶ qmCDGA :=
  mkConnHom mbotToQMPos
    (fun {m n} x y => by
      by_cases h : m = 1 ∧ n = 1
      · rcases h with ⟨rfl, rfl⟩; rfl
      · simp [mbotPmul_zero_of_ne h])
    (fun {n} _ => by match n with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl)

theorem mbotTau_sq : mbotTau ≫ mbotTau = 𝟙 mbotCDGA := by
  apply cdga_hom_ext; intro n x
  match n with
  | 0 => rfl
  | 1 => exact PUnit.ext _ _
  | 2 => exact neg_neg (x : ℚ)
  | 3 => exact Prod.ext rfl (neg_neg (x : ℚ × ℚ).2)
  | 4 => exact Prod.ext rfl (neg_neg (x : ℚ × ℚ).2)
  | _ + 5 => exact PUnit.ext _ _

theorem nbotTau_sq : nbotTau ≫ nbotTau = 𝟙 nbotCDGA := by
  apply cdga_hom_ext; intro n x
  match n with
  | 0 => rfl | 1 => exact PUnit.ext _ _ | 2 => exact neg_neg (x : ℚ) | _ + 3 => exact PUnit.ext _ _

theorem mbotTau_aug : mbotTau ≫ mbotAug = mbotAug := by
  apply cdga_hom_ext; intro n _; cases n <;> rfl

theorem nbotTau_aug : nbotTau ≫ nbotAug = nbotAug := by
  apply cdga_hom_ext; intro n _; cases n <;> rfl

theorem mbotTau_toQM : mbotTau ≫ mbotToQM = mbotToQM := by
  apply cdga_hom_ext; intro n _
  match n with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl

theorem mbotTau_beta : mbotTau ≫ betaBot = betaBot ≫ nbotTau := by
  apply cdga_hom_ext; intro n _
  match n with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl

noncomputable def Mdiag : OrbitCDGA G2 :=
  mkOrbitDiagram mbotCDGA trivCDGA mbotTau mbotAug mbotTau_sq mbotTau_aug

noncomputable def Ndiag : OrbitCDGA G2 :=
  mkOrbitDiagram nbotCDGA trivCDGA nbotTau nbotAug nbotTau_sq nbotTau_aug

noncomputable def betaDiag : Mdiag ⟶ Ndiag :=
  mkOrbitNatTrans betaBot (𝟙 trivCDGA) mbotTau_beta
    (by apply cdga_hom_ext; intro n _; cases n <;> rfl)

noncomputable def LMdiag : OrbitCDGA G2 :=
  mkOrbitDiagram mbotCDGA qmCDGA mbotTau mbotToQM mbotTau_sq mbotTau_toQM

noncomputable def LbetaDiag : LMdiag ⟶ Ndiag :=
  mkOrbitNatTrans betaBot qmToTriv mbotTau_beta
    (by apply cdga_hom_ext; intro n _; cases n <;> rfl)

-- Verification that betaDiag is a Scull acyclic fibration and qmToTriv fails on H^3

theorem cohomologyMap_id (A : RatCDGA) (n : ℕ) : cohomologyMap (𝟙 A) n = LinearMap.id := by
  ext ⟨_, _⟩; rfl

theorem cohomologyMap_comp {A B C : RatCDGA} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    cohomologyMap (f ≫ g) n = (cohomologyMap g n).comp (cohomologyMap f n) := by
  ext ⟨_, _⟩; rfl

theorem cohomologyMap_bijective_of_eqToHom {A B : RatCDGA} (h : A = B) (n : ℕ) :
    Function.Bijective (cohomologyMap (eqToHom h) n) := by
  subst h; rw [eqToHom_refl, cohomologyMap_id]; exact Function.bijective_id

theorem bijective_of_subsingletons {α β : Type} (hα : Subsingleton α) (hβ : Subsingleton β)
    (a₀ : α) (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ => hα.elim _ _, fun b => ⟨a₀, hβ.elim _ b⟩⟩

theorem coh_subsingleton (A : RatCDGA) (n : ℕ)
    (hZ : ∀ x y : cocycles A n, x = y) : Subsingleton (Cohomology A n) :=
  ⟨fun a b => Quotient.inductionOn₂' a b (fun x y => congrArg Submodule.Quotient.mk (hZ x y))⟩

theorem betaBot_quasiIso (n : ℕ) : Function.Bijective (cohomologyMap betaBot n) := by
  match n with
  | 0 =>
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn' with | h za =>
      induction b using Quotient.inductionOn' with | h zb =>
      have hsub := (Submodule.Quotient.eq _).mp hab
      have h0 : (za.1 : ℚ) - zb.1 = 0 := (Submodule.mem_bot (R := ℚ)).mp hsub
      exact (Submodule.Quotient.eq _).mpr ((Submodule.mem_bot (R := ℚ)).mpr h0)
    · intro b
      induction b using Quotient.inductionOn' with | h zb =>
      exact ⟨Submodule.Quotient.mk ⟨zb.1, rfl⟩, rfl⟩
  | 2 =>
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn' with | h za =>
      induction b using Quotient.inductionOn' with | h zb =>
      obtain ⟨_, hu⟩ := (Submodule.Quotient.eq _).mp hab
      exact (Submodule.Quotient.eq _).mpr ⟨PUnit.unit, hu⟩
    · intro b
      induction b using Quotient.inductionOn' with | h zb =>
      exact ⟨Submodule.Quotient.mk ⟨zb.1, rfl⟩, rfl⟩
  | 3 =>
    exact bijective_of_subsingletons
      (coh_subsingleton mbotCDGA 3 fun a b => Subtype.ext (a.2.trans b.2.symm))
      (coh_subsingleton nbotCDGA 3 fun a b => Subtype.ext (PUnit.ext a.1 b.1)) 0 _
  | 4 =>
    refine bijective_of_subsingletons ⟨fun a b => ?_⟩
      (coh_subsingleton nbotCDGA 4 fun a b => Subtype.ext (PUnit.ext a.1 b.1)) 0 _
    induction a using Quotient.inductionOn' with | h za =>
    induction b using Quotient.inductionOn' with | h zb =>
    exact (Submodule.Quotient.eq _).mpr ⟨za.1 - zb.1, rfl⟩
  | 1 =>
    exact bijective_of_subsingletons
      (coh_subsingleton mbotCDGA 1 fun a b => Subtype.ext (PUnit.ext a.1 b.1))
      (coh_subsingleton nbotCDGA 1 fun a b => Subtype.ext (PUnit.ext a.1 b.1)) 0 _
  | m + 5 =>
    exact bijective_of_subsingletons
      (coh_subsingleton mbotCDGA (m + 5) fun a b => Subtype.ext (PUnit.ext a.1 b.1))
      (coh_subsingleton nbotCDGA (m + 5) fun a b => Subtype.ext (PUnit.ext a.1 b.1)) 0 _

theorem coh_bij_comp3 {A B C D : RatCDGA} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {n : ℕ}
    (hf : Function.Bijective (cohomologyMap f n))
    (hg : Function.Bijective (cohomologyMap g n))
    (hh : Function.Bijective (cohomologyMap h n)) :
    Function.Bijective (cohomologyMap (f ≫ g ≫ h) n) := by
  rw [cohomologyMap_comp, cohomologyMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact hh.comp (hg.comp hf)

theorem betaDiag_weakEquiv : ScullWeakEquiv G2 betaDiag := by
  intro H n
  rcases orbit_eq_bot_or_top H with rfl | rfl
  · have hM : Mdiag.obj oBot = mbotCDGA := orbObj_bot _ _
    have hN : Ndiag.obj oBot = nbotCDGA := orbObj_bot _ _
    have hb : betaDiag.app oBot = eqToHom hM ≫ betaBot ≫ eqToHom hN.symm :=
      mkOrbitNatTrans_app_bot _ _ _ _
    rw [hb]
    exact coh_bij_comp3 (cohomologyMap_bijective_of_eqToHom hM n) (betaBot_quasiIso n)
      (cohomologyMap_bijective_of_eqToHom hN.symm n)
  · have hM : Mdiag.obj oTop = trivCDGA := orbObj_top _ _
    have hN : Ndiag.obj oTop = trivCDGA := orbObj_top _ _
    have ht : betaDiag.app oTop = eqToHom hM ≫ 𝟙 trivCDGA ≫ eqToHom hN.symm :=
      mkOrbitNatTrans_app_top _ _ _ _
    rw [ht, Category.id_comp, eqToHom_trans]
    exact cohomologyMap_bijective_of_eqToHom _ n

theorem eqToHom_toFun_bij {A B : RatCDGA} (h : A = B) (n : ℕ) :
    Function.Bijective ((eqToHom h).toFun n) := by
  subst h; exact Function.bijective_id

theorem betaBot_surj (n : ℕ) : Function.Surjective (betaBot.toFun n) := by
  match n with
  | 0 => exact Function.surjective_id
  | 1 => exact fun y => ⟨PUnit.unit, PUnit.ext _ y⟩
  | 2 => exact Function.surjective_id
  | _ + 3 => exact fun y => ⟨0, PUnit.ext _ y⟩

theorem betaDiag_fibration : ScullFibration G2 betaDiag := by
  have hMbot : Mdiag.obj oBot = mbotCDGA := orbObj_bot _ _
  have hNbot : Ndiag.obj oBot = nbotCDGA := orbObj_bot _ _
  have hMtop : Mdiag.obj oTop = trivCDGA := orbObj_top _ _
  have hNtop : Ndiag.obj oTop = trivCDGA := orbObj_top _ _
  have hAppBot : betaDiag.app oBot = eqToHom hMbot ≫ betaBot ≫ eqToHom hNbot.symm :=
    mkOrbitNatTrans_app_bot _ _ _ _
  have hAppTop : betaDiag.app oTop = eqToHom hMtop ≫ 𝟙 trivCDGA ≫ eqToHom hNtop.symm :=
    mkOrbitNatTrans_app_top _ _ _ _
  constructor
  · intro H n
    rcases orbit_eq_bot_or_top H with rfl | rfl
    · rw [hAppBot]
      exact (eqToHom_toFun_bij _ n).2.comp ((betaBot_surj n).comp (eqToHom_toFun_bij _ n).2)
    · rw [hAppTop, Category.id_comp, eqToHom_trans]
      exact (eqToHom_toFun_bij _ n).2
  · intro n
    have hTopSub : ∀ k, Subsingleton ((kernelDiagram betaDiag k).obj oTop) := fun k =>
      ⟨fun a b => Subtype.ext <| by
        have hbij : Function.Bijective ((betaDiag.app oTop).toFun k) := by
          rw [hAppTop, Category.id_comp, eqToHom_trans]; exact eqToHom_toFun_bij _ k
        exact hbij.1 (a.2.trans b.2.symm)⟩
    have hBotSubInj : ∀ k, Function.Injective (betaBot.toFun k) →
        Subsingleton ((kernelDiagram betaDiag k).obj oBot) := fun k hinj =>
      ⟨fun a b => Subtype.ext <| by
        have hcomp : Function.Injective ((betaDiag.app oBot).toFun k) := by
          rw [hAppBot]
          exact (eqToHom_toFun_bij _ k).1.comp (hinj.comp (eqToHom_toFun_bij _ k).1)
        exact hcomp (a.2.trans b.2.symm)⟩
    have hSigned : ∀ (k : ℕ) (ek : mbotCDGA.deg k ≃ₗ[ℚ] ℚ × ℚ)
        (hzero : ∀ u : mbotCDGA.deg k, betaBot.toFun k u = 0)
        (hsw : ∀ u : mbotCDGA.deg k, ek (mbotTau.toFun k u) = ((ek u).1, -(ek u).2)),
        Injective (kernelDiagram betaDiag k) := by
      intro k ek hzero hsw
      let linIso : (Mdiag.obj oBot).deg k ≃ₗ[ℚ] mbotCDGA.deg k :=
        { toFun := (eqToHom hMbot).toFun k
          invFun := (eqToHom hMbot.symm).toFun k
          left_inv := fun u => by
            change ((eqToHom hMbot ≫ eqToHom hMbot.symm).toFun k) u = u
            rw [eqToHom_trans, eqToHom_refl]; rfl
          right_inv := fun u => by
            change ((eqToHom hMbot.symm ≫ eqToHom hMbot).toFun k) u = u
            rw [eqToHom_trans, eqToHom_refl]; rfl
          map_add' := map_add _
          map_smul' := map_smul _ }
      have hmem : ∀ u : (Mdiag.obj oBot).deg k,
          u ∈ LinearMap.ker ((betaDiag.app oBot).toFun k) := by
        intro u
        change ((betaDiag.app oBot).toFun k) u = 0
        rw [hAppBot]
        change (eqToHom hNbot.symm).toFun k (betaBot.toFun k ((eqToHom hMbot).toFun k u)) = 0
        rw [hzero, map_zero]
      let kerEquiv : ((kernelDiagram betaDiag k).obj oBot : Type) ≃ₗ[ℚ] ℚ × ℚ :=
        { toFun := fun x => ek (linIso x.1)
          invFun := fun p => ⟨linIso.symm (ek.symm p), hmem _⟩
          left_inv := fun x => Subtype.ext <|
            (congrArg linIso.symm (ek.left_inv (linIso x.1))).trans (linIso.left_inv x.1)
          right_inv := fun p => by
            dsimp; rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          map_add' := fun x y => by
            change ek (linIso (x.1 + y.1)) = ek (linIso x.1) + ek (linIso y.1)
            rw [map_add, map_add]
          map_smul' := fun q x => by
            change ek (linIso (q • x.1)) = q • ek (linIso x.1)
            rw [map_smul, map_smul] }
      refine injective_of_signed_pair (kernelDiagram betaDiag k) (hTopSub k) kerEquiv ?_
      intro v
      have hmt : Mdiag.map tauHom ≫ eqToHom hMbot = eqToHom hMbot ≫ mbotTau := by
        have h1 : Mdiag.map tauHom = eqToHom hMbot ≫ mbotTau ≫ eqToHom hMbot.symm :=
          orbMap_bot_tau _ _ _ _
        rw [h1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hsimp : linIso ((Mdiag.map tauHom).toFun k v.1) = mbotTau.toFun k (linIso v.1) :=
        congrArg (fun g : Mdiag.obj oBot ⟶ mbotCDGA => g.toFun k v.1) hmt
      change ek (linIso ((Mdiag.map tauHom).toFun k v.1)) =
        ((ek (linIso v.1)).1, -(ek (linIso v.1)).2)
      rw [hsimp]
      exact hsw (linIso v.1)
    match n with
    | 3 => exact hSigned 3 (LinearEquiv.refl ℚ (ℚ × ℚ)) (fun _ => rfl) (fun _ => rfl)
    | 4 => exact hSigned 4 (LinearEquiv.refl ℚ (ℚ × ℚ)) (fun _ => rfl) (fun _ => rfl)
    | 0 =>
      refine injective_of_all_subsingleton _ fun H => ?_
      rcases orbit_eq_bot_or_top H with rfl | rfl
      · exact hBotSubInj 0 Function.injective_id
      · exact hTopSub 0
    | 1 =>
      refine injective_of_all_subsingleton _ fun H => ?_
      rcases orbit_eq_bot_or_top H with rfl | rfl
      · exact hBotSubInj 1 (fun a b _ => PUnit.ext a b)
      · exact hTopSub 1
    | 2 =>
      refine injective_of_all_subsingleton _ fun H => ?_
      rcases orbit_eq_bot_or_top H with rfl | rfl
      · exact hBotSubInj 2 Function.injective_id
      · exact hTopSub 2
    | m + 5 =>
      refine injective_of_all_subsingleton _ fun H => ?_
      rcases orbit_eq_bot_or_top H with rfl | rfl
      · exact hBotSubInj (m + 5) (fun a b _ => PUnit.ext a b)
      · exact hTopSub (m + 5)

theorem qmToTriv_not_quasiIso_deg3 : ¬ Function.Bijective (cohomologyMap qmToTriv 3) := by
  intro hbij
  let c1 : Cohomology qmCDGA 3 := Submodule.Quotient.mk ⟨(1 : ℚ), rfl⟩
  let c0 : Cohomology qmCDGA 3 := Submodule.Quotient.mk ⟨(0 : ℚ), rfl⟩
  have hsub : Subsingleton (Cohomology trivCDGA 3) :=
    coh_subsingleton trivCDGA 3 fun a b => Subtype.ext (PUnit.ext a.1 b.1)
  have heq : c1 = c0 := hbij.1 (hsub.elim _ _)
  obtain ⟨_, hu⟩ := (Submodule.Quotient.eq _).mp heq
  have h01 : (0 : ℚ) = (1 : ℚ) - 0 := hu
  exact zero_ne_one (h01.trans (sub_zero 1))

-- Free antipodal G2-action on S^1 and coinvariant computation of p_! (p^* β)

def AntipodalCircle : Type := { p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1 }

instance instTopAntipodalCircle : TopologicalSpace AntipodalCircle :=
  instTopologicalSpaceSubtype

def antipode (p : AntipodalCircle) : AntipodalCircle :=
  ⟨(-p.1.1, -p.1.2), by have h := p.2; dsimp; linarith⟩

theorem antipode_antipode (p : AntipodalCircle) : antipode (antipode p) = p :=
  Subtype.ext (Prod.ext (neg_neg p.1.1) (neg_neg p.1.2))

instance instMulActionG2Circle : MulAction G2 AntipodalCircle where
  smul g p := if g = 1 then p else antipode p
  one_smul _ := if_pos rfl
  mul_smul a b p := by
    change (if a * b = 1 then p else antipode p) =
      if a = 1 then (if b = 1 then p else antipode p)
      else antipode (if b = 1 then p else antipode p)
    rcases g2_eq_one_or_g1 a with rfl | rfl <;>
      rcases g2_eq_one_or_g1 b with rfl | rfl
    · simp
    · simp [g1_ne_one]
    · simp [g1_ne_one]
    · simp [g1_ne_one, g1_mul_g1, antipode_antipode]

instance instContinuousConstSMulG2Circle : ContinuousConstSMul G2 AntipodalCircle where
  continuous_const_smul g := by
    rcases g2_eq_one_or_g1 g with rfl | rfl
    · have h : (fun p : AntipodalCircle => (1 : G2) • p) = id := funext (one_smul G2)
      rw [h]; exact continuous_id
    · have h : (fun p : AntipodalCircle => g1 • p) = antipode := funext fun _ => if_neg g1_ne_one
      rw [h]
      exact Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).neg.prodMk
          (continuous_snd.comp continuous_subtype_val).neg) _

theorem circle_fixed_top_empty (x : FixedSubspace G2 AntipodalCircle ⊤) : False := by
  have hx : g1 • x.1 = x.1 := x.2 ⟨g1, Subgroup.mem_top g1⟩
  rw [show g1 • x.1 = antipode x.1 from if_neg g1_ne_one] at hx
  have h1 : -x.1.1.1 = x.1.1.1 := congrArg (fun p : AntipodalCircle => p.1.1) hx
  have h2 : -x.1.1.2 = x.1.1.2 := congrArg (fun p : AntipodalCircle => p.1.2) hx
  nlinarith [x.1.2]

def circleBasePt : FixedSubspace G2 AntipodalCircle ⊥ :=
  ⟨⟨(1, 0), by norm_num⟩, fun h => by
    rw [show (h : G2) = 1 from Subgroup.mem_bot.mp h.2]; exact one_smul G2 _⟩

theorem circle_path_from_base (x : FixedSubspace G2 AntipodalCircle ⊥) :
    Nonempty (Path circleBasePt x) := by
  let z : ℂ := ⟨x.1.1.1, x.1.1.2⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hsq : x.1.1.1 * x.1.1.1 + x.1.1.2 * x.1.1.2 = 1 := by nlinarith [x.1.2]
    rw [hsq, Real.sqrt_one]
  have hzne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  let θ : ℝ := Complex.arg z
  have hcos : Real.cos θ = x.1.1.1 := by rw [Complex.cos_arg hzne, hnorm, div_one]
  have hsin : Real.sin θ = x.1.1.2 := by rw [Complex.sin_arg, hnorm, div_one]
  refine ⟨{
    toFun := fun t =>
      ⟨⟨(Real.cos ((t : ℝ) * θ), Real.sin ((t : ℝ) * θ)),
        Real.cos_sq_add_sin_sq ((t : ℝ) * θ)⟩,
        fun h => by rw [show (h : G2) = 1 from Subgroup.mem_bot.mp h.2]; exact one_smul G2 _⟩
    continuous_toFun :=
      Continuous.subtype_mk (Continuous.subtype_mk
        ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).prodMk
          (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))) _) _
    source' := Subtype.ext (Subtype.ext (Prod.ext
      (by dsimp [circleBasePt]; rw [zero_mul, Real.cos_zero])
      (by dsimp [circleBasePt]; rw [zero_mul, Real.sin_zero])))
    target' := Subtype.ext (Subtype.ext (Prod.ext
      (by dsimp; rw [one_mul, hcos])
      (by dsimp; rw [one_mul, hsin]))) }⟩

theorem circle_fund_obj_bot (u : FundamentalCategory G2 AntipodalCircle) :
    u.base = Opposite.op oBot := by
  rcases u with ⟨⟨H⟩, pt⟩
  rcases orbit_eq_bot_or_top H with rfl | rfl
  · rfl
  · exact False.elim (circle_fixed_top_empty pt.as)

def fundBase : FundamentalCategory G2 AntipodalCircle :=
  ⟨Opposite.op oBot, FundamentalGroupoid.mk circleBasePt⟩

noncomputable def pullbackHomEquiv (P Z : OrbitCDGA G2) :
    ((pullbackAlongFundamental G2 AntipodalCircle).obj P ⟶
      (pullbackAlongFundamental G2 AntipodalCircle).obj Z) ≃
    { ψ : P.obj oBot ⟶ Z.obj oBot // P.map tauHom ≫ ψ = ψ ≫ Z.map tauHom } where
  toFun α :=
    ⟨α.app (Opposite.op fundBase), by
      let p0 : Path (orbitFixedMap tauHom circleBasePt) circleBasePt :=
        (circle_path_from_base (orbitFixedMap tauHom circleBasePt)).some.symm
      let mTau : fundBase ⟶ fundBase :=
        ⟨Opposite.op tauHom, (Path.Homotopic.Quotient.mk p0 :
          FundamentalGroupoid.mk (orbitFixedMap tauHom circleBasePt) ⟶
            FundamentalGroupoid.mk circleBasePt)⟩
      exact α.naturality (Opposite.op mTau)⟩
  invFun ψ :=
    { app := fun u =>
        eqToHom (congrArg P.obj (congrArg Opposite.unop (circle_fund_obj_bot u.unop))) ≫
          ψ.1 ≫
          eqToHom (congrArg Z.obj (congrArg Opposite.unop (circle_fund_obj_bot u.unop)).symm)
      naturality := fun {u v} f => by
        have hu : u.unop.base = Opposite.op oBot := circle_fund_obj_bot u.unop
        have hv : v.unop.base = Opposite.op oBot := circle_fund_obj_bot v.unop
        have hub : u.unop.base.unop = oBot := congrArg Opposite.unop hu
        have hvb : v.unop.base.unop = oBot := congrArg Opposite.unop hv
        let φ : oBot ⟶ oBot := eqToHom hub.symm ≫ f.unop.base.unop ≫ eqToHom hvb
        have hφ : f.unop.base.unop = eqToHom hub ≫ φ ≫ eqToHom hvb.symm := by simp [φ]
        change P.map f.unop.base.unop ≫ eqToHom (congrArg P.obj hvb) ≫ ψ.1 ≫
            eqToHom (congrArg Z.obj hvb.symm) =
          (eqToHom (congrArg P.obj hub) ≫ ψ.1 ≫ eqToHom (congrArg Z.obj hub.symm)) ≫
            Z.map f.unop.base.unop
        rw [hφ, P.map_comp, P.map_comp, Z.map_comp, Z.map_comp, eqToHom_map, eqToHom_map,
          eqToHom_map, eqToHom_map]
        rcases bot_end_dichotomy φ with h | h
        · rw [h, P.map_id, Z.map_id]; simp
        · rw [h]; simp [reassoc_of% ψ.2] }
  left_inv α := by
    apply NatTrans.ext; funext u
    rcases u with ⟨⟨bu, xu⟩⟩
    have hu : bu = Opposite.op oBot := circle_fund_obj_bot ⟨bu, xu⟩
    subst hu
    change eqToHom rfl ≫ α.app (Opposite.op fundBase) ≫ eqToHom rfl = _
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    let p : Path (orbitFixedMap (𝟙 oBot) circleBasePt) xu.as :=
      ((circle_path_from_base xu.as).some).cast
        (Subtype.ext (one_smul G2 circleBasePt.1)).symm rfl
    let mId : fundBase ⟶ ⟨Opposite.op oBot, xu⟩ :=
      ⟨𝟙 (Opposite.op oBot), (Path.Homotopic.Quotient.mk p :
        FundamentalGroupoid.mk (orbitFixedMap (𝟙 oBot) circleBasePt) ⟶ xu)⟩
    have hnat : P.map (𝟙 oBot) ≫ α.app (Opposite.op fundBase) =
        α.app (Opposite.op ⟨Opposite.op oBot, xu⟩) ≫ Z.map (𝟙 oBot) :=
      α.naturality (Opposite.op mId)
    exact (Category.id_comp (α.app (Opposite.op fundBase))).symm.trans
      (((congrArg (· ≫ α.app (Opposite.op fundBase)) (P.map_id oBot).symm).trans hnat).trans
        ((congrArg (α.app (Opposite.op ⟨Opposite.op oBot, xu⟩) ≫ ·) (Z.map_id oBot)).trans
          (Category.comp_id _)))
  right_inv ψ := Subtype.ext (by change eqToHom rfl ≫ ψ.1 ≫ eqToHom rfl = ψ.1; simp)

theorem cdga_mul_zero_left (A : RatCDGA) {m n : ℕ} (y : A.deg n) :
    A.mul (0 : A.deg m) y = 0 := by
  have h := A.smul_mul 0 (0 : A.deg m) y
  rwa [zero_smul, zero_smul] at h

theorem cdga_mul_zero_right (A : RatCDGA) {m n : ℕ} (x : A.deg m) :
    A.mul x (0 : A.deg n) = 0 := by
  have h := A.mul_smul 0 x (0 : A.deg n)
  rwa [zero_smul, zero_smul] at h

theorem degCast_symm_apply {E : ℕ → Type} {m n : ℕ} (h : m = n) (x : E m) :
    degCast h.symm (degCast h x) = x := by
  subst h; rfl

theorem cdga_one_mul_eq (A : RatCDGA) {n : ℕ} (x : A.deg n) :
    A.mul A.one x = degCast (Nat.zero_add n).symm x :=
  (degCast_symm_apply (Nat.zero_add n) (A.mul A.one x)).symm.trans
    (congrArg (degCast (Nat.zero_add n).symm) (A.one_mul x))

theorem cdga_mul_one_eq (A : RatCDGA) {n : ℕ} (x : A.deg n) :
    A.mul x A.one = x := A.mul_one x

theorem cdga_diff_one_zero (A : RatCDGA) : A.diff 0 A.one = 0 := by
  have hl := A.leibniz A.one A.one
  have ho : A.mul A.one A.one = A.one := A.mul_one A.one
  have hr : degCast (Nat.succ_add 0 0) (A.mul (A.diff 0 A.one) A.one) = A.diff 0 A.one :=
    A.mul_one _
  have hl2 : A.mul A.one (A.diff 0 A.one) = degCast (Nat.zero_add 1).symm (A.diff 0 A.one) :=
    cdga_one_mul_eq A _
  have hc1 : degCast (Nat.zero_add 1).symm (A.diff 0 A.one) = A.diff 0 A.one := rfl
  rw [ho, hr, pow_zero, one_smul, hl2, hc1] at hl
  have hsub := congrArg (· - A.diff 0 A.one) hl.symm
  dsimp at hsub
  rwa [add_sub_cancel_right, sub_self] at hsub

theorem odd_deg3_sq_zero (A : RatCDGA) (z : A.deg 3) : A.mul z z = 0 := by
  have h := A.mul_comm_graded z z
  have hpow : ((-1 : ℚ) ^ (3 * 3)) = -1 := by norm_num
  rw [hpow, neg_one_smul] at h
  have hcast : degCast (Nat.add_comm 3 3) (A.mul z z) = A.mul z z := rfl
  rw [hcast] at h
  have h2 : (2 : ℚ) • A.mul z z = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem eq_zero_of_eq_neg {V : Type} [AddCommGroup V] [Module ℚ V] {v : V} (h : v = -v) :
    v = 0 := by
  have h2 : (2 : ℚ) • v = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

def qmToFun (A : RatCDGA) (w : A.deg 3) : (n : ℕ) → qmCDGA.deg n →ₗ[ℚ] A.deg n
  | 0 => LinearMap.toSpanSingleton ℚ (A.deg 0) A.one
  | 3 => LinearMap.toSpanSingleton ℚ (A.deg 3) w
  | 1 => 0
  | 2 => 0
  | _ + 4 => 0

theorem qmToFun_eq_zero (A : RatCDGA) (w : A.deg 3) {n : ℕ} (h0 : n ≠ 0) (h3 : n ≠ 3)
    (x : qmCDGA.deg n) : qmToFun A w n x = 0 := by
  match n with
  | 0 => exact False.elim (h0 rfl)
  | 1 => rfl
  | 2 => rfl
  | 3 => exact False.elim (h3 rfl)
  | _ + 4 => rfl

def buildQmMap (A : RatCDGA) (w : A.deg 3) (hdw : A.diff 3 w = 0) : qmCDGA ⟶ A where
  toFun := qmToFun A w
  map_one := one_smul ℚ A.one
  map_mul {m n} x y := by
    by_cases hm0 : m = 0
    · subst hm0; let xq : ℚ := x
      by_cases hn0 : n = 0
      · subst hn0; let yq : ℚ := y
        change (xq * yq) • A.one = A.mul (xq • A.one) (yq • A.one)
        rw [A.smul_mul, A.mul_smul, cdga_mul_one_eq, mul_smul]
      · by_cases hn3 : n = 3
        · subst hn3; let yq : ℚ := y
          have h03 : (0 : ℕ) + 3 = 3 := rfl
          change (xq * yq) • w = A.mul (xq • A.one) (yq • w)
          have h1 : A.mul A.one w = w := A.one_mul w
          rw [A.smul_mul, A.mul_smul, h1, mul_smul]
        · rw [qmToFun_eq_zero A w (by omega) (by omega), qmToFun_eq_zero A w hn0 hn3,
            cdga_mul_zero_right]
    · by_cases hm3 : m = 3
      · subst hm3; let xq : ℚ := x
        by_cases hn0 : n = 0
        · subst hn0; let yq : ℚ := y
          change (yq * xq) • w = A.mul (xq • w) (yq • A.one)
          rw [A.smul_mul, A.mul_smul, cdga_mul_one_eq, smul_comm, mul_smul]
        · by_cases hn3 : n = 3
          · subst hn3; let yq : ℚ := y
            change (0 : A.deg 6) = A.mul (xq • w) (yq • w)
            rw [A.smul_mul, A.mul_smul, odd_deg3_sq_zero, smul_zero, smul_zero]
          · rw [qmToFun_eq_zero A w (by omega) (by omega), qmToFun_eq_zero A w hn0 hn3,
              cdga_mul_zero_right]
      · by_cases hsum3 : m + n = 3
        · have hm12 : m = 1 ∨ m = 2 := by omega
          rcases hm12 with rfl | rfl
          · have hn2 : n = 2 := by omega
            subst hn2
            rw [qmToFun_eq_zero A w (by omega : (1 : ℕ) ≠ 0) (by omega : (1 : ℕ) ≠ 3),
              cdga_mul_zero_left]
            exact (qmToFun A w 3).map_zero
          · have hn1 : n = 1 := by omega
            subst hn1
            rw [qmToFun_eq_zero A w (by omega : (2 : ℕ) ≠ 0) (by omega : (2 : ℕ) ≠ 3),
              cdga_mul_zero_left]
            exact (qmToFun A w 3).map_zero
        · rw [qmToFun_eq_zero A w (by omega) hsum3, qmToFun_eq_zero A w hm0 hm3,
            cdga_mul_zero_left]
  map_diff {n} x := by
    match n with
    | 0 =>
      let xq : ℚ := x
      change (0 : A.deg 1) = A.diff 0 (xq • A.one)
      rw [map_smul, cdga_diff_one_zero, smul_zero]
    | 1 => exact (map_zero _).symm
    | 2 => exact (map_zero (qmToFun A w 3)).trans (map_zero (A.diff 2)).symm
    | 3 =>
      let xq : ℚ := x
      change (0 : A.deg 4) = A.diff 3 (xq • w)
      rw [map_smul, hdw, smul_zero]
    | _ + 4 => exact (map_zero _).symm

def trivToFun (A : RatCDGA) : (n : ℕ) → trivCDGA.deg n →ₗ[ℚ] A.deg n
  | 0 => LinearMap.toSpanSingleton ℚ (A.deg 0) A.one
  | _ + 1 => 0

def buildTrivMap (A : RatCDGA) : trivCDGA ⟶ A where
  toFun := trivToFun A
  map_one := one_smul ℚ A.one
  map_mul {m n} x y := by
    cases m <;> cases n
    · let xq : ℚ := x; let yq : ℚ := y
      change (xq * yq) • A.one = A.mul (xq • A.one) (yq • A.one)
      rw [A.smul_mul, A.mul_smul, cdga_mul_one_eq, mul_smul]
    · have h0 : ∀ {k} (hk : k ≠ 0) (z : trivCDGA.deg k), trivToFun A k z = 0 := by
        intro k hk z; cases k with | zero => exact False.elim (hk rfl) | succ _ => rfl
      rw [h0 (by omega)]; exact (cdga_mul_zero_right A _).symm
    · exact (cdga_mul_zero_left A (trivToFun A 0 y)).symm
    · have h0 : ∀ {k} (hk : k ≠ 0) (z : trivCDGA.deg k), trivToFun A k z = 0 := by
        intro k hk z; cases k with | zero => exact False.elim (hk rfl) | succ _ => rfl
      rw [h0 (by omega)]; exact (cdga_mul_zero_left A _).symm
  map_diff {n} x := by
    cases n
    · let xq : ℚ := x
      change (0 : A.deg 1) = A.diff 0 (xq • A.one)
      rw [map_smul, cdga_diff_one_zero, smul_zero]
    · exact (map_zero _).symm

theorem mbot_factor_qm {A : RatCDGA} (f : mbotCDGA ⟶ A) (hinv : mbotTau ≫ f = f) :
    ∃ hdw : A.diff 3 (f.toFun 3 ((1 : ℚ), (0 : ℚ))) = 0,
      mbotToQM ≫ buildQmMap A (f.toFun 3 ((1 : ℚ), (0 : ℚ))) hdw = f := by
  have hneg : ∀ (k : ℕ) (v : mbotCDGA.deg k), mbotTau.toFun k v = -v → f.toFun k v = 0 := by
    intro k v hv
    apply eq_zero_of_eq_neg
    have h := congrArg (fun g : mbotCDGA ⟶ A => g.toFun k v) hinv.symm
    change f.toFun k v = f.toFun k (mbotTau.toFun k v) at h
    rwa [hv, map_neg] at h
  have hx0 : f.toFun 2 (1 : ℚ) = 0 := hneg 2 (1 : ℚ) rfl
  have hc10 : f.toFun 4 ((1 : ℚ), (0 : ℚ)) = 0 := by
    have hm := f.map_mul (m := 2) (n := 2) (1 : ℚ) (1 : ℚ)
    change f.toFun 4 ((1 : ℚ) * 1, (0 : ℚ)) =
      A.mul (f.toFun 2 (1 : ℚ)) (f.toFun 2 (1 : ℚ)) at hm
    rw [one_mul, hx0, cdga_mul_zero_left] at hm
    exact hm
  have hdw : A.diff 3 (f.toFun 3 ((1 : ℚ), (0 : ℚ))) = 0 :=
    (f.map_diff (n := 3) ((1 : ℚ), (0 : ℚ))).symm.trans hc10
  refine ⟨hdw, cdga_hom_ext fun n x => ?_⟩
  match n with
  | 0 =>
    let xq : ℚ := x
    have hx1 : (x : mbotCDGA.deg 0) = xq • mbotCDGA.one := (mul_one xq).symm
    change xq • A.one = f.toFun 0 x
    rw [hx1, map_smul, f.map_one]
  | 1 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
  | 2 => exact (hneg 2 x rfl).symm
  | 3 =>
    have hsp : x = (x.1 : ℚ) • (((1 : ℚ), (0 : ℚ)) : mbotCDGA.deg 3) +
        (((0 : ℚ), x.2) : mbotCDGA.deg 3) :=
      Prod.ext ((add_zero (x.1 * 1)).trans (mul_one x.1)).symm
        ((zero_add x.2).symm.trans (congrArg (· + x.2) (mul_zero x.1).symm))
    have hw2 : f.toFun 3 (((0 : ℚ), x.2) : mbotCDGA.deg 3) = 0 :=
      hneg 3 ((0 : ℚ), x.2) (Prod.ext neg_zero.symm rfl)
    refine Eq.symm ((congrArg (f.toFun 3) hsp).trans ?_)
    exact ((f.toFun 3).map_add _ _).trans
      ((congrArg₂ (· + ·) ((f.toFun 3).map_smul x.1 _) hw2).trans (add_zero _))
  | 4 =>
    have hsp : x = (x.1 : ℚ) • (((1 : ℚ), (0 : ℚ)) : mbotCDGA.deg 4) +
        (((0 : ℚ), x.2) : mbotCDGA.deg 4) :=
      Prod.ext ((add_zero (x.1 * 1)).trans (mul_one x.1)).symm
        ((zero_add x.2).symm.trans (congrArg (· + x.2) (mul_zero x.1).symm))
    have hc2 : f.toFun 4 (((0 : ℚ), x.2) : mbotCDGA.deg 4) = 0 :=
      hneg 4 ((0 : ℚ), x.2) (Prod.ext neg_zero.symm rfl)
    refine Eq.symm ((congrArg (f.toFun 4) hsp).trans ?_)
    exact ((f.toFun 4).map_add _ _).trans ((congrArg₂ (· + ·)
      (((f.toFun 4).map_smul x.1 _).trans ((congrArg (x.1 • ·) hc10).trans (smul_zero x.1)))
      hc2).trans (add_zero _))
  | _ + 5 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]

theorem eqToHom_inv_comp_self {C : Type 1} [Category C] {X Y Z : C} (h : X = Y) (u : Y ⟶ Z) :
    eqToHom h.symm ≫ eqToHom h ≫ u = u := by
  subst h; simp

noncomputable def lmHomEquiv (Z : OrbitCDGA G2) :
    (LMdiag ⟶ Z) ≃ { ψ : mbotCDGA ⟶ Z.obj oBot // mbotTau ≫ ψ = ψ ≫ Z.map tauHom } where
  toFun η :=
    ⟨eqToHom (orbObj_bot mbotCDGA qmCDGA).symm ≫ η.app oBot, by
      have hLM : LMdiag.obj oBot = mbotCDGA := orbObj_bot mbotCDGA qmCDGA
      have hmt : LMdiag.map tauHom = eqToHom hLM ≫ mbotTau ≫ eqToHom hLM.symm :=
        orbMap_bot_tau _ _ _ _
      calc mbotTau ≫ eqToHom hLM.symm ≫ η.app oBot
          = eqToHom hLM.symm ≫ (eqToHom hLM ≫ mbotTau ≫ eqToHom hLM.symm) ≫ η.app oBot := by simp
        _ = eqToHom hLM.symm ≫ LMdiag.map tauHom ≫ η.app oBot := by rw [← hmt]
        _ = (eqToHom hLM.symm ≫ η.app oBot) ≫ Z.map tauHom := by rw [η.naturality, Category.assoc]⟩
  invFun ψ :=
    have hinv : mbotTau ≫ (ψ.1 ≫ Z.map rhoHom) = ψ.1 ≫ Z.map rhoHom := by
      rw [← Category.assoc, ψ.2, Category.assoc, ← Z.map_comp, tauHom_comp_rhoHom]
    let hf := mbot_factor_qm (ψ.1 ≫ Z.map rhoHom) hinv
    mkOrbitHomTo Z ψ.1 (buildQmMap (Z.obj oTop) _ hf.choose) ψ.2 hf.choose_spec
  left_inv η := by
    apply NatTrans.ext; funext H
    have hLMb : LMdiag.obj oBot = mbotCDGA := orbObj_bot mbotCDGA qmCDGA
    have hLMt : LMdiag.obj oTop = qmCDGA := orbObj_top mbotCDGA qmCDGA
    rcases orbit_eq_bot_or_top H with rfl | rfl
    · refine (mkOrbitHomTo_app_bot Z _ _ _ _).trans ?_
      change eqToHom hLMb ≫ eqToHom hLMb.symm ≫ η.app oBot = η.app oBot
      simp
    · apply (cancel_epi (eqToHom hLMt.symm)).mp
      refine (congrArg (eqToHom hLMt.symm ≫ ·) (mkOrbitHomTo_app_top Z _ _ _ _)).trans
        ((eqToHom_inv_comp_self (orbObj_top mbotCDGA qmCDGA) _).trans ?_)
      have hmr : LMdiag.map rhoHom = eqToHom hLMb ≫ mbotToQM ≫ eqToHom hLMt.symm :=
        orbMap_bot_top _ _ _ _ rhoHom
      have hrel : mbotToQM ≫ eqToHom hLMt.symm ≫ η.app oTop =
          (eqToHom hLMb.symm ≫ η.app oBot) ≫ Z.map rhoHom := by
        calc mbotToQM ≫ eqToHom hLMt.symm ≫ η.app oTop
            = eqToHom hLMb.symm ≫ (eqToHom hLMb ≫ mbotToQM ≫ eqToHom hLMt.symm) ≫ η.app oTop := by
              simp
          _ = eqToHom hLMb.symm ≫ LMdiag.map rhoHom ≫ η.app oTop := by rw [← hmr]
          _ = (eqToHom hLMb.symm ≫ η.app oBot) ≫ Z.map rhoHom := by
              rw [η.naturality, Category.assoc]
      let g : qmCDGA ⟶ Z.obj oTop := eqToHom hLMt.symm ≫ η.app oTop
      apply cdga_hom_ext; intro n x
      match n with
      | 0 =>
        let xq : ℚ := x
        have hx1 : (x : qmCDGA.deg 0) = xq • qmCDGA.one := (mul_one xq).symm
        change xq • (Z.obj oTop).one = g.toFun 0 x
        rw [hx1, map_smul, g.map_one]
      | 3 =>
        let xq : ℚ := x
        have hg1 : ((eqToHom hLMb.symm ≫ η.app oBot) ≫ Z.map rhoHom).toFun 3 ((1 : ℚ), (0 : ℚ)) =
            g.toFun 3 ((1 : ℚ) : qmCDGA.deg 3) :=
          congrArg (fun k : mbotCDGA ⟶ Z.obj oTop => k.toFun 3 ((1 : ℚ), (0 : ℚ))) hrel.symm
        have hx1 : (x : qmCDGA.deg 3) = xq • ((1 : ℚ) : qmCDGA.deg 3) := (mul_one xq).symm
        change xq • ((eqToHom hLMb.symm ≫ η.app oBot) ≫ Z.map rhoHom).toFun 3 ((1 : ℚ), (0 : ℚ)) =
          g.toFun 3 x
        exact (congrArg (xq • ·) hg1).trans
          (((g.toFun 3).map_smul xq ((1 : ℚ) : qmCDGA.deg 3)).symm.trans
            (congrArg (g.toFun 3) hx1.symm))
      | 1 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
      | 2 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
      | _ + 4 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
  right_inv ψ := Subtype.ext <|
    (congrArg (eqToHom (orbObj_bot mbotCDGA qmCDGA).symm ≫ ·)
      (mkOrbitHomTo_app_bot Z _ _ _ _)).trans
      (eqToHom_inv_comp_self (orbObj_bot mbotCDGA qmCDGA) ψ.1)

noncomputable def lnHomEquiv (Z : OrbitCDGA G2) :
    (Ndiag ⟶ Z) ≃ { ψ : nbotCDGA ⟶ Z.obj oBot // nbotTau ≫ ψ = ψ ≫ Z.map tauHom } where
  toFun η :=
    ⟨eqToHom (orbObj_bot nbotCDGA trivCDGA).symm ≫ η.app oBot, by
      have hNb : Ndiag.obj oBot = nbotCDGA := orbObj_bot nbotCDGA trivCDGA
      have hmt : Ndiag.map tauHom = eqToHom hNb ≫ nbotTau ≫ eqToHom hNb.symm :=
        orbMap_bot_tau _ _ _ _
      calc nbotTau ≫ eqToHom hNb.symm ≫ η.app oBot
          = eqToHom hNb.symm ≫ (eqToHom hNb ≫ nbotTau ≫ eqToHom hNb.symm) ≫ η.app oBot := by simp
        _ = eqToHom hNb.symm ≫ Ndiag.map tauHom ≫ η.app oBot := by rw [← hmt]
        _ = (eqToHom hNb.symm ≫ η.app oBot) ≫ Z.map tauHom := by
            rw [η.naturality, Category.assoc]⟩
  invFun ψ :=
    mkOrbitHomTo Z ψ.1 (buildTrivMap (Z.obj oTop)) ψ.2 (by
      have hinv : nbotTau ≫ (ψ.1 ≫ Z.map rhoHom) = ψ.1 ≫ Z.map rhoHom := by
        rw [← Category.assoc, ψ.2, Category.assoc, ← Z.map_comp, tauHom_comp_rhoHom]
      apply cdga_hom_ext; intro n x
      match n with
      | 0 =>
        let xq : ℚ := x
        have hx1 : (x : nbotCDGA.deg 0) = xq • nbotCDGA.one := (mul_one xq).symm
        change xq • (Z.obj oTop).one = (ψ.1 ≫ Z.map rhoHom).toFun 0 x
        rw [hx1, map_smul, (ψ.1 ≫ Z.map rhoHom).map_one]
      | 2 =>
        symm; apply eq_zero_of_eq_neg
        have h := congrArg (fun k : nbotCDGA ⟶ Z.obj oTop => k.toFun 2 x) hinv.symm
        change (ψ.1 ≫ Z.map rhoHom).toFun 2 x = (ψ.1 ≫ Z.map rhoHom).toFun 2 (-x) at h
        rwa [map_neg] at h
      | 1 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
      | _ + 3 => rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero])
  left_inv η := by
    apply NatTrans.ext; funext H
    have hNb : Ndiag.obj oBot = nbotCDGA := orbObj_bot nbotCDGA trivCDGA
    have hNt : Ndiag.obj oTop = trivCDGA := orbObj_top nbotCDGA trivCDGA
    rcases orbit_eq_bot_or_top H with rfl | rfl
    · refine (mkOrbitHomTo_app_bot Z _ _ _ _).trans ?_
      change eqToHom hNb ≫ eqToHom hNb.symm ≫ η.app oBot = η.app oBot
      simp
    · apply (cancel_epi (eqToHom hNt.symm)).mp
      refine (congrArg (eqToHom hNt.symm ≫ ·) (mkOrbitHomTo_app_top Z _ _ _ _)).trans
        ((eqToHom_inv_comp_self (orbObj_top nbotCDGA trivCDGA) _).trans ?_)
      let g : trivCDGA ⟶ Z.obj oTop := eqToHom hNt.symm ≫ η.app oTop
      apply cdga_hom_ext; intro n x
      cases n
      · let xq : ℚ := x
        have hx1 : (x : trivCDGA.deg 0) = xq • trivCDGA.one := (mul_one xq).symm
        change xq • (Z.obj oTop).one = g.toFun 0 x
        rw [hx1, map_smul, g.map_one]
      · rw [show x = 0 from PUnit.ext x 0, map_zero, map_zero]
  right_inv ψ := Subtype.ext <|
    (congrArg (eqToHom (orbObj_bot nbotCDGA trivCDGA).symm ≫ ·)
      (mkOrbitHomTo_app_bot Z _ _ _ _)).trans
      (eqToHom_inv_comp_self (orbObj_bot nbotCDGA trivCDGA) ψ.1)

theorem iso_of_yoneda {C : Type 1} [LargeCategory C] {X Y : C}
    (e : ∀ Z : C, (X ⟶ Z) ≃ (Y ⟶ Z))
    (hnat : ∀ {Z W : C} (f : X ⟶ Z) (g : Z ⟶ W), e W (f ≫ g) = e Z f ≫ g) :
    ∃ iso : X ≅ Y, ∀ Z (f : X ⟶ Z), e Z f = iso.inv ≫ f := by
  let fwd : X ⟶ Y := (e Y).symm (𝟙 Y)
  let bwd : Y ⟶ X := e X (𝟙 X)
  have hnat_inv : ∀ {Z W : C} (f : Y ⟶ Z) (g : Z ⟶ W),
      (e W).symm (f ≫ g) = (e Z).symm f ≫ g := fun f g =>
    (e _).injective (by rw [Equiv.apply_symm_apply, hnat, Equiv.apply_symm_apply])
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun Z f => by dsimp [bwd]; rw [← hnat, Category.id_comp]⟩
  · dsimp [fwd]; rw [← hnat_inv, Category.id_comp]; exact (e X).symm_apply_apply (𝟙 X)
  · rw [← hnat, Category.id_comp]; exact (e Y).apply_symm_apply (𝟙 Y)

noncomputable def equivConjBot {X : RatCDGA} {t : X ⟶ X} {P Z : OrbitCDGA G2}
    (hP : P.obj oBot = X) (ht : P.map tauHom = eqToHom hP ≫ t ≫ eqToHom hP.symm) :
    { ψ : P.obj oBot ⟶ Z.obj oBot // P.map tauHom ≫ ψ = ψ ≫ Z.map tauHom } ≃
    { ψ : X ⟶ Z.obj oBot // t ≫ ψ = ψ ≫ Z.map tauHom } where
  toFun ψ := ⟨eqToHom hP.symm ≫ ψ.1, by
    calc t ≫ eqToHom hP.symm ≫ ψ.1
        = eqToHom hP.symm ≫ (eqToHom hP ≫ t ≫ eqToHom hP.symm) ≫ ψ.1 := by simp
      _ = eqToHom hP.symm ≫ P.map tauHom ≫ ψ.1 := by rw [← ht]
      _ = (eqToHom hP.symm ≫ ψ.1) ≫ Z.map tauHom := by rw [ψ.2, Category.assoc]⟩
  invFun ψ := ⟨eqToHom hP ≫ ψ.1, by
    rw [ht, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ψ.2, Category.assoc]⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

theorem disproof_main :
    ¬ (∀ (G : Type) [Group G] [Fintype G]
        (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X],
        HasLeftTransferredScullModelStructure G X) := by
  intro hmain
  obtain ⟨pShriek, adj, hms⟩ := hmain G2 AntipodalCircle
  let pStar := pullbackAlongFundamental G2 AntipodalCircle
  have hwe : ScullWeakEquiv G2 (pShriek.map (pStar.map betaDiag)) :=
    left_transfer_map_acyclic_fib (fun _ _ _ _ _ q hi hqF hqW => hi q hqF hqW)
      adj hms betaDiag betaDiag_fibration betaDiag_weakEquiv
  have hMbot : Mdiag.obj oBot = mbotCDGA := orbObj_bot _ _
  have hNbot : Ndiag.obj oBot = nbotCDGA := orbObj_bot _ _
  let eM : ∀ Z : OrbitCDGA G2, (pShriek.obj (pStar.obj Mdiag) ⟶ Z) ≃ (LMdiag ⟶ Z) :=
    fun Z => (adj.homEquiv (pStar.obj Mdiag) Z).trans
      ((pullbackHomEquiv Mdiag Z).trans
        ((equivConjBot hMbot (orbMap_bot_tau _ _ _ _)).trans (lmHomEquiv Z).symm))
  let eN : ∀ Z : OrbitCDGA G2, (pShriek.obj (pStar.obj Ndiag) ⟶ Z) ≃ (Ndiag ⟶ Z) :=
    fun Z => (adj.homEquiv (pStar.obj Ndiag) Z).trans
      ((pullbackHomEquiv Ndiag Z).trans
        ((equivConjBot hNbot (orbMap_bot_tau _ _ _ _)).trans (lnHomEquiv Z).symm))
  have hnatM : ∀ {Z W : OrbitCDGA G2} (f : pShriek.obj (pStar.obj Mdiag) ⟶ Z) (g : Z ⟶ W),
      eM W (f ≫ g) = eM Z f ≫ g := fun f g =>
    (lmHomEquiv _).injective <| Subtype.ext <| by
      simp only [eM, Equiv.trans_apply, Equiv.apply_symm_apply,
        Adjunction.homEquiv_naturality_right]
      have hLM : LMdiag.obj oBot = mbotCDGA := orbObj_bot _ _
      change eqToHom hMbot.symm ≫ ((adj.homEquiv _ _) f ≫ pStar.map g).app (Opposite.op fundBase) =
        eqToHom hLM.symm ≫ ((lmHomEquiv _).symm _).app oBot ≫ g.app oBot
      rw [← Category.assoc (eqToHom hLM.symm)]
      have hl : eqToHom hLM.symm ≫ ((lmHomEquiv _).symm
          ((equivConjBot hMbot (orbMap_bot_tau _ _ _ _))
            ((pullbackHomEquiv Mdiag _) ((adj.homEquiv _ _) f)))).app oBot =
          eqToHom hMbot.symm ≫ ((adj.homEquiv _ _) f).app (Opposite.op fundBase) :=
        congrArg Subtype.val ((lmHomEquiv _).apply_symm_apply _)
      rw [hl]; rfl
  have hnatN : ∀ {Z W : OrbitCDGA G2} (f : pShriek.obj (pStar.obj Ndiag) ⟶ Z) (g : Z ⟶ W),
      eN W (f ≫ g) = eN Z f ≫ g := fun f g =>
    (lnHomEquiv _).injective <| Subtype.ext <| by
      simp only [eN, Equiv.trans_apply, Equiv.apply_symm_apply,
        Adjunction.homEquiv_naturality_right]
      change eqToHom hNbot.symm ≫ ((adj.homEquiv _ _) f ≫ pStar.map g).app (Opposite.op fundBase) =
        eqToHom hNbot.symm ≫ ((lnHomEquiv _).symm _).app oBot ≫ g.app oBot
      rw [← Category.assoc (eqToHom hNbot.symm)]
      have hl : eqToHom hNbot.symm ≫ ((lnHomEquiv _).symm
          ((equivConjBot hNbot (orbMap_bot_tau _ _ _ _))
            ((pullbackHomEquiv Ndiag _) ((adj.homEquiv _ _) f)))).app oBot =
          eqToHom hNbot.symm ≫ ((adj.homEquiv _ _) f).app (Opposite.op fundBase) :=
        congrArg Subtype.val ((lnHomEquiv _).apply_symm_apply _)
      rw [hl]; rfl
  obtain ⟨isoM, hisoM⟩ := iso_of_yoneda eM hnatM
  obtain ⟨isoN, hisoN⟩ := iso_of_yoneda eN hnatN
  have hsq : isoM.inv ≫ pShriek.map (pStar.map betaDiag) = LbetaDiag ≫ isoN.inv := by
    rw [← hisoM _ (pShriek.map (pStar.map betaDiag)),
      show isoN.inv = eN _ (𝟙 _) from (hisoN _ (𝟙 _)).trans (Category.comp_id _) |>.symm]
    apply (lmHomEquiv _).injective
    apply Subtype.ext
    have hba : betaDiag.app oBot = eqToHom hMbot ≫ betaBot ≫ eqToHom hNbot.symm :=
      mkOrbitNatTrans_app_bot _ _ _ _
    have hLMbot : LMdiag.obj oBot = mbotCDGA := orbObj_bot _ _
    have hlba : LbetaDiag.app oBot = eqToHom hLMbot ≫ betaBot ≫ eqToHom hNbot.symm :=
      mkOrbitNatTrans_app_bot _ _ _ _
    let QN : OrbitCDGA G2 := pShriek.obj (pStar.obj Ndiag)
    let uN : Ndiag.obj oBot ⟶ QN.obj oBot :=
      ((adj.homEquiv (pStar.obj Ndiag) QN) (𝟙 QN)).app (Opposite.op fundBase)
    have hLHS : ((lmHomEquiv QN) (eM QN (pShriek.map (pStar.map betaDiag)))).1 =
        eqToHom hMbot.symm ≫ betaDiag.app oBot ≫ uN := by
      simp only [eM, Equiv.trans_apply, Equiv.apply_symm_apply]
      have hadj : (adj.homEquiv (pStar.obj Mdiag) QN) (pShriek.map (pStar.map betaDiag)) =
          pStar.map betaDiag ≫ (adj.homEquiv (pStar.obj Ndiag) QN) (𝟙 QN) := by
        have hn := Adjunction.homEquiv_naturality_left adj (pStar.map betaDiag) (𝟙 QN)
        rw [Category.comp_id] at hn
        exact hn
      rw [hadj]; rfl
    have hRHS : ((lmHomEquiv QN) (LbetaDiag ≫ eN QN (𝟙 QN))).1 =
        eqToHom hLMbot.symm ≫ LbetaDiag.app oBot ≫ uN := by
      have hn : eqToHom hNbot.symm ≫ (eN QN (𝟙 QN)).app oBot = eqToHom hNbot.symm ≫ uN :=
        congrArg Subtype.val ((lnHomEquiv QN).apply_symm_apply _)
      have hn' : (eN QN (𝟙 QN)).app oBot = uN := (cancel_epi (eqToHom hNbot.symm)).mp hn
      change eqToHom hLMbot.symm ≫ LbetaDiag.app oBot ≫ (eN QN (𝟙 QN)).app oBot = _
      rw [hn']
    rw [hLHS, hRHS, hba, hlba]
    simp
  have hLbetaEq : LbetaDiag = isoM.inv ≫ pShriek.map (pStar.map betaDiag) ≫ isoN.hom := by
    rw [← Category.assoc, hsq, Category.assoc, isoN.inv_hom_id, Category.comp_id]
  have hbijIso : ∀ {A B : OrbitCDGA G2} (e : A ≅ B),
      Function.Bijective (cohomologyMap (e.hom.app oTop) 3) := fun e =>
    Function.bijective_iff_has_inverse.mpr ⟨cohomologyMap (e.inv.app oTop) 3,
      fun c => by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← NatTrans.comp_app, e.hom_inv_id,
          NatTrans.id_app, cohomologyMap_id, LinearMap.id_apply],
      fun c => by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← NatTrans.comp_app, e.inv_hom_id,
          NatTrans.id_app, cohomologyMap_id, LinearMap.id_apply]⟩
  have hbijL : Function.Bijective (cohomologyMap (LbetaDiag.app oTop) 3) := by
    rw [hLbetaEq]
    simp only [NatTrans.comp_app, cohomologyMap_comp, LinearMap.coe_comp]
    exact (hbijIso isoN).comp ((hwe oTop 3).comp (hbijIso isoM.symm))
  have hLMtop : LMdiag.obj oTop = qmCDGA := orbObj_top _ _
  have hNtop : Ndiag.obj oTop = trivCDGA := orbObj_top _ _
  have hlbt : LbetaDiag.app oTop = eqToHom hLMtop ≫ qmToTriv ≫ eqToHom hNtop.symm :=
    mkOrbitNatTrans_app_top _ _ _ _
  have hqmEq : qmToTriv = eqToHom hLMtop.symm ≫ LbetaDiag.app oTop ≫ eqToHom hNtop := by
    rw [hlbt]; simp
  have hbijQm : Function.Bijective (cohomologyMap qmToTriv 3) := by
    rw [hqmEq]
    exact coh_bij_comp3 (cohomologyMap_bijective_of_eqToHom hLMtop.symm 3) hbijL
      (cohomologyMap_bijective_of_eqToHom hNtop 3)
  exact qmToTriv_not_quasiIso_deg3 hbijQm

end OMA.Proof_mo_412833

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412833.main) :=
  OMA.Proof_mo_412833.disproof_main
