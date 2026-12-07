import OMAStatements.S_mo_59509

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

namespace OMA.S_mo_59509

private def lcPresheaf (X : TopCat.{0}) : X.Presheaf (ModuleCat.{0} ℚ) where
  obj U := ModuleCat.of ℚ (LocallyConstant U.unop ℚ)
  map f := ModuleCat.ofHom <| LocallyConstant.comapₗ ℚ
    ⟨fun x => f.unop x, continuous_subtype_val.subtype_mk _⟩
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    ext x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    ext x
    rfl

-- The forgetful functor detects the sheaf condition, which is locality of continuity
-- into the discrete rational numbers on the underlying sets of sections.
private def lcSheaf (X : TopCat.{0}) : X.Sheaf (ModuleCat.{0} ℚ) := by
  refine ⟨lcPresheaf X, ?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat ℚ)) _).2
  let : TopologicalSpace ℚ := ⊥
  let : DiscreteTopology ℚ := discreteTopology_bot ℚ
  let P := TopCat.continuousLocal X ℚ
  let e : TopCat.subpresheafToTypes P.toPrelocalPredicate ≅
      lcPresheaf X ⋙ forget (ModuleCat ℚ) :=
    NatIso.ofComponents (fun U =>
      { hom := ↾fun s => ⟨s.1, (IsLocallyConstant.iff_continuous _).2 s.2⟩
        inv := ↾fun s => by
          let t : LocallyConstant U.unop ℚ := s
          exact ⟨t.toFun, t.continuous⟩
        hom_inv_id := by ext s; rfl
        inv_hom_id := by ext s; rfl }) (by intros; rfl)
  exact TopCat.Presheaf.isSheaf_of_iso e (TopCat.subpresheafToTypes.isSheaf P)

private def ratInReal : TopCat.of ℚ ⟶ TopCat.of ℝ := TopCat.ofHom ⟨_, Rat.continuous_coe_real⟩

private def ratLocallyConstant : (TopCat.of ℝ).Sheaf (ModuleCat.{0} ℚ) :=
  (TopCat.Sheaf.pushforward (ModuleCat ℚ) ratInReal).obj (lcSheaf (TopCat.of ℚ))

private abbrev RSheaf := (TopCat.of ℝ).Sheaf (ModuleCat.{0} ℚ)

private abbrev ratOpen (U : Opens ℝ) : Opens ℚ := (Opens.map ratInReal).obj U

private abbrev Section (U : Opens ℝ) := LocallyConstant (ratOpen U) ℚ

private def res {U V : Opens ℝ} (h : U ≤ V) : Section V →ₗ[ℚ] Section U :=
  (ratLocallyConstant.obj.map (homOfLE h).op).hom

private def onSection (e : ratLocallyConstant ⟶ ratLocallyConstant) (U : Opens ℝ) :
    Section U →ₗ[ℚ] Section U := (e.hom.app (op U)).hom

private def symbol (e : ratLocallyConstant ⟶ ratLocallyConstant) : Section ⊤ :=
  onSection e ⊤ 1

private lemma onSection_res (e : ratLocallyConstant ⟶ ratLocallyConstant)
    {U V : Opens ℝ} (h : U ≤ V) (s : Section V) :
    onSection e U (res h s) = res h (onSection e V s) := by
  exact congrArg (fun k : ModuleCat.of ℚ (Section V) ⟶ ModuleCat.of ℚ (Section U) => k s)
    (e.hom.naturality (homOfLE h).op)

-- Restrict around x to a region on which s is constant and apply linearity there.
private lemma onSection_eq_mul (e : ratLocallyConstant ⟶ ratLocallyConstant)
    (U : Opens ℝ) (s : Section U) (x : ratOpen U) :
    onSection e U s x = s x * (res le_top (symbol e)) x := by
  let W : Set ℚ := Subtype.val '' {z : ratOpen U | s z = s x}
  have hW : IsOpen W :=
    ((ratOpen U).isOpen.isOpenEmbedding_subtypeVal.isOpenMap) _ (s.isLocallyConstant.isOpen_fiber (s x))
  obtain ⟨T, hT, hTW⟩ := Rat.isUniformEmbedding_coe_real.isEmbedding.isInducing.isOpen_iff.mp hW
  let V : Opens ℝ := ⟨T ∩ U, hT.inter U.isOpen⟩
  have hVU : V ≤ U := fun _ hz => hz.2
  have hxT : (x.val : ℝ) ∈ T := by
    change x.val ∈ (fun q : ℚ => (q : ℝ)) ⁻¹' T
    rw [hTW]
    exact ⟨x, rfl, rfl⟩
  let xV : ratOpen V := ⟨x.val, ⟨hxT, x.property⟩⟩
  have hconstant : res hVU s = s x • 1 := by
    ext z
    have hz : z.val ∈ W := by
      rw [← hTW]
      exact z.property.1
    obtain ⟨y, hy, hzy⟩ := hz
    have hyz : y = ⟨z.val, hVU z.property⟩ := Subtype.ext hzy
    change s ⟨z.val, hVU z.property⟩ = s x * 1
    simpa [hyz] using hy
  calc
    onSection e U s x = onSection e V (res hVU s) xV := by
      rw [onSection_res]
      rfl
    _ = s x * onSection e V 1 xV := by
      rw [hconstant, map_smul]
      rfl
    _ = s x * (res le_top (symbol e)) x := by
      rw [show (1 : Section V) = res le_top (1 : Section ⊤) by rfl, onSection_res]
      rfl

private def mulEnd (a : Section ⊤) : ratLocallyConstant ⟶ ratLocallyConstant where
  hom :=
    { app U := (show ModuleCat.of ℚ (Section U.unop) ⟶ ModuleCat.of ℚ (Section U.unop) from
        ModuleCat.ofHom
        { toFun := fun s => s * res le_top a
          map_add' := by intro s t; exact add_mul _ _ _
          map_smul' := by
            intro c s
            ext x
            change (c * s x) * (res le_top a) x = c * (s x * (res le_top a) x)
            exact mul_assoc _ _ _ })
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply LocallyConstant.ext
        intro x
        rfl }

private lemma end_ext {e f : ratLocallyConstant ⟶ ratLocallyConstant}
    (h : ∀ (U : Opens ℝ) (s : Section U) (x : ratOpen U), onSection e U s x = onSection f U s x) :
    e = f := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro x
  exact h U.unop s x

private lemma onSection_zero (U : Opens ℝ) (s : Section U) : onSection 0 U s = 0 := rfl

private lemma onSection_comp (e f : ratLocallyConstant ⟶ ratLocallyConstant)
    (U : Opens ℝ) (s : Section U) : onSection (e ≫ f) U s = onSection f U (onSection e U s) := rfl

private lemma symbol_eq (a : Section ⊤) : symbol (mulEnd a) = a := by
  ext x
  change 1 * a x = a x
  simp

private lemma symbol_idempotent (e : ratLocallyConstant ⟶ ratLocallyConstant) (he : e ≫ e = e)
    (x : ratOpen ⊤) : symbol e x = 0 ∨ symbol e x = 1 := by
  have sq : symbol e x * symbol e x = symbol e x := by
    have h := congrArg (fun f : ratLocallyConstant ⟶ ratLocallyConstant => symbol f x) he
    change onSection e ⊤ (symbol e) x = symbol e x at h
    rwa [onSection_eq_mul] at h
  have h := mul_eq_zero.mp (show symbol e x * (symbol e x - 1) = 0 by
    rw [mul_sub, mul_one, sq, sub_self])
  exact h.imp id (fun h => sub_eq_zero.mp h)

private lemma symbol_ne_zero (e : ratLocallyConstant ⟶ ratLocallyConstant) (he : e ≠ 0) :
    symbol e ≠ 0 := by
  intro ha
  apply he
  apply end_ext
  intro U s x
  rw [onSection_eq_mul, ha, map_zero, onSection_zero]
  simp

private def topPoint (q : ℚ) : ratOpen ⊤ := ⟨q, Set.mem_univ _⟩

private lemma clopen_has_two_points {D : Set (ratOpen ⊤)} (hD : IsOpen D)
    (x : ratOpen ⊤) (hx : x ∈ D) : ∃ y ∈ D, (x.val : ℝ) < (y.val : ℝ) := by
  have hinD : IsOpen (topPoint ⁻¹' D) := hD.preimage (continuous_id.subtype_mk _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hinD x.val hx
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (x.val : ℝ) < (x.val : ℝ) + ε by linarith)
  refine ⟨topPoint q, hball ?_, hq₁⟩
  rw [Metric.mem_ball, ← Rat.dist_cast, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq₁.le)]
  linarith

private lemma irrational_cut_clopen {t : ℝ} (ht : Irrational t) :
    IsClopen {q : ratOpen ⊤ | (q.val : ℝ) < t} := by
  have hcont : Continuous (fun q : ratOpen ⊤ => (q.val : ℝ)) :=
    Rat.continuous_coe_real.comp continuous_subtype_val
  refine ⟨?_, isOpen_Iio.preimage hcont⟩
  have hEq : {q : ratOpen ⊤ | (q.val : ℝ) < t} = {q | (q.val : ℝ) ≤ t} := by
    ext q
    change (q.val : ℝ) < t ↔ (q.val : ℝ) ≤ t
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun he => ht ⟨q.val, he⟩)⟩
  rw [hEq]
  exact isClosed_Iic.preimage hcont

-- Every nonempty clopen support admits a cut strictly between two of its points.
private lemma split_projection (e : ratLocallyConstant ⟶ ratLocallyConstant)
    (he : e ≫ e = e) (he0 : e ≠ 0) :
    ∃ p : ratLocallyConstant ⟶ ratLocallyConstant,
      p ≠ 0 ∧ p ≠ e ∧ p ≫ p = p ∧ p ≫ e = p ∧ e ≫ p = p := by
  let D : Set (ratOpen ⊤) := {x | symbol e x = 1}
  have hD : IsClopen D := (symbol e).isLocallyConstant.isClopen_fiber 1
  have hDne : D.Nonempty := by
    by_contra hn
    apply symbol_ne_zero e he0
    ext x
    rcases symbol_idempotent e he x with h | h
    · exact h
    · exact (hn ⟨x, h⟩).elim
  obtain ⟨x, hx⟩ := hDne
  obtain ⟨y, hy, hxy⟩ := clopen_has_two_points hD.2 x hx
  obtain ⟨t, ht, hxt, hty⟩ := exists_irrational_btwn hxy
  let A := D ∩ {z | (z.val : ℝ) < t}
  have hA : IsClopen A := hD.inter (irrational_cut_clopen ht)
  let b : Section ⊤ := LocallyConstant.charFn ℚ hA
  have hbx : b x = 1 := (LocallyConstant.charFn_eq_one ℚ x hA).2 ⟨hx, hxt⟩
  have hby : b y = 0 := (LocallyConstant.charFn_eq_zero ℚ y hA).2 (fun h => (not_lt_of_ge hty.le) h.2)
  have hprod (z : ratOpen ⊤) : b z * symbol e z = b z := by
    by_cases hz : z ∈ A
    · have hbz : b z = 1 := (LocallyConstant.charFn_eq_one ℚ z hA).2 hz
      have hez : symbol e z = 1 := hz.1
      simp [hbz, hez]
    · rw [(LocallyConstant.charFn_eq_zero ℚ z hA).2 hz, zero_mul]
  have hbprod (z : ratOpen ⊤) : b z * b z = b z := by
    by_cases hz : z ∈ A
    · have hbz : b z = 1 := (LocallyConstant.charFn_eq_one ℚ z hA).2 hz
      rw [hbz, one_mul]
    · have hbz : b z = 0 := (LocallyConstant.charFn_eq_zero ℚ z hA).2 hz
      rw [hbz, zero_mul]
  refine ⟨mulEnd b, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun f : ratLocallyConstant ⟶ ratLocallyConstant => symbol f x) hz
    rw [symbol_eq, hbx] at h
    exact one_ne_zero h
  · intro heq
    have h := congrArg (fun f : ratLocallyConstant ⟶ ratLocallyConstant => symbol f y) heq
    rw [symbol_eq, hby] at h
    exact zero_ne_one (h.trans hy)
  · apply end_ext
    intro U s z
    change (s z * b ⟨z.val, Set.mem_univ _⟩) * b ⟨z.val, Set.mem_univ _⟩ =
      s z * b ⟨z.val, Set.mem_univ _⟩
    rw [mul_assoc, hbprod]
  · apply end_ext
    intro U s z
    rw [onSection_comp, onSection_eq_mul e]
    change (s z * b ⟨z.val, Set.mem_univ _⟩) * symbol e ⟨z.val, Set.mem_univ _⟩ =
      s z * b ⟨z.val, Set.mem_univ _⟩
    rw [mul_assoc, hprod]
  · apply end_ext
    intro U s z
    rw [onSection_comp]
    change onSection e U s z * b ⟨z.val, Set.mem_univ _⟩ = s z * b ⟨z.val, Set.mem_univ _⟩
    rw [onSection_eq_mul e]
    change (s z * symbol e ⟨z.val, Set.mem_univ _⟩) * b ⟨z.val, Set.mem_univ _⟩ =
      s z * b ⟨z.val, Set.mem_univ _⟩
    rw [mul_assoc, mul_comm (symbol e _), hprod]

-- The two complementary splittings give a binary biproduct of nonzero objects.
private theorem notIndecomposableOfIdempotent {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C]
    {G : C} (p : G ⟶ G) (hp : p ≫ p = p) (hp0 : p ≠ 0) (hp1 : p ≠ 𝟙 G) :
    ¬ Indecomposable G := by
  let q : G ⟶ G := 𝟙 G - p
  have hpq : p ≫ q = 0 := by simp [q, Preadditive.comp_sub, hp]
  have hq : q ≫ q = q := by
    change (𝟙 G - p) ≫ q = q
    rw [Preadditive.sub_comp, Category.id_comp, hpq, sub_zero]
  have hq0 : q ≠ 0 := fun hz => hp1 (sub_eq_zero.mp hz).symm
  obtain ⟨P, ip, rp, ip_rp, sp⟩ := IsIdempotentComplete.idempotents_split G p hp
  obtain ⟨Q, iq, rq, iq_rq, sq⟩ := IsIdempotentComplete.idempotents_split G q hq
  have ipP : ip ≫ p = ip := by rw [← sp, ← Category.assoc, ip_rp, Category.id_comp]
  have pRp : p ≫ rp = rp := by rw [← sp, Category.assoc, ip_rp, Category.comp_id]
  have iqQ : iq ≫ q = iq := by rw [← sq, ← Category.assoc, iq_rq, Category.id_comp]
  have qRq : q ≫ rq = rq := by rw [← sq, Category.assoc, iq_rq, Category.comp_id]
  have ipQ : ip ≫ q = 0 := by simp [q, Preadditive.comp_sub, ipP]
  have qRp : q ≫ rp = 0 := by simp [q, Preadditive.sub_comp, pRp]
  let b : BinaryBicone P Q :=
    { pt := G, fst := rp, snd := rq, inl := ip, inr := iq
      inl_fst := ip_rp
      inl_snd := by rw [← qRq, ← Category.assoc, ipQ, zero_comp]
      inr_fst := by rw [← iqQ, Category.assoc, qRp, comp_zero]
      inr_snd := iq_rq }
  have htotal : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
    change rp ≫ ip + rq ≫ iq = 𝟙 G
    rw [sp, sq]
    change p + (𝟙 G - p) = 𝟙 G
    abel
  intro h
  rcases h.2 P Q (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b htotal)) with hP | hQ
  · exact hp0 (by rw [← sp, hP.eq_of_src ip 0, comp_zero])
  · exact hq0 (by rw [← sq, hQ.eq_of_src iq 0, comp_zero])

private lemma no_indecomposable_retract (G : RSheaf) (i : G ⟶ ratLocallyConstant)
    (r : ratLocallyConstant ⟶ G) (hir : i ≫ r = 𝟙 G) : ¬ Indecomposable G := by
  let : IsIdempotentComplete RSheaf :=
    (CategoryTheory.Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent RSheaf).2
      (fun _ _ _ => inferInstance)
  let : HasBinaryBiproducts RSheaf := HasBinaryBiproducts.of_hasBinaryProducts
  intro hG
  let e := r ≫ i
  have he : e ≫ e = e := by
    calc
      e ≫ e = r ≫ (i ≫ r) ≫ i := by simp only [e, Category.assoc]
      _ = e := by simp [e, hir]
  have he0 : e ≠ 0 := by
    intro hz
    apply hG.1
    apply (IsZero.iff_id_eq_zero _).2
    calc
      𝟙 G = (i ≫ r) ≫ (i ≫ r) := by simp [hir]
      _ = i ≫ e ≫ r := by simp only [e, Category.assoc]
      _ = 0 := by simp [hz]
  obtain ⟨p, hp0, hpne, hpp, hpe, hep⟩ := split_projection e he he0
  let d := i ≫ p ≫ r
  have hdd : d ≫ d = d := by
    calc
      d ≫ d = i ≫ ((p ≫ e) ≫ p) ≫ r := by simp only [d, e, Category.assoc]
      _ = d := by rw [hpe, hpp]
  have transport : r ≫ d ≫ i = p := by
    calc
      r ≫ d ≫ i = (e ≫ p) ≫ e := by simp only [d, e, Category.assoc]
      _ = p := by rw [hep, hpe]
  have hd0 : d ≠ 0 := fun hz => hp0 (by simpa [hz] using transport.symm)
  have hd1 : d ≠ 𝟙 G := fun hi => hpne (by simpa [hi, e] using transport.symm)
  exact notIndecomposableOfIdempotent d hdd hd0 hd1 hG

private lemma ratLocallyConstant_nonzero : ¬ IsZero ratLocallyConstant := by
  intro h
  have hzero := (IsZero.iff_id_eq_zero _).mp h
  have hx := congrArg
    (fun f : ratLocallyConstant ⟶ ratLocallyConstant => symbol f (topPoint 0)) hzero
  exact one_ne_zero hx

universe u

end OMA.S_mo_59509

open OMA.S_mo_59509 in
theorem OMA.solution : type_of% @OMA.S_mo_59509.main := by
  refine ⟨ratLocallyConstant, ratLocallyConstant_nonzero, ?_⟩
  classical
  intro ι S j hc
  have hi : Nonempty ι := by
    by_contra hn
    apply ratLocallyConstant_nonzero
    apply (IsZero.iff_id_eq_zero _).2
    apply hc.hom_ext
    intro i
    exact (hn ⟨i.as⟩).elim
  obtain ⟨i⟩ := hi
  let arrows : ∀ k, S k ⟶ S i := fun k => if hk : k = i then eqToHom (congrArg S hk) else 0
  let r : ratLocallyConstant ⟶ S i := Cofan.IsColimit.desc hc arrows
  have hir : j i ≫ r = 𝟙 (S i) := by
    simpa [r, arrows] using Cofan.IsColimit.fac hc arrows i
  exact ⟨i, no_indecomposable_retract (S i) (j i) r hir⟩

