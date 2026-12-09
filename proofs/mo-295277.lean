import OMAStatements.S_mo_295277

open OMA.S_mo_295277 CategoryTheory
open ProfiniteGrp.ProfiniteCompletion

namespace OMA

section
variable {G H : Type} [Group G] [Group H] {d : ℕ} (p : G →* H)

abbrev LiftS (u : Fin d → H) (S : Subgroup G) :=
  { g : Fin d → G // (∀ i, p (g i) = u i) ∧ (FreeGroup.lift g).range ≤ S }

abbrev LiftE (u : Fin d → H) (S : Subgroup G) :=
  { g : Fin d → G // (∀ i, p (g i) = u i) ∧ (FreeGroup.lift g).range = S }

lemma range_bound (g : Fin d → G) (S : Subgroup G) :
    (FreeGroup.lift g).range ≤ S ↔ ∀ i, g i ∈ S := by
  rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le, Set.range_subset_iff]
  rfl

lemma liftS_transfer {u v : Fin d → H} (hu : Function.Surjective (FreeGroup.lift u))
    {S : Subgroup G} (g : LiftS p u S) : Nonempty (LiftS p v S) := by
  have he : p.comp (FreeGroup.lift g.val) = FreeGroup.lift u := by
    apply FreeGroup.ext_hom
    intro i
    simpa using g.property.1 i
  choose w hw using fun i => hu (v i)
  refine ⟨⟨fun i => FreeGroup.lift g.val (w i), ?_⟩⟩
  constructor
  · intro i
    exact (DFunLike.congr_fun he (w i)).trans (hw i)
  · apply (range_bound _ S).mpr
    intro i
    exact g.property.2 ⟨w i, rfl⟩

lemma liftS_card [Finite G] {u v : Fin d → H} (hu : Function.Surjective (FreeGroup.lift u))
    (hv : Function.Surjective (FreeGroup.lift v)) (S : Subgroup G) :
    Nat.card (LiftS p u S) = Nat.card (LiftS p v S) := by
  classical
  by_cases h : Nonempty (LiftS p u S)
  · let g := h.some
    let k := (liftS_transfer p hu (v := v) g).some
    let a : Fin d → G := fun i => k.val i * (g.val i)⁻¹
    have ha i : p (a i) = v i * (u i)⁻¹ := by simp [a, g.property.1, k.property.1]
    have has i : a i ∈ S := S.mul_mem ((range_bound _ _).mp k.property.2 i)
      (S.inv_mem ((range_bound _ _).mp g.property.2 i))
    apply Nat.card_congr
    refine ⟨fun x => ⟨fun i => a i * x.val i, ?_⟩, fun y => ⟨fun i => (a i)⁻¹ * y.val i, ?_⟩, ?_, ?_⟩
    · exact ⟨fun i => by simp [ha, x.property.1, mul_assoc],
        (range_bound _ S).mpr fun i => S.mul_mem (has i) ((range_bound _ _).mp x.property.2 i)⟩
    · exact ⟨fun i => by simp [ha, y.property.1, mul_assoc],
        (range_bound _ S).mpr fun i => S.mul_mem (S.inv_mem (has i)) ((range_bound _ _).mp y.property.2 i)⟩
    · intro x
      apply Subtype.ext
      funext i
      exact inv_mul_cancel_left (a i) (x.val i)
    · intro y
      apply Subtype.ext
      funext i
      exact mul_inv_cancel_left (a i) (y.val i)
  · haveI : IsEmpty (LiftS p u S) := not_nonempty_iff.mp h
    haveI : IsEmpty (LiftS p v S) := not_nonempty_iff.mp fun ⟨g⟩ => h (liftS_transfer p hv g)
    simp

noncomputable def lift_split (u : Fin d → H) (S : Subgroup G) :
    LiftE p u S ⊕ (Σ T : {T : Subgroup G // T < S}, LiftE p u T.val) ≃ LiftS p u S := by
  classical
  refine Equiv.trans (Equiv.sumCongr ?_ ?_) (Equiv.sumCompl fun g : LiftS p u S => (FreeGroup.lift g.val).range = S)
  · exact ⟨fun g => ⟨⟨g.val, g.property.1, g.property.2.le⟩, g.property.2⟩,
      fun g => ⟨g.val.val, g.val.property.1, g.property⟩, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun ⟨T,g⟩ => ⟨⟨g.val, g.property.1, g.property.2.le.trans T.property.le⟩,
        fun h => T.property.ne (g.property.2.symm.trans h)⟩,
      fun g => ⟨⟨(FreeGroup.lift g.val.val).range, lt_of_le_of_ne g.val.property.2 g.property⟩,
        ⟨g.val.val, g.val.property.1, rfl⟩⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨T,hT⟩,⟨g,hg,h⟩⟩
    dsimp at h
    subst T
    rfl

lemma liftE_card [Finite G] {u v : Fin d → H}
    (hc : ∀ S : Subgroup G, Nat.card (LiftS p u S) = Nat.card (LiftS p v S))
    (S : Subgroup G) : Nat.card (LiftE p u S) = Nat.card (LiftE p v S) := by
  classical
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    have he : (Σ T : {T : Subgroup G // T < S}, LiftE p u T.val) ≃
        (Σ T : {T : Subgroup G // T < S}, LiftE p v T.val) :=
      Equiv.sigmaCongrRight fun T => (Finite.equivFinOfCardEq (ih T.val T.property)).trans (Finite.equivFin _).symm
    have hu' := Nat.card_congr (lift_split p u S)
    have hv' := Nat.card_congr (lift_split p v S)
    rw [Nat.card_sum] at hu' hv'
    have ht := Nat.card_congr he
    have hs := hc S
    omega

lemma gaschutz [Finite G] (q : F d →* G) (f : F d →* H) (hq : Function.Surjective q)
    (hp : Function.Surjective p) (hf : Function.Surjective f) :
    ∃ g : F d →* G, Function.Surjective g ∧ p.comp g = f := by
  let u i := p (q (FreeGroup.of i))
  let v i := f (FreeGroup.of i)
  have hq' : FreeGroup.lift (fun i => q (FreeGroup.of i)) = q := by
    apply FreeGroup.ext_hom
    intro i
    simp
  have hu : FreeGroup.lift u = p.comp q := by
    apply FreeGroup.ext_hom
    intro i
    simp [u]
  have hv : FreeGroup.lift v = f := by
    apply FreeGroup.ext_hom
    intro i
    simp [v]
  have h : Nonempty (LiftE p u ⊤) := by
    refine ⟨⟨fun i => q (FreeGroup.of i), fun _ => rfl, ?_⟩⟩
    rw [hq']
    exact MonoidHom.range_eq_top.mpr hq
  have huS : Function.Surjective (FreeGroup.lift u) := by rw [hu]; exact hp.comp hq
  have hvS : Function.Surjective (FreeGroup.lift v) := hv.symm ▸ hf
  have he := liftE_card p (liftS_card p huS hvS) ⊤
  have hc : 0 < Nat.card (LiftE p v ⊤) := by
    rw [← he]
    exact Nat.card_pos_iff.mpr ⟨h, inferInstance⟩
  obtain ⟨⟨g,hg,hs⟩⟩ := (Nat.card_pos_iff.mp hc).1
  refine ⟨FreeGroup.lift g, MonoidHom.range_eq_top.mp hs, ?_⟩
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact hg i

end

abbrev Disc (H : Type) [Group H] [Finite H] := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of H)
instance disc_discrete (H : Type) [Group H] [Finite H] : DiscreteTopology (Disc H) := ⟨rfl⟩
instance disc_finite (H : Type) [Group H] [Finite H] : Finite (Disc H) := ‹Finite H›

noncomputable def extend {d : ℕ} {T : ProfiniteGrp} (f : F d →* T) : P d ⟶ T := lift (GrpCat.ofHom f)

lemma extend_eta {d : ℕ} {T : ProfiniteGrp} (f : F d →* T) (x : F d) :
    (extend f).hom (unitMap d x) = f x :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (lift_eta (GrpCat.ofHom f))) x

noncomputable def coord {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) :
    P d ⟶ Disc (F d ⧸ K.toSubgroup) :=
  (ProfiniteGrp.limitCone (diagram (GrpCat.of (F d)))).π.app K

noncomputable def proj {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) : P d →* (F d ⧸ K.toSubgroup) :=
  (coord K).hom.toMonoidHom

lemma proj_eta {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) (x : F d) :
    proj K (unitMap d x) = QuotientGroup.mk' K.toSubgroup x := rfl

lemma proj_surj {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) : Function.Surjective (proj K) := by
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective K.toSubgroup y
  exact ⟨unitMap d x, (proj_eta K x).trans hx⟩

lemma proj_ext {d : ℕ} (x y : P d) (h : ∀ K, proj K x = proj K y) : x = y := Subtype.ext (funext h)

abbrev transQ {d : ℕ} {J K : FiniteIndexNormalSubgroup (F d)} (h : J ≤ K) :
    (F d ⧸ J.toSubgroup) →* (F d ⧸ K.toSubgroup) := QuotientGroup.map _ _ (MonoidHom.id _) h

lemma proj_trans {d : ℕ} {J K : FiniteIndexNormalSubgroup (F d)} (h : J ≤ K) (x : P d) :
    transQ h (proj J x) = proj K x := x.property h.hom

lemma transQ_surj {d : ℕ} {J K : FiniteIndexNormalSubgroup (F d)} (h : J ≤ K) :
    Function.Surjective (transQ h) := by
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K.toSubgroup q
  exact ⟨QuotientGroup.mk' J.toSubgroup x, rfl⟩

lemma lift_proj_mono {d : ℕ} {J K : FiniteIndexNormalSubgroup (F d)} (h : J ≤ K) (g : Fin d → P d)
    (hg : Function.Surjective (FreeGroup.lift fun i => proj J (g i))) :
    Function.Surjective (FreeGroup.lift fun i => proj K (g i)) := by
  have he : (transQ h).comp (FreeGroup.lift fun i => proj J (g i)) =
      FreeGroup.lift (fun i => proj K (g i)) := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using proj_trans h (g i)
  rw [← he]
  exact (transQ_surj h).comp hg

lemma compact_directed {X I : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty I]
    (S : I → Set X) (hd : Directed (· ⊇ ·) S) (hn : ∀ i, (S i).Nonempty) (hc : ∀ i, IsClosed (S i)) :
    ∃ x : X, ∀ i, x ∈ S i := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hd hn
    (fun i => (hc i).isCompact) hc
  exact ⟨x, Set.mem_iInter.mp hx⟩

lemma surj_coords {d : ℕ} {f : P d →ₜ* P d}
    (hs : ∀ K : FiniteIndexNormalSubgroup (F d), Function.Surjective (proj K ∘ f)) :
    Function.Surjective f := by
  haveI : Nonempty (FiniteIndexNormalSubgroup (F d)) := ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤⟩
  intro y
  let S (K : FiniteIndexNormalSubgroup (F d)) : Set (P d) := {x | (coord K).hom (f x) = (coord K).hom y}
  have hmono {K J : FiniteIndexNormalSubgroup (F d)} (h : K ≤ J) : S K ⊆ S J := by
    intro w hw
    change proj K (f w) = proj K y at hw
    change proj J (f w) = proj J y
    simpa only [proj_trans h] using congrArg (transQ h) hw
  obtain ⟨x,hx⟩ := compact_directed S (fun K J => ⟨K ⊓ J, hmono inf_le_left, hmono inf_le_right⟩)
    (fun K => hs K _) (fun K => isClosed_eq ((coord K).hom.continuous.comp f.continuous) continuous_const)
  exact ⟨x, proj_ext _ _ hx⟩

lemma lift_profinite {d : ℕ} (K : FiniteIndexNormalSubgroup (F d))
    (f : F d →* (F d ⧸ K.toSubgroup)) (hf : Function.Surjective f) :
    ∃ a : P d →ₜ* P d, Function.Surjective a ∧ ∀ x : F d, proj K (a (unitMap d x)) = f x := by
  haveI : Nonempty (FiniteIndexNormalSubgroup (F d)) := ⟨K⟩
  let S (J : FiniteIndexNormalSubgroup (F d)) : Set (Fin d → P d) :=
    {g | Function.Surjective (FreeGroup.lift fun i => proj J (g i)) ∧ ∀ i, proj K (g i) = f (FreeGroup.of i)}
  obtain ⟨g,hg⟩ := compact_directed S (by
    intro J L
    exact ⟨J ⊓ L, fun _ h => ⟨lift_proj_mono inf_le_left _ h.1, h.2⟩,
      fun _ h => ⟨lift_proj_mono inf_le_right _ h.1, h.2⟩⟩) (by
    intro J
    let L := J ⊓ K
    let h : L ≤ K := inf_le_right
    obtain ⟨g,hg,he⟩ := gaschutz (transQ h) (QuotientGroup.mk' L.toSubgroup) f
      (QuotientGroup.mk'_surjective _) (transQ_surj h) hf
    choose z hz using fun i : Fin d => proj_surj L (g (FreeGroup.of i))
    have hgz : (FreeGroup.lift fun i => proj L (z i)) = g := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [FreeGroup.lift_apply_of] using hz i
    refine ⟨z, lift_proj_mono (show L ≤ J from inf_le_left) _ (hgz.symm ▸ hg), ?_⟩
    intro i
    rw [← proj_trans h, hz]
    exact DFunLike.congr_fun he (FreeGroup.of i)) (by
    intro J
    let U : Set (Fin d → Disc (F d ⧸ J.toSubgroup)) :=
      {g | Function.Surjective (FreeGroup.lift g : F d →* (F d ⧸ J.toSubgroup))}
    let V : Set (Fin d → Disc (F d ⧸ K.toSubgroup)) := {g | ∀ i, g i = f (FreeGroup.of i)}
    have hJ : Continuous (fun g : Fin d → P d => fun i => (coord J).hom (g i)) :=
      continuous_pi fun i => (coord J).hom.continuous.comp (continuous_apply i)
    have hK : Continuous (fun g : Fin d → P d => fun i => (coord K).hom (g i)) :=
      continuous_pi fun i => (coord K).hom.continuous.comp (continuous_apply i)
    exact ((isClosed_discrete U).preimage hJ).inter ((isClosed_discrete V).preimage hK))
  let a := (extend (FreeGroup.lift g)).hom
  have hgen i : a (unitMap d (FreeGroup.of i)) = g i := by
    simp only [a, extend_eta, FreeGroup.lift_apply_of]
  have he (J : FiniteIndexNormalSubgroup (F d)) :
      ((proj J).comp a.toMonoidHom).comp (unitMap d) = FreeGroup.lift (fun i => proj J (g i)) := by
    apply FreeGroup.ext_hom
    intro i
    change proj J (a (unitMap d (FreeGroup.of i))) = _
    rw [FreeGroup.lift_apply_of, hgen]
  refine ⟨a, surj_coords fun J y => ?_, ?_⟩
  · obtain ⟨w,hw⟩ := (hg J).1 y
    exact ⟨unitMap d w, (DFunLike.congr_fun (he J) w).trans hw⟩
  · have h : FreeGroup.lift (fun i => proj K (g i)) = f := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [FreeGroup.lift_apply_of] using (hg K).2 i
    exact DFunLike.congr_fun ((he K).trans h)

lemma comp_dense {d : ℕ} : DenseRange (unitMap d) := denseRange (GrpCat.of (F d))

lemma comp_closure {d : ℕ} {T : Type} [Group T] [TopologicalSpace T] [DiscreteTopology T]
    (f : P d →ₜ* T) :
    closure (unitMap d '' (((f.toMonoidHom.comp (unitMap d)).ker : Subgroup (F d)) : Set (F d))) =
      {x | f x = 1} := by
  let U : Set (P d) := f ⁻¹' {1}
  have ho : IsOpen U := (isOpen_discrete _).preimage f.continuous
  have hc : IsClosed U := isClosed_singleton.preimage f.continuous
  change closure (unitMap d '' ((unitMap d) ⁻¹' U)) = U
  exact (closure_minimal (Set.image_preimage_subset _ _) hc).antisymm
    (comp_dense.subset_closure_image_preimage_of_isOpen ho)

lemma coord_closure {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) :
    closure (unitMap d '' (K : Set (F d))) = {x | (coord K).hom x = 1} := by
  have he : ((proj K).comp (unitMap d)).ker = K.toSubgroup := by
    ext x
    change (proj K (unitMap d x) = 1) ↔ x ∈ K.toSubgroup
    rw [proj_eta]
    exact QuotientGroup.eq_one_iff x
  have hh := comp_closure (coord K).hom
  change closure (unitMap d '' (((proj K).comp (unitMap d)).ker : Set (F d))) = _ at hh
  rw [he] at hh
  exact hh

lemma p_surj_discrete {d : ℕ} {T : Type} [TopologicalSpace T] [DiscreteTopology T]
    {f : P d → T} (hc : Continuous f) (hs : Function.Surjective f) : Function.Surjective (f ∘ unitMap d) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have ho : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete _).preimage hc
  have hd : Dense (Set.range (unitMap d)) := comp_dense
  obtain ⟨_, hy, z, rfl⟩ := hd.inter_open_nonempty _ ho ⟨x, rfl⟩
  exact ⟨z, hy⟩

lemma comp_eq_gen {d : ℕ} {T : Type} [Group T] [TopologicalSpace T] [T2Space T]
    {f g : P d →ₜ* T} (h : ∀ i, f (unitMap d (FreeGroup.of i)) = g (unitMap d (FreeGroup.of i))) : f = g := by
  have he : f.toMonoidHom.comp (unitMap d) = g.toMonoidHom.comp (unitMap d) := FreeGroup.ext_hom _ _ h
  ext x
  exact congrFun (comp_dense.equalizer f.continuous g.continuous (funext (DFunLike.congr_fun he))) x

lemma hopf {d : ℕ} (f : P d →ₜ* P d) (hf : Function.Surjective f) : Function.Injective f := by
  intro x y h
  apply proj_ext
  intro K
  let T := Disc (F d ⧸ K.toSubgroup)
  haveI : Finite (P d →ₜ* T) := Finite.of_injective (fun (g : P d →ₜ* T) (i : Fin d) => g (unitMap d (FreeGroup.of i)))
    (fun _ _ h => comp_eq_gen (congrFun h))
  let op : (P d →ₜ* T) → (P d →ₜ* T) := fun g => g.comp f
  have hi : Function.Injective op := by
    intro g k he
    ext z
    obtain ⟨w,rfl⟩ := hf z
    exact DFunLike.congr_fun he w
  obtain ⟨g,hg⟩ := (Finite.injective_iff_surjective.mp hi) (coord K).hom
  exact (DFunLike.congr_fun hg x).symm.trans ((congrArg g h).trans (DFunLike.congr_fun hg y))

lemma invariant_test {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) :
    Invariant K ↔ ∀ f : F d →* (F d ⧸ K.toSubgroup), Function.Surjective f → f.ker = K.toSubgroup := by
  constructor
  · intro h f hf
    obtain ⟨a,ha,he⟩ := lift_profinite K f hf
    let e : P d ≃* P d := MulEquiv.ofBijective a.toMonoidHom ⟨hopf a ha, ha⟩
    let j := a.continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
    let b : P d ≃ₜ* P d := ⟨e, a.continuous, j.symm.continuous⟩
    ext x
    have hh := h b (unitMap d x)
    rw [coord_closure] at hh
    change (proj K (a (unitMap d x)) = 1) ↔ (proj K (unitMap d x) = 1) at hh
    rw [he, proj_eta] at hh
    exact hh.trans (QuotientGroup.eq_one_iff x)
  · intro h a x
    let e : P d →ₜ* P d := ⟨a.toMulEquiv.toMonoidHom, a.continuous⟩
    let f := (coord K).hom.comp e
    have hf : Function.Surjective (f.toMonoidHom.comp (unitMap d)) :=
      p_surj_discrete f.continuous ((proj_surj K).comp a.surjective)
    have hk : (f.toMonoidHom.comp (unitMap d)).ker = K.toSubgroup := h _ hf
    have he := comp_closure f
    rw [hk] at he
    calc
      a x ∈ closure (unitMap d '' (K : Set (F d))) ↔ (coord K).hom (a x) = 1 := by rw [coord_closure] <;> rfl
      _ ↔ x ∈ closure (unitMap d '' (K : Set (F d))) := by
        change (f x = 1) ↔ x ∈ closure (unitMap d '' (K.toSubgroup : Set (F d)))
        rw [he] <;> rfl

abbrev gx : F 2 := FreeGroup.of 0
abbrev gy : F 2 := FreeGroup.of 1

def exps : F 2 →* Multiplicative (Fin 2 → ℤ) := FreeGroup.lift fun i => Multiplicative.ofAdd fun j => if i=j then 1 else 0

def abel {A : Type} [AddCommGroup A] (x y : A) : Multiplicative (Fin 2 → ℤ) →* Multiplicative A where
  toFun z := Multiplicative.ofAdd (z.toAdd 0 • x + z.toAdd 1 • y)
  map_one' := by change (0 : ℤ) • x + (0 : ℤ) • y = 0; simp
  map_mul' a b := by
    change (a.toAdd 0 + b.toAdd 0) • x + (a.toAdd 1 + b.toAdd 1) • y =
      (a.toAdd 0 • x + a.toAdd 1 • y) + (b.toAdd 0 • x + b.toAdd 1 • y)
    simp only [add_zsmul]
    abel

@[simp] lemma exps_of (i j : Fin 2) : (exps (FreeGroup.of i)).toAdd j = if i = j then 1 else 0 := by simp [exps]

lemma abel_eval {A : Type} [AddCommGroup A] (f : F 2 →* Multiplicative A) (w : F 2) :
    (f w).toAdd = (exps w).toAdd 0 • (f gx).toAdd + (exps w).toAdd 1 • (f gy).toAdd := by
  have h : f = (abel (f gx).toAdd (f gy).toAdd).comp exps := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change f gx = Multiplicative.ofAdd ((exps gx).toAdd 0 • (f gx).toAdd + (exps gx).toAdd 1 • (f gy).toAdd)
      simp
    · change f gy = Multiplicative.ofAdd ((exps gy).toAdd 0 • (f gx).toAdd + (exps gy).toAdd 1 • (f gy).toAdd)
      simp
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

def exmat (a : F 2 →* F 2) : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (exps (a (FreeGroup.of j))).toAdd i

def exdet (a : F 2 →* F 2) : ℤ := exmat a 0 0 * exmat a 1 1 - exmat a 1 0 * exmat a 0 1

lemma exdet_aut (a : F 2 ≃* F 2) : exdet a.toMonoidHom = 1 ∨ exdet a.toMonoidHom = -1 := by
  have he : exmat a.toMonoidHom * exmat a.symm.toMonoidHom = 1 := by
    ext i j
    have h := congrFun (abel_eval (exps.comp a.toMonoidHom) (a.symm (FreeGroup.of j))) i
    have h' : (if j = i then (1 : ℤ) else 0) =
        exmat a.symm.toMonoidHom 0 j * exmat a.toMonoidHom i 0 +
        exmat a.symm.toMonoidHom 1 j * exmat a.toMonoidHom i 1 := by
      simpa [exmat, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] using h
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    simpa only [eq_comm, mul_comm] using h'.symm
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at h
  have h₁ : (exmat a.toMonoidHom).det = exdet a.toMonoidHom := by
    rw [Matrix.det_fin_two, exdet, mul_comm (exmat a.toMonoidHom 1 0)]
  rw [h₁] at h
  have h₂ : IsUnit (exdet a.toMonoidHom) := isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  exact Int.isUnit_iff.mp h₂

def sqFirst : F 2 →* F 2 := FreeGroup.lift fun i => if i = 0 then gx ^ 2 else gy

lemma exdet_sq : exdet sqFirst = 2 := by
  have hgx : sqFirst gx = gx ^ 2 := by simp [sqFirst]
  have hgy : sqFirst gy = gy := by simp [sqFirst]
  simp [exdet, exmat, hgx, hgy]

def gc {G : Type} [Group G] (x y : G) : G := x*y*x⁻¹*y⁻¹

def ww {G : Type} [Group G] (x y : G) : G := let c := gc x y; c ^ 7 * gc (gc x c) (gc y c)

lemma map_ww {G H : Type} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (ww x y) = ww (f x) (f y) := by simp [ww, gc]

structure Heis where
  x : ZMod 49
  y : ZMod 49
  z : ZMod 49

lemma Heis.ext' {g h : Heis} (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g; cases h; congr

instance : Finite Heis := Finite.of_injective (fun g : Heis => (g.x,g.y,g.z)) (by
  intro g h he
  exact Heis.ext' (congrArg Prod.fst he) (congrArg (fun t => t.2.1) he) (congrArg (fun t => t.2.2) he))

def heMul (g h : Heis) : Heis := ⟨g.x+h.x, g.y+h.y, g.z+h.z+g.x*h.y-g.y*h.x⟩
def heNeg (g : Heis) : Heis := ⟨-g.x,-g.y,-g.z⟩

instance : Group Heis where
  one := ⟨0,0,0⟩
  mul := heMul
  inv := heNeg
  mul_assoc a b c := by
    change heMul (heMul a b) c = heMul a (heMul b c)
    apply Heis.ext' <;> dsimp [heMul] <;> ring
  one_mul a := by change heMul ⟨0,0,0⟩ a = a; apply Heis.ext' <;> simp [heMul]
  mul_one a := by change heMul a ⟨0,0,0⟩ = a; apply Heis.ext' <;> simp [heMul]
  inv_mul_cancel a := by
    change heMul (heNeg a) a = ⟨0,0,0⟩
    apply Heis.ext' <;> dsimp [heMul, heNeg] <;> ring

lemma he_pow (g : Heis) (m : ℕ) : g ^ m = ⟨m*g.x,m*g.y,m*g.z⟩ := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ m ih => rw [pow_succ, ih]; change heMul _ g = _; apply Heis.ext' <;> simp only [heMul, Nat.cast_succ] <;> ring

lemma he_pow49 (g : Heis) : g ^ 49 = 1 := by
  rw [he_pow]
  have h : ((49 : ℕ) : ZMod 49) = 0 := by decide
  simp only [h, zero_mul]
  rfl

lemma he_comm (g h : Heis) : gc g h = ⟨0,0,2*(g.x*h.y-g.y*h.x)⟩ := by
  change heMul (heMul (heMul g h) (heNeg g)) (heNeg h) = _
  apply Heis.ext' <;> dsimp [heMul, heNeg] <;> ring

lemma he_ww (g h : Heis) : ww g h = ⟨0,0,14*(g.x*h.y-g.y*h.x)⟩ := by
  unfold ww
  dsimp only
  rw [he_pow, he_comm (gc g (gc g h)), he_comm g h, he_comm, he_comm]
  change heMul _ _ = _
  apply Heis.ext' <;> dsimp [heMul] <;> ring

lemma he_center (t : ZMod 49) (g : Heis) : (⟨0,0,t⟩ : Heis) * g = g * ⟨0,0,t⟩ := by
  change heMul _ _ = heMul _ _
  apply Heis.ext' <;> dsimp [heMul] <;> ring

def repH : F 2 →* Heis := FreeGroup.lift fun i => if i = 0 then ⟨1,0,0⟩ else ⟨0,1,0⟩

def hxH : Heis →* Multiplicative (ZMod 49) := ⟨⟨fun g => Multiplicative.ofAdd g.x, rfl⟩, fun _ _ => rfl⟩
def hyH : Heis →* Multiplicative (ZMod 49) := ⟨⟨fun g => Multiplicative.ofAdd g.y, rfl⟩, fun _ _ => rfl⟩

lemma repH_x (w : F 2) : (repH w).x = ((exps w).toAdd 0 : ZMod 49) := by
  have h := abel_eval (hxH.comp repH) w
  change (repH w).x = (exps w).toAdd 0 • (repH gx).x + (exps w).toAdd 1 • (repH gy).x at h
  simpa [repH, ← Int.cast_smul_eq_zsmul, smul_eq_mul] using h

lemma repH_y (w : F 2) : (repH w).y = ((exps w).toAdd 1 : ZMod 49) := by
  have h := abel_eval (hyH.comp repH) w
  change (repH w).y = (exps w).toAdd 0 • (repH gx).y + (exps w).toAdd 1 • (repH gy).y at h
  simpa [repH, ← Int.cast_smul_eq_zsmul, smul_eq_mul] using h

lemma repH_ww (a : F 2 →* F 2) :
    ww (repH (a gx)) (repH (a gy)) = ⟨0,0,14*(exdet a : ZMod 49)⟩ := by
  rw [he_ww, repH_x, repH_x, repH_y, repH_y]
  simp only [exdet, exmat, Int.cast_sub, Int.cast_mul]

open Matrix

abbrev M7 := Matrix (Fin 7) (Fin 7) (ZMod 7)
def Band (k : ℕ) (A : M7) : Prop := ∀ i j : Fin 7, j.val < i.val + k → A i j = 0

lemma band_down {a b : ℕ} {A : M7} (h : Band b A) (hab : a ≤ b) : Band a A := fun i j hij => h i j (by omega)
lemma band_zero (k : ℕ) : Band k (0 : M7) := fun _ _ _ => rfl
lemma band_eq_zero {k : ℕ} {A : M7} (h : Band k A) (hk : 7 ≤ k) : A = 0 := by
  ext i j
  exact h i j (by have := j.isLt; omega)
lemma band_add {k : ℕ} {A B : M7} (hA : Band k A) (hB : Band k B) : Band k (A+B) := by
  intro i j h
  simp [hA i j h, hB i j h]
lemma band_sub {k : ℕ} {A B : M7} (hA : Band k A) (hB : Band k B) : Band k (A-B) := by
  intro i j h
  simp [hA i j h, hB i j h]
lemma band_smul {k : ℕ} {A : M7} (t : ZMod 7) (hA : Band k A) : Band k (t • A) := by
  intro i j h
  simp [hA i j h]
lemma band_mul {a b : ℕ} {A B : M7} (hA : Band a A) (hB : Band b B) : Band (a+b) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val < i.val + a
  · rw [hA i t ht, zero_mul]
  · rw [hB t j (by omega), mul_zero]
lemma band_pow {a : ℕ} {A : M7} (hA : Band a A) (m : ℕ) : Band (m*a) (A^m) := by
  induction m with
  | zero =>
    intro i j h
    have hn : i ≠ j := fun he => by subst j; omega
    simpa using Matrix.one_apply_ne hn
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact band_mul ih hA

def delta (x : M7ˣ) : M7 := (x : M7) - 1
lemma val_delta (x : M7ˣ) : (x : M7) = 1 + delta x := by simp [delta]
lemma delta_one : delta (1 : M7ˣ) = 0 := by simp [delta]
lemma delta_mul (x y : M7ˣ) : delta (x*y) = delta x + delta y + delta x * delta y := by
  unfold delta
  rw [Units.val_mul]
  noncomm_ring
lemma delta_inj : Function.Injective delta := by
  intro x y h
  apply Units.ext
  rw [val_delta x, val_delta y, h]
lemma delta_power_band {x : M7ˣ} (hx : Band 1 (delta x)) (m : ℕ) : Band 1 (delta (x^m)) := by
  induction m with
  | zero => simpa [delta_one] using band_zero 1
  | succ m ih =>
    rw [pow_succ, delta_mul]
    exact band_add (band_add ih hx) (band_down (band_mul ih hx) (by decide))

def UT : Subgroup M7ˣ where
  carrier := {x | Band 1 (delta x)}
  one_mem' := by change Band 1 (delta 1); rw [delta_one]; exact band_zero 1
  mul_mem' := by
    intro x y hx hy
    change Band 1 (delta (x*y))
    rw [delta_mul]
    exact band_add (band_add hx hy) (band_down (band_mul hx hy) (by decide))
  inv_mem' := by
    intro x hx
    have hn := orderOf_pos x
    have he : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hn, pow_orderOf_eq_one]
    change Band 1 (delta x⁻¹)
    rw [← he]
    exact delta_power_band hx _

abbrev D7 (x : UT) := delta x.val

noncomputable def utOf (A : M7) (h : Band 1 A) : UT := by
  have hn : IsNilpotent A := ⟨7, band_eq_zero (band_pow h 7) (by decide)⟩
  let u := hn.isUnit_one_add
  refine ⟨u.unit, ?_⟩
  change Band 1 (delta u.unit)
  simpa only [delta, IsUnit.unit_spec, add_sub_cancel_left] using h
lemma utOf_delta (A : M7) (h : Band 1 A) : D7 (utOf A h) = A := by simp [utOf, delta, IsUnit.unit_spec]
lemma D7_inj : Function.Injective D7 := fun _ _ h => Subtype.ext (delta_inj h)

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
lemma ut7_exp (x : UT) : x ^ 7 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change x.val.val ^ 7 = 1
  have h : (delta x.val)^7 = 0 := band_eq_zero (band_pow x.property 7) (by decide)
  rw [val_delta x.val, add_pow_char_of_commute 7 (Commute.one_left _), one_pow, h, add_zero]

lemma top_comm (x y : UT) (hx : Band 6 (D7 x)) : x*y = y*x := by
  apply D7_inj
  change delta (x.val*y.val) = delta (y.val*x.val)
  rw [delta_mul, delta_mul, band_eq_zero (band_mul hx (show Band 1 (D7 y) from y.property)) (by decide),
    band_eq_zero (band_mul (show Band 1 (D7 y) from y.property) hx) (by decide), add_zero, add_zero, add_comm]

lemma top_pow (x : UT) (hx : Band 6 (D7 x)) (m : ℕ) : D7 (x^m) = (m : ZMod 7) • D7 x := by
  induction m with
  | zero => change delta (1 : M7ˣ) = (0 : ZMod 7) • _; simp [delta]
  | succ m ih =>
    rw [pow_succ]
    change delta ((x^m).val * x.val) = _
    rw [delta_mul]
    change D7 (x^m) + D7 x + D7 (x^m) * D7 x = _
    rw [ih, smul_mul_assoc, band_eq_zero (band_mul hx hx) (by decide), smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]

def br (A B : M7) := A*B-B*A

lemma br_band {a b : ℕ} {A B : M7} (hA : Band a A) (hB : Band b B) : Band (a+b) (br A B) :=
  band_sub (band_mul hA hB) (by simpa only [Nat.add_comm b a] using band_mul hB hA)

lemma delta_comm (x y : M7ˣ) : delta (gc x y) = br (delta x) (delta y) * (x⁻¹ : M7ˣ).val * (y⁻¹ : M7ˣ).val := by
  have hb : br (delta x) (delta y) = x.val*y.val-y.val*x.val := by unfold br delta; noncomm_ring
  change (gc x y).val - 1 = _
  rw [hb]
  have he : y.val*x.val*(x⁻¹ : M7ˣ).val*(y⁻¹ : M7ˣ).val = 1 := by
    rw [mul_assoc y.val, Units.mul_inv, mul_one, Units.mul_inv]
  simp only [gc, Units.val_mul, sub_mul, he]

lemma comm_approx {r s : ℕ} {x y : UT} {A B : M7}
    (hx : Band r (D7 x)) (hy : Band s (D7 y)) (hA : Band r A)
    (hxA : Band (r+1) (D7 x-A)) (hyB : Band (s+1) (D7 y-B)) :
    Band (r+s) (D7 (gc x y)) ∧ Band (r+s+1) (D7 (gc x y)-br A B) := by
  have hh := br_band hx hy
  have hb : Band (r+s+1) (br (D7 x) (D7 y)-br A B) := by
    have e : br (D7 x) (D7 y) - br A B = br (D7 x - A) (D7 y) + br A (D7 y-B) := by unfold br; noncomm_ring
    rw [e]
    apply band_add
    · simpa only [Nat.add_right_comm r 1 s] using br_band hxA hy
    · simpa only [Nat.add_assoc] using br_band hA hyB
  have h' : Band (r+s+1) (D7 (gc x y)-br (D7 x) (D7 y)) := by
    have hxi : Band 1 (delta (x⁻¹ : UT).val) := (x⁻¹ : UT).property
    have hyi : Band 1 (delta (y⁻¹ : UT).val) := (y⁻¹ : UT).property
    have e := delta_comm x.val y.val
    rw [val_delta x.val⁻¹, val_delta y.val⁻¹] at e
    change Band (r+s+1) (delta (gc x.val y.val)-br (D7 x) (D7 y))
    rw [e]
    have he : br (D7 x) (D7 y) * (1 + delta x.val⁻¹) * (1 + delta y.val⁻¹) - br (D7 x) (D7 y) =
        br (D7 x) (D7 y) * delta x.val⁻¹ + br (D7 x) (D7 y) * delta y.val⁻¹ +
        br (D7 x) (D7 y) * delta x.val⁻¹ * delta y.val⁻¹ := by noncomm_ring
    rw [he]
    exact band_add (band_add (band_mul hh hxi) (band_mul hh hyi))
      (band_down (band_mul (band_mul hh hxi) hyi) (by omega))
  constructor
  · have e : D7 (gc x y) = (D7 (gc x y)-br (D7 x) (D7 y)) + br (D7 x) (D7 y) := by abel
    rw [e]
    exact band_add (band_down h' (by omega)) hh
  · have e : D7 (gc x y) - br A B = (D7 (gc x y)-br (D7 x) (D7 y)) + (br (D7 x) (D7 y)-br A B) := by abel
    rw [e]
    exact band_add h' hb

lemma br_lin (A B : M7) (a b c d : ZMod 7) : br (a • A + b • B) (c • A + d • B) = (a*d-b*c) • br A B := by
  simp only [br, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module
lemma br_sl (A B : M7) (t : ZMod 7) : br (t • A) B = t • br A B := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]
lemma br_sr (A B : M7) (t : ZMod 7) : br A (t • B) = t • br A B := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]
lemma br_al (A B C : M7) : br (A+B) C = br A C + br B C := by simp only [br, add_mul, mul_add]; abel

def X7 : M7 := fun i j => if j.val = i.val+1 ∧ (i.val = 0 ∨ i.val = 1 ∨ i.val = 4) then 1 else 0
def Y7 : M7 := fun i j => if j.val = i.val+1 ∧ (i.val = 2 ∨ i.val = 3 ∨ i.val = 5) then 1 else 0
lemma X7_band : Band 1 X7 := by intro i j h; unfold X7; split <;> simp_all
lemma Y7_band : Band 1 Y7 := by intro i j h; unfold Y7; split <;> simp_all

def C7 := br X7 Y7
def U7 := br X7 C7
def V7 := br Y7 C7
def Q7 := br U7 V7
lemma Q7_band : Band 6 Q7 := br_band (br_band X7_band (br_band X7_band Y7_band)) (br_band Y7_band (br_band X7_band Y7_band))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma Q7_eval : Q7 0 6 = 2 := by decide

set_option maxHeartbeats 2000000 in
lemma br_triple (a b c d : ZMod 7) :
    let A := a • X7 + b • Y7
    let B := c • X7 + d • Y7
    let E := br A B
    br (br A E) (br B E) = (a*d-b*c)^3 • Q7 := by
  dsimp only
  rw [br_lin X7 Y7 a b c d]
  let t := a*d-b*c
  have h (r s : ZMod 7) : br (r • X7 + s • Y7) (t • C7) = t • (r • U7 + s • V7) := by
    rw [br_sr, br_al, br_sl, br_sl]
    rfl
  calc
    _ = br (t • (a • U7 + b • V7)) (t • (c • U7 + d • V7)) := congrArg₂ br (h a b) (h c d)
    _ = t • (t • (t • Q7)) := by
      rw [br_sl, br_sr]
      exact congrArg (fun W : M7 => t • (t • W)) (br_lin U7 V7 a b c d)
    _ = _ := by
      rw [smul_smul, smul_smul]
      change (t*t*t) • Q7 = t^3 • Q7
      rw [pow_succ t 2, pow_two]

noncomputable def repU : F 2 →* UT := FreeGroup.lift fun i => if i = 0 then utOf X7 X7_band else utOf Y7 Y7_band

def entryHom {i j : Fin 7} (h : j.val < i.val+2) : UT →* Multiplicative (ZMod 7) where
  toFun x := Multiplicative.ofAdd (D7 x i j)
  map_one' := by change delta (1 : M7ˣ) i j = 0; simp [delta]
  map_mul' x y := by
    change delta (x.val*y.val) i j = delta x.val i j + delta y.val i j
    rw [delta_mul]
    simp [band_mul x.property y.property i j h]

lemma repU_lin (w : F 2) :
    let A := ((exps w).toAdd 0 : ZMod 7) • X7 + ((exps w).toAdd 1 : ZMod 7) • Y7
    Band 1 A ∧ Band 2 (D7 (repU w)-A) := by
  constructor
  · exact band_add (band_smul _ X7_band) (band_smul _ Y7_band)
  · intro i j hij
    have h := abel_eval ((entryHom hij).comp repU) w
    change D7 (repU w) i j = (exps w).toAdd 0 • D7 (repU gx) i j + (exps w).toAdd 1 • D7 (repU gy) i j at h
    have hx : D7 (repU gx) = X7 := by simp [repU, utOf_delta]
    have hy : D7 (repU gy) = Y7 := by simp [repU, utOf_delta]
    rw [hx, hy] at h
    rw [Matrix.sub_apply, sub_eq_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simpa only [Int.cast_smul_eq_zsmul] using h

lemma repU_ww (a : F 2 →* F 2) :
    D7 (ww (repU (a gx)) (repU (a gy))) = (exdet a : ZMod 7)^3 • Q7 := by
  let x := repU (a gx)
  let y := repU (a gy)
  let A := ((exps (a gx)).toAdd 0 : ZMod 7) • X7 + ((exps (a gx)).toAdd 1 : ZMod 7) • Y7
  let B := ((exps (a gy)).toAdd 0 : ZMod 7) • X7 + ((exps (a gy)).toAdd 1 : ZMod 7) • Y7
  have hA : Band 1 A ∧ Band 2 (D7 x-A) := repU_lin (a gx)
  have hB : Band 1 B ∧ Band 2 (D7 y-B) := repU_lin (a gy)
  have hc := comm_approx x.property y.property hA.1 hA.2 hB.2
  have hC := br_band hA.1 hB.1
  have hu := comm_approx x.property hc.1 hA.1 hA.2 hc.2
  have hv := comm_approx y.property hc.1 hB.1 hB.2 hc.2
  have h := comm_approx hu.1 hv.1 (br_band hA.1 hC) hu.2 hv.2
  change D7 (ww x y) = _
  unfold ww
  dsimp only
  rw [ut7_exp, one_mul]
  calc
    _ = br (br A (br A B)) (br B (br A B)) := sub_eq_zero.mp (band_eq_zero h.2 (by decide))
    _ = _ := by
      simp only [exdet, Int.cast_sub, Int.cast_mul]
      exact br_triple _ _ _ _

section
variable {U : Type} [Group U] (b : U)

def base : Heis × U := (⟨0,0,14⟩, b)
def diagonal : Subgroup (Heis × U) := Subgroup.zpowers (base b)

lemma diagonal_normal (hb : b ∈ Subgroup.center U) : (diagonal b).Normal := by
  constructor
  intro c hc g
  obtain ⟨m, rfl⟩ := hc
  have hbase : Commute g (base b) :=
    Prod.ext (he_center 14 g.1).symm (Subgroup.mem_center_iff.mp hb g.2)
  change g * base b ^ m * g⁻¹ ∈ diagonal b
  rw [(hbase.zpow_right m).eq, mul_assoc, mul_inv_cancel, mul_one]
  exact ⟨m,rfl⟩

lemma base_pow7 (hb : b^7 = 1) : (base b)^7 = 1 := by
  apply Prod.ext
  · change (⟨0,0,14⟩ : Heis)^7 = 1
    rw [he_pow]
    exact Heis.ext' (by decide) (by decide) (by decide)
  · exact hb

lemma base_order (hb : b^7 = 1) : orderOf (base b) = 7 := by
  apply orderOf_eq_prime (base_pow7 b hb)
  intro h
  have hh := congrArg (fun g : Heis × U => g.1.z) h
  exact (by decide : (14 : ZMod 49) ≠ 0) hh

lemma not_diag [Finite U] (hb : b^7 = 1) (c : U) (hc : c ≠ b^2) : (⟨0,0,28⟩, c) ∉ diagonal b := by
  classical
  intro h
  obtain ⟨m, hm, he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  have hm' : m < 7 := by simpa only [base_order b hb, Finset.mem_range] using hm
  have hh := congrArg (fun g : Heis × U => g.1.z) he
  change ((⟨0,0,14⟩ : Heis)^m).z = 28 at hh
  rw [he_pow] at hh
  have sm : ∀ i : Fin 7, (i.val : ZMod 49)*14 = 28 → i.val = 2 := by decide
  have hr : m = 2 := sm ⟨m,hm'⟩ hh
  exact hc ((congrArg Prod.snd he).symm.trans (congrArg (fun m : ℕ => b^m) hr))

end

noncomputable def b0 : UT := utOf Q7 (band_down Q7_band (by decide))
lemma b0_eq : D7 b0 = Q7 := utOf_delta _ _
lemma b0_band : Band 6 (D7 b0) := b0_eq.symm ▸ Q7_band

noncomputable abbrev diag7 : Subgroup (Heis × UT) := diagonal b0
instance : diag7.Normal := diagonal_normal b0 (Subgroup.mem_center_iff.mpr fun g => (top_comm b0 g b0_band).symm)

noncomputable def repBoth : F 2 →* (Heis × UT) := repH.prod repU
abbrev W : F 2 := ww gx gy

lemma repsH (a : F 2 →* F 2) : (repBoth (a W)).1 = ⟨0,0,14*(exdet a : ZMod 49)⟩ :=
  (map_ww (repH.comp a) gx gy).trans (repH_ww a)

lemma repsU (a : F 2 →* F 2) : D7 (repBoth (a W)).2 = (exdet a : ZMod 7)^3 • Q7 :=
  (congrArg D7 (map_ww (repU.comp a) gx gy)).trans (repU_ww a)

lemma rep_pow_eq (a : F 2 →* F 2) (m : ℕ) (h₁ : 14 * (exdet a : ZMod 49) = (m : ZMod 49)*14)
    (h₂ : (exdet a : ZMod 7)^3 = (m : ZMod 7)) : repBoth (a W) = (base b0)^m := by
  apply Prod.ext
  · change (repBoth (a W)).1 = (⟨0,0,14⟩ : Heis)^m
    rw [repsH, he_pow, h₁]
    simp
  · apply D7_inj
    change D7 (repBoth (a W)).2 = D7 (b0^m)
    rw [repsU, top_pow _ b0_band, b0_eq, h₂]

noncomputable def witnessMap : F 2 →* ((Heis × UT) ⧸ diag7) := (QuotientGroup.mk' diag7).comp repBoth

lemma witness_aut (a : F 2 ≃* F 2) : witnessMap (a W) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  have hm (m : ℕ) (h : repBoth (a W) = (base b0)^m) : repBoth (a W) ∈ diag7 :=
    ⟨(m : ℤ), by simpa only [zpow_natCast] using h.symm⟩
  rcases exdet_aut a with h | h
  · exact hm 1 (rep_pow_eq a.toMonoidHom 1 (by rw [h]; decide) (by rw [h]; decide))
  · exact hm 6 (rep_pow_eq a.toMonoidHom 6 (by rw [h]; decide) (by rw [h]; decide))

lemma witness_sq : witnessMap (sqFirst W) ≠ 1 := by
  let c := (repBoth (sqFirst W)).2
  have hp : repBoth (sqFirst W) = (⟨0,0,28⟩, c) := by
    apply Prod.ext
    · rw [repsH, exdet_sq]
      exact Heis.ext' (by decide) (by decide) (by decide)
    · rfl
  have hc : c ≠ b0^2 := by
    intro h
    have hh : D7 c = D7 (b0^2) := congrArg D7 h
    change D7 (repBoth (sqFirst W)).2 = _ at hh
    rw [repsU, exdet_sq, top_pow _ b0_band, b0_eq] at hh
    have he := congrArg (fun A : M7 => A 0 6) hh
    have hz : ((2 : ℤ) : ZMod 7)^3 * 2 = ((2 : ℕ) : ZMod 7) * 2 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, Q7_eval] using he
    exact (by decide : ¬ (((2 : ℤ) : ZMod 7)^3 * 2 = ((2 : ℕ) : ZMod 7) * 2)) hz
  intro h
  have hm : repBoth (sqFirst W) ∈ diag7 := (QuotientGroup.eq_one_iff _).mp h
  rw [hp] at hm
  exact not_diag b0 (ut7_exp b0) c hc hm

lemma witness_exp (z : (Heis × UT) ⧸ diag7) : z^49 = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective diag7 z
  rw [← map_pow]
  have he : g^49 = 1 := Prod.ext (he_pow49 g.1) (by change g.2^(7*7) = 1; rw [pow_mul, ut7_exp])
  rw [he, map_one]

instance hom_finite (d : ℕ) (H : Type) [Group H] [Finite H] : Finite (F d →* H) :=
  Finite.of_injective (fun f (i : Fin d) => f (FreeGroup.of i)) (fun f g h => FreeGroup.ext_hom f g (congrFun h))

def autCore {H : Type} [Group H] (f : F 2 →* H) : Subgroup (F 2) :=
  ⨅ g : {g : F 2 →* H // ∃ a : F 2 ≃* F 2, g = f.comp a.toMonoidHom}, g.val.ker

lemma mem_autCore {H : Type} [Group H] (f : F 2 →* H) (x : F 2) :
    x ∈ autCore f ↔ ∀ a : F 2 ≃* F 2, f (a x) = 1 := by
  rw [autCore, Subgroup.mem_iInf]
  exact ⟨fun h a => h ⟨f.comp a.toMonoidHom,a,rfl⟩, fun h ⟨_,a,rfl⟩ => h a⟩

instance autCore_char {H : Type} [Group H] (f : F 2 →* H) : (autCore f).Characteristic where
  fixed a := by
    ext x
    change a x ∈ autCore f ↔ x ∈ autCore f
    simp only [mem_autCore]
    refine ⟨fun h b => ?_, fun h b => h (a.trans b)⟩
    simpa only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] using h (a.symm.trans b)

instance autCore_index {H : Type} [Group H] [Finite H] (f : F 2 →* H) : (autCore f).FiniteIndex := by
  unfold autCore
  apply Subgroup.finiteIndex_iInf
  intro g
  exact Subgroup.finiteIndex_ker g.val

lemma sqFirst_surj (K : FiniteIndexNormalSubgroup (F 2))
    (h : ∀ x : F 2, x ^ 49 ∈ K.toSubgroup) :
    Function.Surjective ((QuotientGroup.mk' K.toSubgroup).comp sqFirst) := by
  let q := QuotientGroup.mk' K.toSubgroup
  let f := q.comp sqFirst
  have hqx : (q gx)^49 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h gx)
  have hx : f gx = (q gx)^2 := by change q (sqFirst gx) = _; simp [sqFirst]
  have hy : f gy = q gy := by change q (sqFirst gy) = _; simp [sqFirst]
  have hg : ∀ i : Fin 2, q (FreeGroup.of i) ∈ f.range := by
    intro i
    fin_cases i
    · change q gx ∈ f.range
      refine ⟨gx ^ 25, ?_⟩
      rw [map_pow, hx, ← pow_mul]
      change (q gx) ^ (49+1) = q gx
      rw [pow_succ, hqx, one_mul]
    · exact ⟨gy,hy⟩
  have hq : q.range ≤ f.range := by
    have he : FreeGroup.lift (fun i => q (FreeGroup.of i)) = q := by apply FreeGroup.ext_hom; intro i; simp
    rw [← he, FreeGroup.range_lift_eq_closure, Subgroup.closure_le, Set.range_subset_iff]
    exact hg
  intro y
  exact hq (QuotientGroup.mk'_surjective K.toSubgroup y)

lemma rank_two_example : ∃ K : FiniteIndexNormalSubgroup (F 2), K.toSubgroup.Characteristic ∧ ¬Invariant K := by
  let K := FiniteIndexNormalSubgroup.ofSubgroup (autCore witnessMap)
  refine ⟨K, autCore_char witnessMap, ?_⟩
  intro hK
  have hs := sqFirst_surj K (by
    intro x
    apply (mem_autCore witnessMap _).mpr
    intro a
    rw [map_pow, map_pow, witness_exp])
  have hk := (invariant_test K).mp hK _ hs
  have hw : W ∈ K.toSubgroup := (mem_autCore witnessMap W).mpr witness_aut
  rw [← hk] at hw
  have hw' : sqFirst W ∈ K.toSubgroup := (QuotientGroup.eq_one_iff _).mp hw
  exact witness_sq ((mem_autCore witnessMap _).mp hw' (MulEquiv.refl _))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_295277.main := by
  exact ⟨fun _ K _ => OMA.invariant_test K, OMA.rank_two_example⟩
