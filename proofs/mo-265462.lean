import OMAStatements.S_mo_265462

/-!
# Coalgebra quotients and tests for regularity

Source: https://mathoverflow.net/questions/265462 (Dimitri Chikhladze, CC BY-SA)
Credit: @czm111111

Related reading on codominions over fields is Chirvasitu, arXiv:2302.12870,
Theorem 2.13. We construct the test pairs directly and work over general
commutative rings for the element and character tests.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Coalgebra
open scoped TensorProduct

namespace OMA.CoalgTests

open OMA.S_mo_265462

universe u v

variable {R : Type u} [CommRing R]

lemma linear_desc {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {a : M →ₗ[R] N} {b : M →ₗ[R] P}
    (ha : Function.Surjective a) (h : LinearMap.ker a ≤ LinearMap.ker b) :
    ∃ d : N →ₗ[R] P, ∀ x, d (a x) = b x := by
  let e := a.quotKerEquivOfSurjective ha
  refine ⟨(LinearMap.ker a).liftQ b h ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
  have he : e ((LinearMap.ker a).mkQ x) = a x :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  have hs := e.symm_apply_apply ((LinearMap.ker a).mkQ x)
  rw [he] at hs
  change (LinearMap.ker a).liftQ b h (e.symm (a x)) = _
  rw [hs]
  rfl

section General

variable {W D C B : CoalgCat.{v} R}

lemma at_point {p q : W ⟶ D} (h : p = q) (x : W) : lin p x = lin q x := by rw [h]

lemma arrow_ext {f g : D ⟶ C} (h : ∀ x, lin f x = lin g x) : f = g := by
  apply CoalgCat.hom_ext
  exact CoalgHom.ext h

lemma comul_map (f : D ⟶ C) (x : D) :
    TensorProduct.map (lin f) (lin f) (comul x) = comul (lin f x) :=
  LinearMap.congr_fun f.toCoalgHom.map_comp_comul x

lemma counit_map (f : D ⟶ C) (x : D) : counit (lin f x) = counit (R := R) x :=
  LinearMap.congr_fun f.toCoalgHom.counit_comp x

lemma arrow_desc {f : D ⟶ C} {k : D ⟶ B} (hf : Function.Surjective (lin f))
    (h : LinearMap.ker (lin f) ≤ LinearMap.ker (lin k)) :
    ∃ d : C ⟶ B, f ≫ d = k := by
  obtain ⟨d, hd⟩ := linear_desc hf h
  have hcomp : d ∘ₗ lin f = lin k := LinearMap.ext hd
  have hε : counit ∘ₗ d = counit (R := R) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [LinearMap.comp_apply, hd, counit_map, counit_map]
  have hΔ : TensorProduct.map d d ∘ₗ comul = comul ∘ₗ d := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, ← comul_map, ← comul_map,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp]
  exact ⟨CoalgCat.ofHom ⟨d, hε, hΔ⟩, arrow_ext hd⟩

lemma sub_coideal (p q : W ⟶ D) :
    (LinearMap.range (lin p - lin q)).IsCoideal := by
  let I := LinearMap.range (lin p - lin q)
  have hi : I.mkQ ∘ₗ lin p = I.mkQ ∘ₗ lin q := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero I).mpr ⟨x, rfl⟩
  constructor
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.sub_apply, map_sub, counit_map, counit_map, sub_self]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.sub_apply, map_sub, map_sub, ← comul_map, ← comul_map,
      TensorProduct.map_map, TensorProduct.map_map, hi, sub_self]

lemma elementary_of_regular (f : D ⟶ C) [IsRegularEpi f] :
    Function.Surjective (lin f) ∧ ∀ x : D, lin f x = 0 → Witness f x := by
  let p := IsRegularEpi.left f
  let q := IsRegularEpi.right f
  have hw : p ≫ f = q ≫ f := IsRegularEpi.w f
  let I := LinearMap.range (lin p - lin q)
  have : I.IsCoideal := sub_coideal p q
  let π : D ⟶ CoalgCat.of R (D ⧸ I) := CoalgCat.ofHom (Coalgebra.Quotient.mkQCoalgHom I)
  have hπ : p ≫ π = q ≫ π := by
    apply arrow_ext
    intro z
    change I.mkQ (lin p z) = I.mkQ (lin q z)
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero I).mpr ⟨z, rfl⟩
  let g := IsRegularEpi.desc f π hπ
  have hg : f ≫ g = π := IsRegularEpi.fac f π hπ
  have hs : Function.Surjective (lin π) := I.mkQ_surjective
  have hi : LinearMap.ker (lin π) ≤ LinearMap.ker (lin f) := by
    intro x hx
    have hx' : x ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hx
    obtain ⟨z, rfl⟩ := hx'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact at_point hw z
  obtain ⟨u, hu⟩ := arrow_desc hs hi
  have hgu : g ≫ u = 𝟙 C := by
    apply (cancel_epi f).mp
    rw [← Category.assoc, hg, hu, Category.comp_id]
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hs (lin g y)
    refine ⟨x, ?_⟩
    rw [← hu]
    change lin u (lin π x) = _
    rw [hx]
    exact at_point hgu y
  · intro x hx
    have hz : lin π x = 0 := by
      rw [← hg]
      change lin g (lin f x) = 0
      rw [hx, map_zero]
    obtain ⟨z, h⟩ := (Submodule.Quotient.mk_eq_zero I).mp hz
    exact ⟨_, p, q, z, hw, h⟩

end General

section Pointwise

variable {D C : CoalgCat.{v} R}

lemma collect {ι : Type v} [DecidableEq ι] (W : ι → CoalgCat.{v} R)
    (p : ∀ i, W i ⟶ D) :
    ∃ g : CoalgCat.of R (Π₀ i, W i) ⟶ D,
      ∀ i (x : W i), lin g (DFinsupp.single i x) = lin (p i) x := by
  let g : (Π₀ i, W i) →ₗ[R] D := DFinsupp.lsum R fun i => lin (p i)
  have hg (i : ι) (x : W i) : g (DFinsupp.single i x) = lin (p i) x :=
    DFinsupp.lsum_single _ _ _ _
  have ht (i : ι) : g ∘ₗ DFinsupp.lsingle i = lin (p i) := LinearMap.ext (hg i)
  have hε : counit ∘ₗ g = counit (R := R) := by
    apply DFinsupp.lhom_ext
    intro i x
    rw [LinearMap.comp_apply, hg, counit_map, DFinsupp.counit_single]
  have hΔ : TensorProduct.map g g ∘ₗ comul = comul ∘ₗ g := by
    apply DFinsupp.lhom_ext
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, DFinsupp.comul_single,
      TensorProduct.map_map, ht, comul_map]
  exact ⟨CoalgCat.ofHom ⟨g, hε, hΔ⟩, hg⟩

lemma pointwise (f : D ⟶ C) : IsRegularEpi f ↔ Function.Surjective (lin f) ∧
    ∀ x : D, lin f x = 0 → Witness f x := by
  classical
  constructor
  · intro h
    exact elementary_of_regular f
  rintro ⟨hf, hw⟩
  let I := LinearMap.ker (lin f)
  have hw' (x : I) : Witness f x.val := hw x.val x.property
  unfold Witness at hw'
  choose W p q z h using hw'
  obtain ⟨a, ha⟩ := collect W p
  obtain ⟨b, hb⟩ := collect W q
  have eq : a ≫ f = b ≫ f := by
    suffices H : lin f ∘ₗ lin a = lin f ∘ₗ lin b from arrow_ext (LinearMap.congr_fun H)
    apply DFinsupp.lhom_ext
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, hb]
    exact at_point (h i).1 x
  apply isRegularEpi_of_regularEpi
  refine ⟨_, a, b, eq, Cofork.IsColimit.mk' _ ?_⟩
  intro s
  have hker : LinearMap.ker (lin f) ≤ LinearMap.ker (lin s.π) := by
    intro x hx
    let i : I := ⟨x, hx⟩
    have he : lin s.π (lin a (DFinsupp.single i (z i))) =
        lin s.π (lin b (DFinsupp.single i (z i))) :=
      at_point s.condition _
    rw [ha, hb] at he
    have hv : lin (p i) (z i) - lin (q i) (z i) = x := (h i).2
    rw [LinearMap.mem_ker, ← hv, map_sub, he, sub_self]
  let m := (arrow_desc hf hker).choose
  have hm : f ≫ m = s.π := (arrow_desc hf hker).choose_spec
  refine ⟨m, hm, ?_⟩
  intro k hk
  have he : f ≫ k = f ≫ m := hk.trans hm.symm
  apply arrow_ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact at_point he x

end Pointwise

section CanonicalMap

variable {D C : CoalgCat.{v} R}

lemma canonical_test (f : D ⟶ C) :
    Canonical f ↔ Function.Surjective (lin f) ∧ relations f = LinearMap.ker (lin f) := by
  let I := relations f
  constructor
  · rintro ⟨hi, e, he⟩
    constructor
    · intro y
      obtain ⟨s, rfl⟩ := e.surjective y
      obtain ⟨x, rfl⟩ := I.mkQ_surjective s
      exact ⟨x, (he x).symm⟩
    · apply Submodule.ext
      intro x
      rw [LinearMap.mem_ker, ← he, map_eq_zero_iff e e.injective]
      exact (Submodule.Quotient.mk_eq_zero I).symm
  · rintro ⟨hf, hI⟩
    have hker : LinearMap.ker (lin f) = I := hI.symm
    have hi : I.IsCoideal := by
      obtain ⟨a, ha⟩ := linear_desc (b := I.mkQ) hf (by rw [hker, Submodule.ker_mkQ])
      have hae : I.mkQ = a ∘ₗ lin f := (LinearMap.ext ha).symm
      constructor
      · intro x hx
        have h : lin f x = 0 := by rw [← LinearMap.mem_ker, hker]; exact hx
        rw [← counit_map f, h, map_zero]
      · intro x hx
        have h : lin f x = 0 := by rw [← LinearMap.mem_ker, hker]; exact hx
        rw [hae, TensorProduct.map_comp, LinearMap.comp_apply, comul_map, h, map_zero, map_zero]
    let π : D ⟶ CoalgCat.of R (D ⧸ I) := CoalgCat.ofHom (Coalgebra.Quotient.mkQCoalgHom I)
    have hs : Function.Surjective (lin π) := I.mkQ_surjective
    have hπ : LinearMap.ker (lin π) = LinearMap.ker (lin f) :=
      (Submodule.ker_mkQ I).trans hI
    obtain ⟨d, hd⟩ := arrow_desc hs hπ.le
    have hd' (x : D) : lin d (lin π x) = lin f x := at_point hd x
    have hb : Function.Bijective (lin d) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := hs z
        rw [hd'] at hz
        rw [← LinearMap.mem_ker, hπ, LinearMap.mem_ker]
        exact hz
      · intro y
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨_, hd' x⟩
    exact ⟨hi, CoalgEquiv.ofBijective (f := d.toCoalgHom) hb, hd'⟩

end CanonicalMap

section Balance

variable {D C : CoalgCat.{v} R}

/-- Apply the two outside counits to the balance equation. -/
lemma relations_le (f : D ⟶ C) : relations f ≤ LinearMap.ker (lin f) := by
  let ε := counit (R := R) (A := D)
  let t : C ⊗[R] D →ₗ[R] C :=
    (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C
  let g : D ⊗[R] (C ⊗[R] D) →ₗ[R] C :=
    (TensorProduct.lid R C).toLinearMap ∘ₗ TensorProduct.map ε t
  have left (y : D) (w : D ⊗[R] D) :
      g (TensorProduct.assoc R D C D ((lin f).lTensor D w ⊗ₜ[R] y)) =
        ε y • lin f (TensorProduct.lid R D (ε.rTensor D w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [g, t]
    | add a b ha hb => rw [map_add, TensorProduct.add_tmul, map_add, map_add, ha, hb,
        map_add, map_add, map_add, smul_add]
  have right (x : D) (w : D ⊗[R] D) :
      g (x ⊗ₜ[R] (lin f).rTensor D w) =
        ε x • lin f (TensorProduct.rid R D (ε.lTensor D w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [g, t, smul_comm (ε b) (ε x)]
    | add a b ha hb => rw [map_add, TensorProduct.tmul_add, map_add, ha, hb,
        map_add, map_add, map_add, smul_add]
  have hf : g ∘ₗ balance f = -(lin f ∘ₗ boundary D) := by
    apply TensorProduct.ext'
    intro x y
    simp only [balance, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    rw [left y (comul x), right x (comul y)]
    simp [boundary, ε]
  rintro _ ⟨w, rfl⟩
  have h := LinearMap.congr_fun hf w.val
  rw [LinearMap.comp_apply, show balance f w.val = 0 from w.property, map_zero,
    LinearMap.neg_apply, eq_comm, neg_eq_zero] at h
  exact h

end Balance

section Characters

open CharacterModule

lemma char_lift {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a : M →ₗ[R] N) (b : CharacterModule M) :
    (∃ c : CharacterModule N, dual a c = b) ↔ ∀ x, a x = 0 → b x = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ x hx
    change c (a x) = 0
    rw [hx, map_zero]
  intro h
  let g := a.rangeRestrict.restrictScalars ℤ
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let u : M →ₗ[ℤ] AddCircle (1 : ℚ) := b
  have hu : LinearMap.ker g ≤ LinearMap.ker u := by
    intro x hx
    exact h x (congrArg Subtype.val (show g x = 0 from hx))
  obtain ⟨v, hv⟩ := linear_desc hg hu
  obtain ⟨c, hc⟩ := dual_surjective_of_injective (LinearMap.range a).subtype
    (Submodule.subtype_injective _) (show CharacterModule (LinearMap.range a) from v.toAddMonoidHom)
  refine ⟨c, ?_⟩
  apply CharacterModule.ext
  intro x
  exact (DFunLike.congr_fun hc (g x)).trans (hv x)

variable {D C : CoalgCat.{v} R}

lemma char_balance (f : D ⟶ C) (χ : CharacterModule D) :
    (∃ θ, dual (boundary D) χ = dual (balance f) θ) ↔ ∀ x ∈ relations f, χ x = 0 := by
  constructor
  · rintro ⟨θ, h⟩ _ ⟨w, rfl⟩
    exact (char_lift (balance f) _).mp ⟨θ, h.symm⟩ w.val w.property
  · intro h
    have hk : ∀ x, balance f x = 0 → dual (boundary D) χ x = 0 :=
      fun x hx => h _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := (char_lift (balance f) _).mpr hk
    exact ⟨θ, hθ.symm⟩

lemma character_test (f : D ⟶ C) : Canonical f ↔ CharacterTest f := by
  rw [canonical_test]
  constructor
  · rintro ⟨hf, he⟩ χ hχ
    have hz := (char_balance f χ).mp hχ
    rw [he] at hz
    obtain ⟨ψ, hψ⟩ := (char_lift (lin f) χ).mpr hz
    exact ⟨ψ, hψ, fun _ hg => dual_injective_of_surjective _ hf (hg.trans hψ.symm)⟩
  intro h
  constructor
  · apply surjective_of_dual_injective
    intro a b hab
    have hz := h (dual (lin f) b) ((char_balance f _).mpr (by
      intro x hx
      have hx' : lin f x = 0 := relations_le f hx
      change b (lin f x) = 0
      rw [hx', map_zero]))
    exact hz.unique hab rfl
  · refine le_antisymm (relations_le f) ?_
    intro x hx
    have hx' : lin f x = 0 := hx
    apply (Submodule.Quotient.mk_eq_zero (relations f)).mp
    apply eq_zero_of_character_apply
    intro c
    let χ := dual (relations f).mkQ c
    have hz : ∀ y ∈ relations f, χ y = 0 := by
      intro y hy
      have hy' : (relations f).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
      change c ((relations f).mkQ y) = 0
      rw [hy', map_zero]
    obtain ⟨ψ, hψ, _⟩ := h χ ((char_balance f χ).mpr hz)
    change χ x = 0
    rw [← hψ]
    change ψ (lin f x) = 0
    rw [hx', map_zero]

end Characters

section Ranks

open Module

variable {K : Type u} [Field K]

lemma stacked {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] [AddCommGroup Z] [Module K Z] [FiniteDimensional K X]
    (a : X →ₗ[K] Y) (b : X →ₗ[K] Z) :
    finrank K (LinearMap.range (b ∘ₗ (LinearMap.ker a).subtype)) +
      finrank K (LinearMap.range a) = finrank K (LinearMap.range (a.prod b)) := by
  let s := LinearMap.ker a
  let d := b ∘ₗ s.subtype
  let j := s.subtype ∘ₗ (LinearMap.ker d).subtype
  have he : LinearMap.range j = LinearMap.ker (a.prod b) := by
    apply Submodule.ext
    intro x
    rw [LinearMap.ker_prod, Submodule.mem_inf]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val.property, z.property⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨⟨x, ha⟩, hb⟩, rfl⟩
  have hj : Function.Injective j := s.subtype_injective.comp (Submodule.subtype_injective _)
  have hh := LinearMap.finrank_range_of_inj hj
  rw [he] at hh
  have hd := LinearMap.finrank_range_add_finrank_ker d
  have ha := LinearMap.finrank_range_add_finrank_ker a
  have hp := LinearMap.finrank_range_add_finrank_ker (a.prod b)
  change finrank K (LinearMap.range d) + _ = _
  change finrank K (LinearMap.range d) + _ = finrank K (LinearMap.ker a) at hd
  omega

lemma rank_test {D C : CoalgCat.{v} K} [FiniteDimensional K D] [FiniteDimensional K C]
    (f : D ⟶ C) : Canonical f ↔ Function.Surjective (lin f) ∧
      finrank K D + finrank K (LinearMap.range (balance f)) = finrank K C +
        finrank K (LinearMap.range ((balance f).prod (boundary D))) := by
  rw [canonical_test]
  refine and_congr_right fun hf => ?_
  have h := stacked (balance f) (boundary D)
  have h' := LinearMap.finrank_range_add_finrank_ker (lin f)
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h'
  change finrank K (relations f) + _ = _ at h
  constructor
  · intro he
    rw [he] at h
    omega
  · intro he
    apply Submodule.eq_of_le_of_finrank_eq (relations_le f)
    omega

end Ranks

section Necessity

variable {W D C : CoalgCat.{v} R}

lemma form_pair (f : D ⟶ C) (p q : W ⟶ D) (h : p ≫ f = q ≫ f) (w : W) :
    lin p w - lin q w ∈ relations f := by
  let a := lin q
  let b := lin p
  let v := lin f ∘ₗ a
  have hb : lin f ∘ₗ b = v := LinearMap.ext (at_point h)
  have hh : (lin f).lTensor D ∘ₗ comul ∘ₗ a =
      TensorProduct.map a v ∘ₗ comul := by
    rw [← show TensorProduct.map a a ∘ₗ comul = comul ∘ₗ a from q.toCoalgHom.map_comp_comul]
    rw [← LinearMap.comp_assoc, LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.id_comp]
  have hh' : (lin f).rTensor D ∘ₗ comul ∘ₗ b =
      TensorProduct.map v b ∘ₗ comul := by
    rw [← show TensorProduct.map b b ∘ₗ comul = comul ∘ₗ b from p.toCoalgHom.map_comp_comul]
    rw [← LinearMap.comp_assoc, LinearMap.rTensor, ← TensorProduct.map_comp,
      LinearMap.id_comp, hb]
  let z := TensorProduct.map a b (comul w)
  have hz : balance f z = 0 := by
    unfold balance z
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [sub_eq_zero]
    change TensorProduct.assoc R D C D
      (TensorProduct.map ((lin f).lTensor D ∘ₗ comul) LinearMap.id _) =
      TensorProduct.map LinearMap.id ((lin f).rTensor D ∘ₗ comul) _
    rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, LinearMap.id_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hh, hh']
    have he := TensorProduct.map_map_assoc a v b ((comul (R := R)).rTensor W (comul w))
    rw [coassoc_apply, LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map,
      TensorProduct.map_map, LinearMap.comp_id, LinearMap.comp_id] at he
    exact he.symm
  refine ⟨⟨z, hz⟩, ?_⟩
  have h₁ : counit.rTensor D z = 1 ⊗ₜ[R] b w := by
    change TensorProduct.map (counit (R := R)) LinearMap.id (TensorProduct.map a b _) = _
    have hε : counit ∘ₗ a = counit (R := R) := q.toCoalgHom.counit_comp
    rw [TensorProduct.map_map, hε, LinearMap.id_comp]
    have t := congrArg (fun y => TensorProduct.map (LinearMap.id (R := R) (M := R)) b y)
      (rTensor_counit_comul (R := R) w)
    simpa only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, TensorProduct.map_tmul, LinearMap.id_apply] using t
  have h₂ : counit.lTensor D z = a w ⊗ₜ[R] 1 := by
    change TensorProduct.map LinearMap.id (counit (R := R)) (TensorProduct.map a b _) = _
    have hε : counit ∘ₗ b = counit (R := R) := p.toCoalgHom.counit_comp
    rw [TensorProduct.map_map, hε, LinearMap.id_comp]
    have t := congrArg (fun y => TensorProduct.map a (LinearMap.id (R := R) (M := R)) y)
      (lTensor_counit_comul (R := R) w)
    simpa only [LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, TensorProduct.map_tmul, LinearMap.id_apply] using t
  change boundary D z = _
  simp only [boundary, LinearMap.comp_apply, LinearMap.sub_apply, h₁, h₂]
  simp [a, b]

lemma canonical_of_regular (f : D ⟶ C) (hf : IsRegularEpi f) : Canonical f := by
  obtain ⟨hs, hw⟩ := (pointwise f).mp hf
  refine (canonical_test f).mpr ⟨hs, le_antisymm (relations_le f) ?_⟩
  intro x hx
  obtain ⟨W, p, q, w, h, rfl⟩ := hw x hx
  exact form_pair f p q h w

end Necessity

section Restrict

variable {K : Type u} [Field K]

/-- Restrict the comultiplication to a stable subspace by means of any
linear retraction. Only the ambient comultiplication has to be computed. -/
lemma restrict_comul {X : CoalgCat.{v} K} (S : Submodule K X) (r : X →ₗ[K] S)
    (hr : r ∘ₗ S.subtype = LinearMap.id)
    (hs : ∀ x : S, TensorProduct.map (S.subtype ∘ₗ r) (S.subtype ∘ₗ r)
      (comul x.val) = comul x.val) :
    ∃ (W : CoalgCat.{v} K) (i : W ⟶ X), LinearMap.range (lin i) = S := by
  let i := S.subtype
  let δ : S →ₗ[K] S ⊗[K] S := TensorProduct.map r r ∘ₗ comul ∘ₗ i
  let ε : S →ₗ[K] K := counit ∘ₗ i
  have hδ : TensorProduct.map i i ∘ₗ δ = comul ∘ₗ i := by
    apply LinearMap.ext
    intro x
    simp only [δ, LinearMap.comp_apply, TensorProduct.map_map]
    exact hs x
  have hmul : TensorProduct.assoc K S S S ∘ₗ δ.rTensor S ∘ₗ δ = δ.lTensor S ∘ₗ δ := by
    let j := TensorProduct.map i (TensorProduct.map i i)
    have hj : Function.Injective j := by
      apply Function.LeftInverse.injective (g := TensorProduct.map r (TensorProduct.map r r))
      intro w
      unfold j
      rw [TensorProduct.map_map, ← TensorProduct.map_comp, show r ∘ₗ i = LinearMap.id from hr,
        TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
    apply LinearMap.ext
    intro x
    apply hj
    simp only [j, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_map_assoc,
      LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, hδ,
      LinearMap.comp_id]
    have h := coassoc_apply (R := K) (i x)
    rw [← show TensorProduct.map i i (δ x) = comul (i x) from LinearMap.congr_fun hδ x,
      LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, TensorProduct.map_map,
      LinearMap.id_comp] at h
    exact h
  have hεl : ε.rTensor S ∘ₗ δ = TensorProduct.mk K K S 1 := by
    apply LinearMap.ext
    intro x
    have h := congrArg (fun t => TensorProduct.map (LinearMap.id (R := K) (M := K)) r t)
      (rTensor_counit_comul (R := K) (i x))
    rw [← show TensorProduct.map i i (δ x) = comul (i x) from LinearMap.congr_fun hδ x] at h
    change (ε.rTensor S) (δ x) = 1 ⊗ₜ[K] x
    simpa only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, show r ∘ₗ i = LinearMap.id from hr, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.comp_apply, ε, LinearMap.comp_assoc,
      show r (i x) = x from LinearMap.congr_fun hr x] using h
  have hεr : ε.lTensor S ∘ₗ δ = (TensorProduct.mk K S K).flip 1 := by
    apply LinearMap.ext
    intro x
    have h := congrArg (fun t => TensorProduct.map r (LinearMap.id (R := K) (M := K)) t)
      (lTensor_counit_comul (R := K) (i x))
    rw [← show TensorProduct.map i i (δ x) = comul (i x) from LinearMap.congr_fun hδ x] at h
    change (ε.lTensor S) (δ x) = x ⊗ₜ[K] 1
    simpa only [LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, show r ∘ₗ i = LinearMap.id from hr, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.comp_apply, ε, LinearMap.comp_assoc,
      show r (i x) = x from LinearMap.congr_fun hr x] using h
  let : Coalgebra K S := {
    comul := δ
    counit := ε
    coassoc := hmul
    rTensor_counit_comp_comul := hεl
    lTensor_counit_comp_comul := hεr }
  exact ⟨CoalgCat.of K S, CoalgCat.ofHom ⟨i, rfl, hδ⟩, S.range_subtype⟩

end Restrict

section Cut

variable {K : Type u} [Field K] {X : CoalgCat.{v} K} [IsCocomm K X]

/-- The kernel of a right-comodule map of this form is a subcoalgebra
in the cocommutative case. -/
lemma cut {Y : Type*} [AddCommGroup Y] [Module K Y] (a : X →ₗ[K] Y) :
    ∃ (W : CoalgCat.{v} K) (i : W ⟶ X),
      LinearMap.range (lin i) = LinearMap.ker (a.rTensor X ∘ₗ comul) := by
  let b := a.rTensor X ∘ₗ comul
  let S := LinearMap.ker b
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  apply restrict_comul S r hr
  intro x
  have hz : a.rTensor X (comul x.val) = 0 := x.property
  have h₁ : b.rTensor X (comul x.val) = 0 := by
    apply (TensorProduct.assoc K Y X X).injective
    rw [map_zero]
    have h := TensorProduct.map_map_assoc a (LinearMap.id (R := K) (M := X))
      (LinearMap.id (R := K) (M := X)) (comul.rTensor X (comul x.val))
    rw [coassoc_apply, TensorProduct.map_id, LinearMap.lTensor, LinearMap.rTensor,
      TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id] at h
    simp only [LinearMap.comp_id] at h
    unfold b
    rw [LinearMap.rTensor, LinearMap.rTensor, ← h]
    have eq : TensorProduct.map a (comul (R := K) (A := X)) =
        comul.lTensor Y ∘ₗ a.rTensor X := by
      rw [LinearMap.lTensor, LinearMap.rTensor, ← TensorProduct.map_comp,
        LinearMap.id_comp, LinearMap.comp_id]
    rw [eq, LinearMap.comp_apply, hz, map_zero]
  let p := S.subtype ∘ₗ r
  have h₂ : TensorProduct.map p LinearMap.id (comul x.val) = comul (R := K) x.val := by
    have he := Module.Flat.rTensor_exact X b.exact_subtype_ker_map
    obtain ⟨w, hw⟩ := (he _).mp h₁
    rw [← hw, LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp]
    have hp : p ∘ₗ S.subtype = S.subtype := by
      unfold p
      rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
    rw [hp]
  have h₃ : TensorProduct.map LinearMap.id p (comul x.val) = comul (R := K) x.val := by
    have h := TensorProduct.map_comm (LinearMap.id (R := K) (M := X)) p (comul x.val)
    rw [comm_comul, h₂, comm_comul] at h
    exact h
  have eq : TensorProduct.map p p = TensorProduct.map p LinearMap.id ∘ₗ
      TensorProduct.map LinearMap.id p := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [eq, LinearMap.comp_apply, h₃, h₂]

end Cut

section Cocommutative

variable {K : Type u} [Field K] {D C : CoalgCat.{v} K}

def fst (D : CoalgCat.{v} K) : CoalgCat.of K (D ⊗[K] D) ⟶ D :=
  CoalgCat.ofHom ((Coalgebra.TensorProduct.rid K K D).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id K D) (counitCoalgHom K D)))

def snd (D : CoalgCat.{v} K) : CoalgCat.of K (D ⊗[K] D) ⟶ D :=
  CoalgCat.ofHom ((Coalgebra.TensorProduct.lid K D).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom K D) (CoalgHom.id K D)))

lemma fst_pure (x y : D) : lin (fst D) (x ⊗ₜ[K] y) = counit (R := K) y • x := rfl

lemma snd_pure (x y : D) : lin (snd D) (x ⊗ₜ[K] y) = counit (R := K) x • y := rfl

lemma difference (D : CoalgCat.{v} K) : boundary D = lin (snd D) - lin (fst D) := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.sub_apply, fst_pure, snd_pure]
  simp [boundary]

def discrepancy (f : D ⟶ C) : D ⊗[K] D →ₗ[K] C :=
  lin f ∘ₗ (lin (fst D) - lin (snd D))

/-- Reading the two projections on the first leg of the tensor coproduct
gives the cotensor balance operator, up to permuting the target factors. -/
lemma balance_comul [IsCocomm K D] (f : D ⟶ C) :
    (discrepancy f).rTensor (D ⊗[K] D) ∘ₗ comul =
      (TensorProduct.leftComm K D C D).toLinearMap ∘ₗ balance f := by
  let τ := TensorProduct.AlgebraTensorModule.tensorTensorTensorComm K K K K D D D D
  let ρ := TensorProduct.leftComm K D C D
  let π := (TensorProduct.lid K D).toLinearMap ∘ₗ (counit (A := D) (R := K)).rTensor D
  have hp (u v : D ⊗[K] D) :
      (discrepancy f).rTensor (D ⊗[K] D) (τ (u ⊗ₜ[K] v)) =
        ρ (TensorProduct.assoc K D C D
          ((lin f).lTensor D (TensorProduct.comm K D D u) ⊗ₜ[K] π v)) -
        ρ (π u ⊗ₜ[K] (lin f).rTensor D v) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' =>
      simp only [TensorProduct.add_tmul, map_add, hu, hu']
      abel
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' =>
        simp only [map_add, TensorProduct.tmul_add, hv, hv']
        abel
      | tmul z w =>
        change discrepancy f (x ⊗ₜ[K] z) ⊗ₜ[K] (y ⊗ₜ[K] w) = _
        rw [discrepancy, LinearMap.comp_apply, LinearMap.sub_apply, fst_pure, snd_pure]
        simp [ρ, π, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply, TensorProduct.comul_tmul]
  have h := hp (comul x) (comul y)
  rw [comm_comul] at h
  have hc (a : D) : π (comul a) = a := by simp [π]
  rw [hc, hc] at h
  simpa only [balance, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_sub, LinearEquiv.coe_coe] using h

end Cocommutative

section Conclusion

variable {K : Type u} [Field K] {D C : CoalgCat.{v} K} [IsCocomm K D]

lemma regular_of_canonical (f : D ⟶ C) (hf : Canonical f) : IsRegularEpi f := by
  obtain ⟨hs, hker⟩ := (canonical_test f).mp hf
  let X := CoalgCat.of K (D ⊗[K] D)
  obtain ⟨W, i, hi⟩ := cut (X := X) (discrepancy f)
  have hi' : LinearMap.range (lin i) = LinearMap.ker (balance f) := by
    rw [hi, balance_comul]
    apply Submodule.ext
    intro z
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker]
    exact map_eq_zero_iff _ (TensorProduct.leftComm K D C D).injective
  have hd (w : W) : lin (i ≫ snd D) w - lin (i ≫ fst D) w = boundary D (lin i w) := by
    rw [difference, LinearMap.sub_apply]
    rfl
  have heq : (i ≫ snd D) ≫ f = (i ≫ fst D) ≫ f := by
    apply arrow_ext
    intro w
    change lin f (lin (i ≫ snd D) w) = lin f (lin (i ≫ fst D) w)
    rw [← sub_eq_zero, ← map_sub, hd, ← LinearMap.mem_ker, ← hker]
    have hz : lin i w ∈ LinearMap.ker (balance f) := by rw [← hi']; exact ⟨w, rfl⟩
    exact ⟨⟨lin i w, hz⟩, rfl⟩
  refine (pointwise f).mpr ⟨hs, ?_⟩
  intro x hx
  have h : x ∈ relations f := by rw [hker]; exact hx
  obtain ⟨z, rfl⟩ := h
  have hz : z.val ∈ LinearMap.range (lin i) := hi'.ge z.property
  obtain ⟨w, hw⟩ := hz
  refine ⟨W, i ≫ snd D, i ≫ fst D, w, heq, ?_⟩
  rw [hd, hw]
  rfl

end Conclusion

end OMA.CoalgTests

open OMA.S_mo_265462 OMA.CoalgTests

theorem OMA.solution : type_of% @OMA.S_mo_265462.main := by
  refine ⟨fun f => pointwise f, fun f => character_test f, ?_, fun f => rank_test f⟩
  intro K _ D C _ _ f
  exact ⟨canonical_of_regular f, regular_of_canonical f⟩

end
