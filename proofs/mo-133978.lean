import OMAStatements.S_mo_133978
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe u

namespace OMA_Helpers

variable {X : Scheme.{u}}

noncomputable abbrev freePresheaf (X : Scheme.{u}) :=
  (Functor.whiskeringRight X.Etaleᵒᵖ (Type u) AddCommGrpCat.{u}).obj AddCommGrpCat.free

noncomputable abbrev freeSheaf (X : Scheme.{u}) :=
  yoneda ⋙ freePresheaf X ⋙ presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}

noncomputable def sectionAdj (X : Scheme.{u}) :=
  (AddCommGrpCat.adj.whiskerRight X.Etaleᵒᵖ).comp
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u})

noncomputable def sections (W : X.Etale) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((freeSheaf X).obj W ⟶ F) ≃ ↥(F.obj.obj (op W)) :=
  ((sectionAdj X).homEquiv (yoneda.obj W) F).trans yonedaEquiv

lemma sections_comp {W : X.Etale} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (b : (freeSheaf X).obj W ⟶ F) (g : F ⟶ G) :
    sections W G (b ≫ g) = g.hom.app (op W) (sections W F b) := by
  change yonedaEquiv ((sectionAdj X).homEquiv _ _ (b ≫ g)) = _
  rw [(sectionAdj X).homEquiv_naturality_right, yonedaEquiv_comp]
  rfl

lemma sections_map {V W : X.Etale} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (f : V ⟶ W) (b : (freeSheaf X).obj W ⟶ F) :
    sections V F ((freeSheaf X).map f ≫ b) = F.obj.map f.op (sections W F b) := by
  change yonedaEquiv ((sectionAdj X).homEquiv _ _ (((freePresheaf X ⋙
    presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (yoneda.map f)) ≫ b)) = _
  rw [(sectionAdj X).homEquiv_naturality_left, ← yonedaEquiv_naturality]
  rfl

lemma restriction {V W : X.Etale} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {n : ℕ} (f : V ⟶ W) (a : Ext.{u} ((freeSheaf X).obj W) F n) :
    (F.cohomologyPresheaf n).map f.op a =
      (Ext.mk₀ ((freeSheaf X).map f)).comp a (zero_add n) := by
  change (Ext.mk₀ _).comp a (zero_add n) = _
  rfl

lemma etaleQuasiFinite {Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let r := (f.appLE U V e).hom
  let localAlgebra := r.toAlgebra
  have : Algebra.Etale _ _ := (f.etale_appLE hU hV e).toAlgebra
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

lemma finiteArrow (K : Type u) [Field K]
    {T : (Spec (CommRingCat.of K)).Etale} [Nonempty T.left]
    (R : Sieve T) (hR : R ∈ (Spec (CommRingCat.of K)).smallEtaleTopology T) :
    ∃ (U : (Spec (CommRingCat.of K)).Etale) (f : U ⟶ T),
      IsFinite U.hom ∧ Surjective U.hom ∧ R f := by
  let X := Spec (CommRingCat.of K)
  obtain ⟨ι, W, g, hg⟩ := R.exists_eq_ofArrows
  have hcov : ⋃ i, Set.range (g i).left = Set.univ :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp (hg ▸ hR)
  let t : T.left := Classical.choice inferInstance
  have ht : t ∈ ⋃ i, Set.range (g i).left := hcov.symm ▸ Set.mem_univ t
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp ht
  obtain ⟨j, z, hz⟩ := (W i).left.affineCover.exists_eq y
  let e := (W i).left.affineCover.f j
  let p : (W i).left.affineCover.X j ⟶ X := e ≫ (W i).hom
  let U : X.Etale := Scheme.Etale.mk p
  let k : U ⟶ W i := MorphismProperty.Over.homMk e rfl
  have hfinite : IsFinite p := by
    have : LocallyQuasiFinite p := etaleQuasiFinite p
    have : IsLocallyArtinian X := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
    have : CompactSpace ((W i).left.affineCover.X j) := inferInstance
    have : QuasiSeparatedSpace X := by
      dsimp [X]
      infer_instance
    have : QuasiCompact p := quasiCompact_of_compactSpace p
    exact IsFinite.of_locallyQuasiFinite p
  refine ⟨U, k ≫ g i, hfinite, ⟨?_⟩, ?_⟩
  · intro x
    exact ⟨z, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩
  · apply R.downward_closed (f := g i) _ k
    rw [hg]
    exact Sieve.ofArrows_mk W g i

lemma liftSection (K : Type u) [Field K]
    {T : (Spec (CommRingCat.of K)).Etale} [Nonempty T.left]
    {F G : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    (g : F ⟶ G) [Epi g] (b : (freeSheaf _).obj T ⟶ G) :
    ∃ (U : (Spec (CommRingCat.of K)).Etale) (f : U ⟶ T),
      IsFinite U.hom ∧ Surjective U.hom ∧
        ∃ c : (freeSheaf _).obj U ⟶ F, c ≫ g = (freeSheaf _).map f ≫ b := by
  have : Sheaf.IsLocallySurjective g :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} g).mpr inferInstance
  let s := sections T G b
  obtain ⟨U, f, hf, hs, h⟩ := finiteArrow K (Presheaf.imageSieve g.hom s)
    (Presheaf.IsLocallySurjective.imageSieve_mem s)
  obtain ⟨t, ht⟩ := h
  refine ⟨U, f, hf, hs, (sections U F).symm t, (sections U G).injective ?_⟩
  rw [sections_comp, Equiv.apply_symm_apply, sections_map]
  exact ht

lemma extPrecomp_assoc {C : Type*} [Category C] [Abelian C] [HasExt C]
    {A B D E : C} {n m k : ℕ} (f : A ⟶ B) (b : Ext B D n) (c : Ext D E m)
    (h : n + m = k) :
    (Ext.mk₀ f).comp (b.comp c h) (zero_add k) =
      ((Ext.mk₀ f).comp b (zero_add n)).comp c h := by
  symm
  exact Ext.comp_assoc _ _ _ (zero_add n) h (by omega)

set_option maxHeartbeats 800000 in
lemma killClass (K : Type u) [Field K]
    {T : (Spec (CommRingCat.of K)).Etale} [Nonempty T.left]
    (n : ℕ) (F : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (a : Ext.{u} ((freeSheaf _).obj T) F (n + 1)) :
    ∃ (U : (Spec (CommRingCat.of K)).Etale) (f : U ⟶ T),
      IsFinite U.hom ∧ Surjective U.hom ∧
      (Ext.mk₀ ((freeSheaf _).map f)).comp a (zero_add (n + 1)) = 0 := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ _ hS a (Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
    obtain ⟨c, rfl⟩ := (Ext.mk₀_bijective _ _).surjective b
    obtain ⟨U, f, hf, hs, d, hd⟩ := liftSection K S.g c
    refine ⟨U, f, hf, hs, ?_⟩
    rw [← hb, extPrecomp_assoc, Ext.mk₀_comp_mk₀, ← hd,
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ _ hS a (Ext.eq_zero_of_injective _)
      (rfl : (n + 1) + 1 = n + 1 + 1)
    obtain ⟨U, f, hf, hs, hz⟩ := ih S.X₃ b
    refine ⟨U, f, hf, hs, ?_⟩
    rw [← hb, extPrecomp_assoc, hz, Ext.zero_comp]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_133978.main := by
  intro K hK X T F _ n hn P a
  let W : X.Etale := Scheme.Etale.mk (𝟙 X)
  let j : W ⟶ T := terminal.from W
  have : Nonempty T.left := ⟨j.left (default : PrimeSpectrum K)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨U, f, hf, hs, hz⟩ := killClass K (T := T) m F a
  have h : terminal.from U = f := terminal.hom_ext _ _
  exact ⟨U, hf, hs, by
    change (F.cohomologyPresheaf (m + 1)).map (terminal.from U).op a = 0
    rw [h]
    exact (restriction f a).trans hz⟩
