import OMAStatements.S_mse_2994725
import Mathlib

-- Problem: mse-2994725
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mse_2994725

open CategoryTheory CategoryTheory.Limits OMA.S_mse_2994725
open scoped OMA.S_mse_2994725

universe u

lemma kernel_w {X Q : GrpCat.{u}} (q : X ⟶ Q) (N : Subgroup X)
    (hN : q.hom.ker = N) :
    GrpCat.ofHom N.subtype ≫ q = 0 := by
  apply GrpCat.ext
  intro x
  change q.hom (x : X) = 1
  exact MonoidHom.mem_ker.mp (hN.symm ▸ x.property)

lemma kernel_inclusion {X Q : GrpCat.{u}} (q : X ⟶ Q) (N : Subgroup X)
    (hN : q.hom.ker = N) :
    IsKernelInclusion (GrpCat.ofHom N.subtype) q := by
  let w := kernel_w q N hN
  refine ⟨w, ⟨KernelFork.IsLimit.ofι (GrpCat.ofHom N.subtype) w
    (fun g hg => GrpCat.ofHom (g.hom.codRestrict N (fun x => ?_))) ?_ ?_⟩⟩
  · rw [← hN]
    apply MonoidHom.mem_ker.mpr
    have h := ConcreteCategory.congr_hom hg x
    exact h
  · intro W g hg
    rfl
  · intro W g hg m hm
    apply GrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hm x

lemma solvable_kernel {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (hi : IsKernelInclusion i q) (hs : Group.IsSolvable K) :
    Group.IsSolvable q.hom.ker := by
  obtain ⟨w, ⟨hl⟩⟩ := hi
  obtain ⟨w', ⟨hl'⟩⟩ := kernel_inclusion q q.hom.ker rfl
  let e : K ≅ GrpCat.of q.hom.ker := hl.conePointUniqueUpToIso hl'
  exact Group.isSolvable_of_isSolvable_injective
    (f := e.groupIsoToMulEquiv.symm.toMonoidHom) e.groupIsoToMulEquiv.symm.injective

lemma solvable_abelian {Q : GrpCat.{u}} (h : AbelianQuotient Q) : Group.IsSolvable Q := by
  obtain ⟨A, ⟨e⟩⟩ := h
  have hA : Group.IsSolvable ((forget₂ CommGrpCat GrpCat).obj A) := by
    change Group.IsSolvable A
    infer_instance
  exact Group.isSolvable_of_surjective
    (f := e.groupIsoToMulEquiv.toMonoidHom) e.groupIsoToMulEquiv.surjective

lemma cat_to_solvable {X : GrpCat.{u}} (h : CategoricalSolvable AbelianQuotient X) :
    Group.IsSolvable X := by
  induction h with
  | zero hz =>
    have : Subsingleton _ := GrpCat.subsingleton_of_isZero hz
    infer_instance
  | extension i q hi hq hA hK ih =>
    have hs := solvable_kernel hi ih
    have ht := solvable_abelian hA
    exact Group.isSolvable_of_ker_le_range q.hom.ker.subtype q.hom
      (by rw [Subgroup.range_subtype])

lemma derived_commutator (G : Type u) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n+1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype, derivedSeries_one]
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, ih]
    exact (derivedSeries_succ G (n+1)).symm

lemma cat_of_derived (n : ℕ) (G : Type u) [Group G]
    (h : derivedSeries G n = ⊥) :
    CategoricalSolvable AbelianQuotient (GrpCat.of G) := by
  induction n generalizing G with
  | zero =>
    have hs : Subsingleton G := by
      rw [derivedSeries_zero] at h
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top b
      exact (Subgroup.mem_bot.mp ha).trans (Subgroup.mem_bot.mp hb).symm
    exact CategoricalSolvable.zero (GrpCat.isZero_of_subsingleton _)
  | succ n ih =>
    have h' : derivedSeries (commutator G) n = ⊥ := by
      apply Subgroup.map_injective (commutator G).subtype_injective
      rw [derived_commutator, Subgroup.map_bot, h]
    refine CategoricalSolvable.extension (GrpCat.ofHom (commutator G).subtype)
      (GrpCat.ofHom (Abelianization.of : G →* Abelianization G)) ?_ ?_ ?_ (ih _ h')
    · exact kernel_inclusion _ _ (Abelianization.ker_of G)
    · apply (GrpCat.epi_iff_surjective _).mpr
      exact QuotientGroup.mk'_surjective (commutator G)
    · exact ⟨CommGrpCat.of (Abelianization G), ⟨Iso.refl _⟩⟩

lemma solvable_to_cat (X : GrpCat.{u}) (h : Group.IsSolvable X) :
    CategoricalSolvable AbelianQuotient X := by
  obtain ⟨n, hn⟩ := h.solvable
  exact cat_of_derived n X hn

def probeEquiv (Q : GrpCat.{u}) : (GroupProbe ⟶ Q) ≃ Q :=
  (Equiv.mk (fun f => f.hom) (fun f => GrpCat.ofHom f)
    (fun f => GrpCat.ofHom_hom f) (fun _ => rfl)).trans
      (FreeGroup.lift.symm.trans (Equiv.funUnique PUnit Q))

lemma virtually_iff (X : GrpCat.{u}) :
    CategoricalVirtuallySolvable AbelianQuotient GroupProbe X ↔
      ∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H := by
  constructor
  · rintro ⟨K, Q, i, q, hi, hq, hf, hs⟩
    have : Finite Q := (probeEquiv Q).finite_iff.mp hf
    exact ⟨q.hom.ker, Subgroup.finiteIndex_ker q.hom, solvable_kernel hi (cat_to_solvable hs)⟩
  · rintro ⟨H, hf, hs⟩
    have hN : H.normalCore.FiniteIndex := inferInstance
    have hn : Group.IsSolvable H.normalCore :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective H.normalCore_le)
    let Q := GrpCat.of (X ⧸ H.normalCore)
    let q : X ⟶ Q := GrpCat.ofHom (QuotientGroup.mk' H.normalCore)
    refine ⟨GrpCat.of H.normalCore, Q, GrpCat.ofHom H.normalCore.subtype, q, ?_, ?_, ?_, ?_⟩
    · exact kernel_inclusion q H.normalCore (QuotientGroup.ker_mk' _)
    · exact (GrpCat.epi_iff_surjective q).mpr (QuotientGroup.mk'_surjective _)
    · exact (probeEquiv Q).finite_iff.mpr (inferInstanceAs (Finite (X ⧸ H.normalCore)))
    · exact solvable_to_cat _ hn

end OMA.Aux_mse_2994725

theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  exact ⟨⟨OMA.Aux_mse_2994725.cat_to_solvable, OMA.Aux_mse_2994725.solvable_to_cat X⟩,
    OMA.Aux_mse_2994725.virtually_iff X⟩
