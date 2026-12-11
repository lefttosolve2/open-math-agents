import OMAStatements.S_mo_446869
import Mathlib.Topology.Compactification.StoneCech

namespace OMA.P_mo_446869

open OMA.S_mo_446869
open OnePoint

/-!
# Proof of One-Point Compactification of a Condensed Set and `C_0(X)` (mo-446869)
-/

section ProperPartialMaps

private lemma isClosed_image_coe_of_compact {X : Type} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed (((↑) : X → OnePoint X) '' K) := by
  rw [← isOpen_compl_iff, OnePoint.compl_image_coe,
    OnePoint.isOpen_iff_of_mem (s := ((↑) : X → OnePoint X) '' Kᶜ ∪ {∞}) (Set.mem_union_right _ rfl)]
  have hpre : ((↑) : X → OnePoint X) ⁻¹' ((↑) '' Kᶜ ∪ {∞}) = Kᶜ := by
    ext x
    simp [OnePoint.coe_ne_infty]
  rw [hpre, compl_compl]
  exact ⟨hK.isClosed, hK⟩

private noncomputable def toProperPartialMap {S X : Type} [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    (f : {f : S → OnePoint X // Continuous f}) : ProperPartialMap S X where
  U := f.1 ⁻¹' Set.range ((↑) : X → OnePoint X)
  isOpen_U := OnePoint.isOpen_range_coe.preimage f.2
  toFun s := Classical.choose s.2
  continuous_toFun := by
    have hcomp : ((↑) : X → OnePoint X) ∘ (fun s : f.1 ⁻¹' Set.range ((↑) : X → OnePoint X) =>
        Classical.choose s.2) = f.1 ∘ Subtype.val := by
      funext s
      exact Classical.choose_spec s.2
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff, hcomp]
    exact f.2.comp continuous_subtype_val
  proper K hK := by
    have himg : Subtype.val '' ((fun s : f.1 ⁻¹' Set.range ((↑) : X → OnePoint X) =>
        Classical.choose s.2) ⁻¹' K) = f.1 ⁻¹' (((↑) : X → OnePoint X) '' K) := by
      ext s
      constructor
      · rintro ⟨⟨s', hs'⟩, hmem, rfl⟩
        exact ⟨Classical.choose hs', hmem, Classical.choose_spec hs'⟩
      · rintro ⟨x, hxK, hfx⟩
        have hs : s ∈ f.1 ⁻¹' Set.range ((↑) : X → OnePoint X) := ⟨x, hfx⟩
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        have hspec : Classical.choose hs = x :=
          OnePoint.coe_injective ((Classical.choose_spec hs).trans hfx.symm)
        change Classical.choose hs ∈ K
        rw [hspec]
        exact hxK
    rw [himg]
    exact (isClosed_image_coe_of_compact hK).preimage f.2

private noncomputable def ofProperPartialMap {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (m : ProperPartialMap S X) : {f : S → OnePoint X // Continuous f} :=
  ⟨fun s => by classical exact if hs : s ∈ m.U then (m.toFun ⟨s, hs⟩ : OnePoint X) else ∞, by
    classical
    rw [continuous_def]
    intro V hV
    by_cases hinf : ∞ ∈ V
    · rw [← isClosed_compl_iff]
      let K : Set X := ((↑) : X → OnePoint X) ⁻¹' Vᶜ
      have hK_compact : IsCompact K := ((OnePoint.isOpen_iff_of_mem hinf).mp hV).2
      have hpre : ((fun s => if hs : s ∈ m.U then (m.toFun ⟨s, hs⟩ : OnePoint X) else ∞) ⁻¹' V)ᶜ =
          Subtype.val '' (m.toFun ⁻¹' K) := by
        ext s
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
        by_cases hs : s ∈ m.U
        · simp only [dif_pos hs]
          exact ⟨fun hnot => ⟨s, hs, hnot, rfl⟩, fun ⟨_, _, hKmem, rfl⟩ => hKmem⟩
        · simp only [dif_neg hs, hinf, not_true_eq_false, false_iff]
          rintro ⟨_, hs', _, rfl⟩
          exact hs hs'
      rw [hpre]
      exact m.proper K hK_compact
    · have hopenX : IsOpen (((↑) : X → OnePoint X) ⁻¹' V) :=
        (OnePoint.isOpen_iff_of_notMem hinf).mp hV
      have hpre : (fun s => if hs : s ∈ m.U then (m.toFun ⟨s, hs⟩ : OnePoint X) else ∞) ⁻¹' V =
          Subtype.val '' (m.toFun ⁻¹' (((↑) : X → OnePoint X) ⁻¹' V)) := by
        ext s
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
        by_cases hs : s ∈ m.U
        · simp only [dif_pos hs]
          exact ⟨fun hmem => ⟨s, hs, hmem, rfl⟩, fun ⟨_, _, hmem, rfl⟩ => hmem⟩
        · simp only [dif_neg hs, hinf, false_iff]
          rintro ⟨_, hs', _, rfl⟩
          exact hs hs'
      rw [hpre]
      exact m.isOpen_U.isOpenMap_subtype_val _ (hopenX.preimage m.continuous_toFun)⟩

private lemma properPartialMap_eq {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {m₁ m₂ : ProperPartialMap S X} (hU : m₁.U = m₂.U)
    (hfun : ∀ s (hs₁ : s ∈ m₁.U) (hs₂ : s ∈ m₂.U), m₁.toFun ⟨s, hs₁⟩ = m₂.toFun ⟨s, hs₂⟩) :
    m₁ = m₂ := by
  cases m₁ with
  | mk U₁ hU₁ f₁ hf₁ hp₁ =>
    cases m₂ with
    | mk U₂ hU₂ f₂ hf₂ hp₂ =>
      simp only at hU hfun
      subst hU
      have hf : f₁ = f₂ := funext fun ⟨s, hs⟩ => hfun s hs hs
      subst hf
      rfl

private lemma properPartialMap_equiv {S X : Type} [TopologicalSpace S] [TopologicalSpace X] [T2Space X] :
    Nonempty ({f : S → OnePoint X // Continuous f} ≃ ProperPartialMap S X) := by
  classical
  refine ⟨⟨toProperPartialMap, ofProperPartialMap, ?_, ?_⟩⟩
  · intro f
    ext s
    change (if hs : s ∈ f.1 ⁻¹' Set.range ((↑) : X → OnePoint X) then
      ((Classical.choose hs : X) : OnePoint X) else ∞) = f.1 s
    by_cases hs : s ∈ f.1 ⁻¹' Set.range ((↑) : X → OnePoint X)
    · rw [dif_pos hs]
      exact Classical.choose_spec hs
    · rw [dif_neg hs]
      exact (OnePoint.notMem_range_coe_iff.mp hs).symm
  · intro m
    have hU : (toProperPartialMap (ofProperPartialMap m)).U = m.U := by
      ext s
      simp only [toProperPartialMap, ofProperPartialMap, Set.mem_preimage, Set.mem_range]
      by_cases hs : s ∈ m.U
      · simp only [dif_pos hs]
        exact ⟨fun _ => hs, fun _ => ⟨m.toFun ⟨s, hs⟩, rfl⟩⟩
      · simp only [dif_neg hs]
        exact ⟨fun ⟨x, hx⟩ => False.elim (OnePoint.coe_ne_infty x hx), fun h => False.elim (hs h)⟩
    refine properPartialMap_eq hU fun s hs₁ hs₂ => ?_
    apply OnePoint.coe_injective
    have hspec := Classical.choose_spec hs₁
    change ((Classical.choose hs₁ : X) : OnePoint X) = (m.toFun ⟨s, hs₂⟩ : OnePoint X)
    rw [hspec]
    simp only [ofProperPartialMap, dif_pos hs₂]

end ProperPartialMaps

section CondensedC0

private lemma continuous_ultrafilter_lim {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    Continuous (fun u : Ultrafilter K => u.lim) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  obtain ⟨W, hW_open, huW, hW_sub⟩ :=
    isCompact_singleton.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr (Set.singleton_subset_iff.mpr hu))
  refine ⟨{v : Ultrafilter K | W ∈ v}, ?_, ?_, ?_⟩
  · intro v hv
    have hv_le : (v : Filter K) ≤ nhds v.lim := Ultrafilter.le_nhds_lim v
    exact hW_sub (mem_closure_iff_nhds.mpr fun s hs => v.nonempty_of_mem (Filter.inter_mem (hv_le hs) hv))
  · exact ultrafilter_isOpen_basic W
  · exact (Ultrafilter.le_nhds_lim u) (hW_open.mem_nhds (huW rfl))

private noncomputable def evalPointedCondHom {X : Type} [TopologicalSpace X]
    (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0))
    (z : OnePoint X) : ℂ :=
  (η.app PUnit ⟨fun _ => z, continuous_const⟩).1 ()

private lemma evalPointedCondHom_infty {X : Type} [TopologicalSpace X]
    (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)) :
    evalPointedCondHom η ∞ = 0 := by
  have h := η.map_pt PUnit
  exact congrArg (fun f : (pointedCondOfTop ℂ 0).toCondSet.obj PUnit => f.1 ()) h

private lemma pointedCondHom_eq_eval {X : Type} [TopologicalSpace X]
    (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0))
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    (h : (condOfTop (OnePoint X)).obj S) (s : S) :
    (η.app S h).1 s = evalPointedCondHom η (h.1 s) := by
  have hnat := η.natural (fun _ : PUnit => s) continuous_const h
  exact congrArg (fun f : (condOfTop ℂ).obj PUnit => f.1 ()) hnat.symm

private lemma evalPointedCondHom_continuous {X : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X]
    (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)) :
    Continuous (evalPointedCondHom η) := by
  have : T2Space (OnePoint X) := inferInstance
  let limMap : (condOfTop (OnePoint X)).obj (Ultrafilter (OnePoint X)) :=
    ⟨fun u => u.lim, continuous_ultrafilter_lim⟩
  have hcomp_cont : Continuous (evalPointedCondHom η ∘ limMap.1) := by
    have hfun : evalPointedCondHom η ∘ limMap.1 = (η.app (Ultrafilter (OnePoint X)) limMap).1 := by
      funext u
      exact (pointedCondHom_eq_eval η limMap u).symm
    rw [hfun]
    exact (η.app (Ultrafilter (OnePoint X)) limMap).2
  have hsurj : Function.Surjective limMap.1 := fun z =>
    ⟨pure z, tendsto_nhds_unique (show Filter.Tendsto id (pure z : Ultrafilter (OnePoint X)) (nhds (limMap.1 (pure z))) from Ultrafilter.le_nhds_lim (pure z)) (pure_le_nhds z)⟩
  have hq := limMap.2.isClosedMap.isQuotientMap limMap.2 hsurj
  exact hq.continuous_iff.mpr hcomp_cont

private lemma vanishesAtInfty_of_onePoint {X : Type} [TopologicalSpace X]
    (f : OnePoint X → ℂ) (hf : Continuous f) (hinf : f ∞ = 0) :
    VanishesAtInfty X (fun x => f (x : OnePoint X)) := by
  refine ⟨hf.comp OnePoint.continuous_coe, fun ε hε => ?_⟩
  let V : Set (OnePoint X) := f ⁻¹' Metric.ball 0 ε
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage hf
  have hV_inf : ∞ ∈ V := by simp [V, hinf, hε]
  have hK : IsCompact (((↑) : X → OnePoint X) ⁻¹' V)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hV_inf).mp hV_open).2
  refine ⟨(((↑) : X → OnePoint X) ⁻¹' V)ᶜ, hK, fun x hx => ?_⟩
  have hxV : (x : OnePoint X) ∈ V := by
    by_contra hnot
    exact hx hnot
  simpa [V, dist_zero_right] using hxV

private lemma onePoint_of_vanishesAtInfty {X : Type} [TopologicalSpace X] [T2Space X]
    (g : X → ℂ) (hg : VanishesAtInfty X g) :
    Continuous (OnePoint.rec (0 : ℂ) g : OnePoint X → ℂ) := by
  rw [continuous_iff_continuousAt]
  intro z
  cases z using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    intro s hs
    rw [Metric.mem_nhds_iff] at hs
    rcases hs with ⟨ε, hε, hsε⟩
    rcases hg.2 ε hε with ⟨K, hK_comp, hK_bd⟩
    refine ⟨K, hK_comp.isClosed, hK_comp, fun x hx => hsε ?_⟩
    change dist (g x) 0 < ε
    simpa [dist_zero_right] using hK_bd x hx
  | coe x =>
    exact OnePoint.continuousAt_coe.mpr hg.1.continuousAt

private noncomputable def phiCondToC0 {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (η : PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)) :
    {g : X → ℂ // VanishesAtInfty X g} :=
  ⟨fun x => evalPointedCondHom η (x : OnePoint X),
    vanishesAtInfty_of_onePoint (evalPointedCondHom η) (evalPointedCondHom_continuous η)
      (evalPointedCondHom_infty η)⟩

private noncomputable def c0ToPhiCond {X : Type} [TopologicalSpace X] [T2Space X]
    (g : {g : X → ℂ // VanishesAtInfty X g}) :
    PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0) where
  app _ _ _ _ _ h := ⟨(OnePoint.rec (0 : ℂ) g.1) ∘ h.1,
    (onePoint_of_vanishesAtInfty g.1 g.2).comp h.2⟩
  natural _ _ _ := Subtype.ext rfl
  map_pt _ _ _ _ _ := Subtype.ext rfl

private lemma isC0AlgEquiv_phiCondToC0 {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    IsC0AlgEquiv X (phiCondToC0 (X := X)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro η₁ η₂ hEq
    have hf : evalPointedCondHom η₁ = evalPointedCondHom η₂ := by
      funext z
      cases z using OnePoint.rec with
      | infty => exact (evalPointedCondHom_infty η₁).trans (evalPointedCondHom_infty η₂).symm
      | coe x => exact congrArg (fun g : {g : X → ℂ // VanishesAtInfty X g} => g.1 x) hEq
    cases η₁ with
    | mk app₁ nat₁ pt₁ =>
      cases η₂ with
      | mk app₂ nat₂ pt₂ =>
        congr 1
        funext S _ _ _ _ h
        apply Subtype.ext
        funext s
        rw [pointedCondHom_eq_eval ⟨app₁, nat₁, pt₁⟩ h s,
            pointedCondHom_eq_eval ⟨app₂, nat₂, pt₂⟩ h s, hf]
  · intro g
    refine ⟨c0ToPhiCond g, Subtype.ext (funext fun _ => rfl)⟩
  · intro η₁ η₂ x
    refine ⟨fun S _ _ _ _ h s hx => ?_, fun η c ηc hc => ?_, fun ηs hs => ?_, fun ηm hm => ?_⟩
    · rw [pointedCondHom_eq_eval η₁ h s, hx]
      rfl
    · exact hc PUnit ⟨fun _ => (x : OnePoint X), continuous_const⟩ ()
    · exact hs PUnit ⟨fun _ => (x : OnePoint X), continuous_const⟩ ()
    · exact hm PUnit ⟨fun _ => (x : OnePoint X), continuous_const⟩ ()

private noncomputable def psiOnePointToC0 {X : Type} [TopologicalSpace X]
    (f : {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0}) :
    {g : X → ℂ // VanishesAtInfty X g} :=
  ⟨fun x => f.1 (x : OnePoint X), vanishesAtInfty_of_onePoint f.1 f.2.1 f.2.2⟩

private lemma psiOnePointToC0_bijective {X : Type} [TopologicalSpace X] [T2Space X] :
    Function.Bijective (psiOnePointToC0 (X := X)) := by
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hEq
    apply Subtype.ext
    funext z
    cases z using OnePoint.rec with
    | infty => exact f₁.2.2.trans f₂.2.2.symm
    | coe x => exact congrArg (fun g : {g : X → ℂ // VanishesAtInfty X g} => g.1 x) hEq
  · intro g
    refine ⟨⟨OnePoint.rec 0 g.1, onePoint_of_vanishesAtInfty g.1 g.2, rfl⟩,
      Subtype.ext (funext fun _ => rfl)⟩

end CondensedC0

section NonFunctoriality

private lemma not_functorial_nat_to_unit :
    ¬ ∃ F : OnePoint ℕ → OnePoint Unit,
      Continuous F ∧ F ∞ = ∞ ∧ ∀ n : ℕ, F (n : OnePoint ℕ) = ((() : Unit) : OnePoint Unit) := by
  rintro ⟨F, hF_cont, hF_inf, hF_nat⟩
  have hopen_inf_unit : IsOpen ({∞} : Set (OnePoint Unit)) := by
    rw [OnePoint.isOpen_iff_of_mem (s := {∞}) rfl]
    have hpre : ((↑) : Unit → OnePoint Unit) ⁻¹' {∞} = ∅ := OnePoint.coe_preimage_infty
    rw [hpre, Set.compl_empty]
    exact ⟨isClosed_univ, isCompact_univ⟩
  have hopen_pre : IsOpen (F ⁻¹' {∞}) := hopen_inf_unit.preimage hF_cont
  have hmem_inf : ∞ ∈ F ⁻¹' {∞} := hF_inf
  have hcomp_nat : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' (F ⁻¹' {∞}))ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hmem_inf).mp hopen_pre).2
  have hpre_empty : ((↑) : ℕ → OnePoint ℕ) ⁻¹' (F ⁻¹' {∞}) = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rw [hF_nat n]
    exact OnePoint.coe_ne_infty ()
  rw [hpre_empty, Set.compl_empty] at hcomp_nat
  exact Set.infinite_univ hcomp_nat.finite_of_discrete

end NonFunctoriality

end OMA.P_mo_446869

theorem OMA.solution : type_of% @OMA.S_mo_446869.main := by
  refine ⟨fun X _ _ _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S _ _ _ _
    exact OMA.P_mo_446869.properPartialMap_equiv
  · exact ⟨OMA.P_mo_446869.phiCondToC0, OMA.P_mo_446869.isC0AlgEquiv_phiCondToC0⟩
  · exact ⟨OMA.P_mo_446869.psiOnePointToC0, OMA.P_mo_446869.psiOnePointToC0_bijective,
      fun _ _ => rfl⟩
  · exact OMA.P_mo_446869.not_functorial_nat_to_unit
