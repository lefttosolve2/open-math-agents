import OMAStatements.S_mo_13479
import Mathlib

/-!
Counterexample: the line with two origins. Take `E = ℝ¹` and `X = Option E`, where `some x` are the
points of one copy of `E` and `none` is a second origin; `X` carries the quotient topology of two
copies of `E` glued along `E \ {0}`. The map `X → E` sending `none` to `0` is a surjective local
homeomorphism and `X` is connected, but the two origins lie in one fibre and cannot be separated,
whereas a covering map is a separated map (`IsCoveringMap.isSeparatedMap`).
-/

open OMA.S_mo_13479

namespace PF12_mo_13479

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable def g : E ⊕ E → Option E
  | .inl x => some x
  | .inr x => if x = 0 then none else some x

noncomputable def jr (x : E) : Option E := if x = 0 then none else some x

theorem exists_ne_mem {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) : ∃ x ∈ U, x ≠ 0 := by
  have h1 : ∀ᶠ x in nhdsWithin (0 : E) {0}ᶜ, x ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0)
  have h2 : ∀ᶠ x in nhdsWithin (0 : E) {0}ᶜ, x ∈ ({0}ᶜ : Set E) := self_mem_nhdsWithin
  have h := h1.and h2
  obtain ⟨x, hx, hx0⟩ := h.exists
  exact ⟨x, hx, hx0⟩

end PF12_mo_13479

open PF12_mo_13479

theorem OMA.solution : type_of% @OMA.S_mo_13479.main := by
  intro H
  letI tX : TopologicalSpace (Option E) := TopologicalSpace.coinduced g inferInstance
  have hopen : ∀ W : Set (Option E), IsOpen W ↔
      IsOpen {x : E | some x ∈ W} ∧ IsOpen {x : E | jr x ∈ W} := by
    intro W
    change IsOpen (g ⁻¹' W) ↔ _
    rw [isOpen_sum_iff]
    rfl
  have hcl : Continuous (some : E → Option E) :=
    (continuous_coinduced_rng (f := g)).comp continuous_inl
  have hcr : Continuous jr := (continuous_coinduced_rng (f := g)).comp continuous_inr
  have hjr_inj : Function.Injective jr := by
    intro a b h
    unfold jr at h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all
  have hl : Topology.IsOpenEmbedding (some : E → Option E) := by
    refine .of_continuous_injective_isOpenMap hcl (Option.some_injective _) ?_
    intro V hV
    rw [hopen]
    constructor
    · convert hV using 1
      ext x; simp
    · convert hV.inter (isOpen_compl_singleton (x := (0 : E))) using 1
      ext x
      by_cases hx : x = 0 <;> simp [jr, hx]
  have hr : Topology.IsOpenEmbedding jr := by
    refine .of_continuous_injective_isOpenMap hcr hjr_inj ?_
    intro V hV
    rw [hopen]
    constructor
    · convert hV.inter (isOpen_compl_singleton (x := (0 : E))) using 1
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        by_cases hy0 : y = 0
        · simp [jr, hy0] at hyx
        · simp only [jr, hy0, if_false, Option.some.injEq] at hyx
          subst hyx
          exact ⟨hy, hy0⟩
      · rintro ⟨hx, hx0⟩
        exact ⟨x, hx, by simp [jr, show x ≠ 0 from hx0]⟩
    · convert hV using 1
      ext x
      simp [hjr_inj.eq_iff]
  let f : Option E → E := fun o => o.getD 0
  have hfr : ∀ b, f (jr b) = b := by
    intro b; by_cases hb : b = 0 <;> simp [f, jr, hb]
  haveI : ConnectedSpace (Option E) := by
    rw [connectedSpace_iff_univ]
    have hu : (Set.univ : Set (Option E)) = Set.range some ∪ Set.range jr := by
      ext o
      rcases o with _ | a
      · exact ⟨fun _ => Or.inr ⟨0, by simp [jr]⟩, fun _ => trivial⟩
      · exact ⟨fun _ => Or.inl ⟨a, rfl⟩, fun _ => trivial⟩
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    rw [hu]
    exact IsConnected.union ⟨some e, ⟨e, rfl⟩, ⟨e, by simp [jr, he]⟩⟩
      (isConnected_range hcl) (isConnected_range hcr)
  have hloc : IsLocalHomeomorph f := by
    refine IsLocalHomeomorph.mk f fun x => ?_
    rcases x with _ | a
    · refine ⟨(hr.toOpenPartialHomeomorph jr).symm, ?_, ?_⟩
      · simp only [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨0, by simp [jr]⟩
      · rintro y hy
        simp only [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
        obtain ⟨b, rfl⟩ := hy
        rw [hr.toOpenPartialHomeomorph_left_inv, hfr]
    · refine ⟨(hl.toOpenPartialHomeomorph some).symm, ?_, ?_⟩
      · simp only [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨a, rfl⟩
      · rintro y hy
        simp only [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
        obtain ⟨b, rfl⟩ := hy
        rw [hl.toOpenPartialHomeomorph_left_inv]
        rfl
  have hcov := H 1 (Option E) f hloc (fun y => ⟨some y, rfl⟩)
  obtain ⟨s₁, s₂, h₁, h₂, hn, hs, hd⟩ :=
    hcov.isSeparatedMap none (some 0) rfl (by simp)
  rw [hopen] at h₁ h₂
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := exists_ne_mem (h₁.2.inter h₂.1)
    ⟨by simpa [jr] using hn, hs⟩
  simp only [Set.mem_setOf_eq, jr, hx0, if_false] at hx1 hx2
  exact Set.disjoint_left.1 hd hx1 hx2
