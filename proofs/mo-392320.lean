import OMAStatements.S_mo_392320
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgirr
  haveI : Fact (Irreducible g) := ⟨hgirr⟩
  have hroot : ∀ {L : Type} [Field L] (p : L[X]), p.natDegree = 3 →
      (¬ Irreducible p ↔ ∃ a, p.IsRoot a) := by
    intro L _ p hp
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
      exact ⟨a, (mem_roots hp0).mp ha⟩
    · rintro ⟨a, ha⟩ h0
      have := (mem_roots hp0).mpr ha
      rw [h0] at this
      simp at this
  have hfm : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [natDegree_map]; exact hf
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hmapRoot : ∀ a : AdjoinRoot g,
      (f.map (algebraMap ℚ (AdjoinRoot g))).IsRoot a ↔ aeval a f = 0 := by
    intro a
    rw [IsRoot.def, eval_map_algebraMap]
  have hfinK : Module.finrank ℚ (AdjoinRoot g) = 3 := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim, hg]
  refine Iff.trans (hroot _ hfm) ?_
  constructor
  · rintro ⟨α, hα⟩
    replace hα := (hmapRoot α).mp hα
    by_cases hfirr : Irreducible f
    · right
      haveI : Fact (Irreducible f) := ⟨hfirr⟩
      have hfinF : Module.finrank ℚ (AdjoinRoot f) = 3 := by
        rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hf]
      let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) α hα
      have hinj : Function.Injective φ := φ.toRingHom.injective
      haveI : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
      haveI : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
          (by rw [hfinF, hfinK])).mp hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left; exact hfirr
  · rintro (h | h)
    · obtain ⟨r, hr⟩ := (hroot f hf).mp h
      refine ⟨algebraMap ℚ (AdjoinRoot g) r, (hmapRoot _).mpr ?_⟩
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hr.eq_zero, map_zero]
    · obtain ⟨e⟩ := h
      refine ⟨e (AdjoinRoot.root f), (hmapRoot _).mpr ?_⟩
      have h1 : aeval (e (AdjoinRoot.root f)) f = e (aeval (AdjoinRoot.root f) f) :=
        Polynomial.aeval_algHom_apply e.toAlgHom _ _
      rw [h1, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]