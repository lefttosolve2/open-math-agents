import OMAStatements.S_mo_462863
import Mathlib.Tactic

namespace OMA.P_mo_462863

open OMA.S_mo_462863

private lemma metricCut_isometry {M : Type*} [MetricSpace M] (e : M ≃ᵢ M) (p q : M) :
    metricCut (e p) q ↔ metricCut p (e.symm q) := by
  constructor
  · rintro ⟨r, c, hr, hc0, hcr, hdist, hmax⟩
    refine ⟨r, fun u => e.symm (c u), hr, by simp [hc0], by simp [hcr], ?_, ?_⟩
    · intro u hu v hv
      rw [e.symm.dist_eq, hdist u hu v hv]
    · rintro ⟨R, d, hR, hdeq, hddist⟩
      apply hmax
      refine ⟨R, fun u => e (d u), hR, ?_, ?_⟩
      · intro u hu
        dsimp only
        rw [hdeq u hu, e.apply_symm_apply]
      · intro u hu v hv
        rw [e.dist_eq, hddist u hu v hv]
  · rintro ⟨r, c, hr, hc0, hcr, hdist, hmax⟩
    refine ⟨r, fun u => e (c u), hr, by simp [hc0], by simp [hcr], ?_, ?_⟩
    · intro u hu v hv
      rw [e.dist_eq, hdist u hu v hv]
    · rintro ⟨R, d, hR, hdeq, hddist⟩
      apply hmax
      refine ⟨R, fun u => e.symm (d u), hR, ?_, ?_⟩
      · intro u hu
        dsimp only
        rw [hdeq u hu, e.symm_apply_apply]
      · intro u hu v hv
        rw [e.symm.dist_eq, hddist u hu v hv]

lemma main_proof : type_of% @OMA.S_mo_462863.main := by
  intro M _ _ _ α t T hcont hT hclosed
  let C : Set M := {q | metricCut (α 0) q}
  have heq : {q | ∃ s ∈ Set.Icc 0 t, metricCut (α s) q} =
      Prod.snd '' ((Set.Icc 0 t ×ˢ (Set.univ : Set M)) ∩ (fun z : ℝ × M => (T z.1).symm z.2) ⁻¹' C) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_preimage, Prod.exists, exists_eq_right, C]
    constructor
    · rintro ⟨s, hs, hcut⟩
      refine ⟨s, hs, ?_⟩
      rw [← hT s] at hcut
      exact (metricCut_isometry (T s) (α 0) q).mp hcut
    · rintro ⟨s, hs, hcut⟩
      refine ⟨s, hs, ?_⟩
      rw [← hT s]
      exact (metricCut_isometry (T s) (α 0) q).mpr hcut
  rw [heq]
  apply IsClosed.measurableSet
  have hcomp : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
  have hpre : IsClosed ((fun z : ℝ × M => (T z.1).symm z.2) ⁻¹' C) := hclosed.preimage hcont
  let K : Set (Set.Icc (0 : ℝ) t × M) :=
    (fun z : Set.Icc (0 : ℝ) t × M => (T z.1.1).symm z.2) ⁻¹' C
  have hK : IsClosed K := hclosed.preimage (hcont.comp (continuous_subtype_val.prodMap continuous_id))
  have himg : Prod.snd '' ((Set.Icc 0 t ×ˢ (Set.univ : Set M)) ∩ (fun z : ℝ × M => (T z.1).symm z.2) ⁻¹' C) =
      Prod.snd '' K := by
    ext q
    simp [K]
  rw [himg]
  have : CompactSpace (Set.Icc (0 : ℝ) t) := isCompact_iff_compactSpace.mp hcomp
  exact isClosedMap_snd_of_compactSpace K hK

end OMA.P_mo_462863

theorem OMA.solution : type_of% @OMA.S_mo_462863.main :=
  OMA.P_mo_462863.main_proof
