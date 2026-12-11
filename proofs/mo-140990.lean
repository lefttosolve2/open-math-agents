import OMAStatements.S_mo_140990
import Mathlib

open OMA.S_mo_140990 in
theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ H
    refine ⟨?_, fun h => ⟨_, H.normalCore_normal, H.normalCore_le, h⟩⟩
    rintro ⟨N, hN, hle, hc⟩
    letI := hc
    let φ : G ⧸ N →* G ⧸ H.normalCore :=
      QuotientGroup.map N H.normalCore (MonoidHom.id G)
        (Subgroup.normal_le_normalCore.mpr hle)
    have hcont : Continuous φ := continuous_quot_lift _ QuotientGroup.continuous_mk
    have hs : Function.Surjective φ :=
      fun y => QuotientGroup.induction_on y fun g => ⟨g, rfl⟩
    exact hs.compactSpace hcont
  · intro G _ _ _
    refine ⟨⊤, inferInstance, ?_⟩
    haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    infer_instance
  · refine ⟨inferInstance, inferInstance, fun hc => ?_, ?_, ?_⟩
    · have : Finite ExampleGroup := finite_of_compact_of_discrete
      have : Finite ℤ := Finite.of_surjective (fun p : ExampleGroup => p.2) fun z => ⟨(1, z), rfl⟩
      exact not_finite ℤ
    · exact ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h => absurd (congrArg Prod.fst h) (by decide)⟩
    · refine ⟨(MonoidHom.fst _ _).ker, inferInstance, fun h => ?_, ?_⟩
      · have : (⟨Equiv.swap 0 1, 1⟩ : ExampleGroup) ∈ (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker := h ▸ Subgroup.mem_top _
        simp only [MonoidHom.ker_fst, Subgroup.mem_prod, Subgroup.mem_bot] at this
        exact absurd this.1 (by decide)
      · have := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ))).symm.toEquiv
        exact Finite.compactSpace
