import OMAStatements.S_mo_326711

namespace OMA.X_mo_326711
open Set OMA.S_mo_326711

theorem smul_tuple {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G) (x : ι → G) (g : G) :
    g • tuplePoint H x = fun i => (QuotientGroup.mk (g * x i) : G ⧸ H i) := by
  funext i; rfl

theorem smul_eq_iff {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G) (x : ι → G)
    (g h : G) : g • tuplePoint H x = h • tuplePoint H x ↔ g⁻¹ * h ∈ commonStabilizer H x := by
  rw [smul_tuple, smul_tuple, funext_iff]
  simp only [commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap, QuotientGroup.eq]
  apply forall_congr'
  intro i
  simp [MulAut.conj_symm_apply, mul_assoc]

end OMA.X_mo_326711

open Set OMA.S_mo_326711 OMA.X_mo_326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ ι H x
    let F : G ⧸ commonStabilizer H x → ↥(MulAction.orbit G (tuplePoint H x)) :=
      Quotient.lift (fun g => ⟨g • tuplePoint H x, MulAction.mem_orbit _ g⟩) (fun a b hab =>
        Subtype.ext ((smul_eq_iff H x a b).2 (QuotientGroup.leftRel_apply.mp hab)))
    have hF : ∀ g : G, F (QuotientGroup.mk g) = ⟨g • tuplePoint H x, MulAction.mem_orbit _ g⟩ :=
      fun g => rfl
    have hinj : Function.Injective F := by
      intro a b hab
      induction a using QuotientGroup.induction_on with | H g => ?_
      induction b using QuotientGroup.induction_on with | H h => ?_
      rw [hF, hF] at hab
      exact QuotientGroup.eq.mpr ((smul_eq_iff H x g h).1 (congrArg Subtype.val hab))
    have hsurj : Function.Surjective F := by
      rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_, ?_, ?_⟩
    · show Continuous F
      apply Continuous.quotient_lift
      apply Continuous.subtype_mk
      have : (fun g : G => g • tuplePoint H x) =
          fun g : G => fun i => (QuotientGroup.mk (g * x i) : G ⧸ H i) := by
        funext g; exact smul_tuple H x g
      rw [this]
      exact continuous_pi (fun i => continuous_quot_mk.comp (continuous_mul_right (x i)))
    · intro g i; rfl
    · intro g z
      induction z using QuotientGroup.induction_on with | H h => ?_
      show (F (QuotientGroup.mk (g * h))).val = g • (F (QuotientGroup.mk h)).val
      rw [hF, hF]
      exact mul_smul g h _
  · intro G _ H K
    constructor
    · intro hall g
      obtain ⟨a, ha⟩ := hall (QuotientGroup.mk g⁻¹, QuotientGroup.mk 1)
      simp only [identityPair, Prod.smul_mk, Prod.mk.injEq] at ha
      obtain ⟨h1, h2⟩ := ha
      have e1 : (QuotientGroup.mk (a * 1) : G ⧸ H) = QuotientGroup.mk g⁻¹ := h1
      have e2 : (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk 1 := h2
      rw [QuotientGroup.eq] at e1 e2
      simp only [mul_one, one_mul, inv_mem_iff] at e1 e2
      -- e1 : a⁻¹ * g⁻¹ ∈ H, e2 : a ∈ K
      refine ⟨(a⁻¹ * g⁻¹)⁻¹, inv_mem e1, a⁻¹, inv_mem e2, ?_⟩
      group
    · intro hHK y
      obtain ⟨a, b⟩ := y
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      obtain ⟨h, hh, k, hk, hhk⟩ := hHK (a⁻¹ * b)
      refine ⟨a * h, ?_⟩
      simp only [identityPair, Prod.smul_mk, Prod.mk.injEq]
      constructor
      · show (QuotientGroup.mk (a * h * 1) : G ⧸ H) = QuotientGroup.mk a
        rw [QuotientGroup.eq]; simpa [mul_assoc] using inv_mem hh
      · show (QuotientGroup.mk (a * h * 1) : G ⧸ K) = QuotientGroup.mk b
        rw [QuotientGroup.eq]
        have : b = a * h * k := by rw [mul_assoc, hhk]; group
        rw [this]; simpa [mul_assoc] using hk
