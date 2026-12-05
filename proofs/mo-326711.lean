import OMAStatements.S_mo_326711

open OMA.S_mo_326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  constructor
  · intro G _ _ _ ι H x
    have hstab : MulAction.stabilizer G (tuplePoint H x) = commonStabilizer H x := by
      ext g
      rw [MulAction.mem_stabilizer_iff, funext_iff, commonStabilizer, Subgroup.mem_iInf]
      apply forall_congr'
      intro i
      change ((QuotientGroup.mk (g * x i) : G ⧸ H i) = QuotientGroup.mk (x i)) ↔
        (x i)⁻¹ * g * x i ∈ H i
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
    rw [← hstab]
    let e := (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm
    have hmk (g : G) (i : ι) : (e (QuotientGroup.mk g)).val i =
        QuotientGroup.mk (g * x i) := rfl
    refine ⟨e, ?_, hmk, ?_⟩
    · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro i
      change Continuous (fun g : G => (e (QuotientGroup.mk g)).val i)
      simp only [hmk]
      exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
    · intro g z
      refine QuotientGroup.induction_on z fun a => ?_
      funext i
      change (e (QuotientGroup.mk (g * a))).val i = g • (e (QuotientGroup.mk a)).val i
      rw [hmk, hmk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
  · intro G _ H K
    constructor
    · intro horbit g
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp
        (horbit (QuotientGroup.mk 1, QuotientGroup.mk g))
      have hfst : (QuotientGroup.mk h : G ⧸ H) = QuotientGroup.mk 1 := by
        simpa only [identityPair, Prod.smul_fst, MulAction.Quotient.smul_mk, smul_eq_mul,
          mul_one] using congrArg Prod.fst hh
      have hsnd : (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk g := by
        simpa only [identityPair, Prod.smul_snd, MulAction.Quotient.smul_mk, smul_eq_mul,
          mul_one] using congrArg Prod.snd hh
      have hH : h ∈ H := by
        simpa only [inv_one, one_mul] using QuotientGroup.eq.mp hfst.symm
      exact ⟨h, hH, h⁻¹ * g, QuotientGroup.eq.mp hsnd, mul_inv_cancel_left h g⟩
    · intro hfactor
      rintro ⟨ya, yb⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective ya
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective yb
      obtain ⟨h, hh, k, hk, hhk⟩ := hfactor (a⁻¹ * b)
      have hab : a * h * k = b := by
        rw [mul_assoc, hhk, mul_inv_cancel_left]
      refine MulAction.mem_orbit_iff.mpr ⟨a * h, Prod.ext ?_ ?_⟩
      · simpa only [identityPair, Prod.smul_fst, MulAction.Quotient.smul_mk, smul_eq_mul,
          mul_one] using (QuotientGroup.mk_mul_of_mem a hh)
      · simp only [identityPair, Prod.smul_snd, MulAction.Quotient.smul_mk, smul_eq_mul,
          mul_one]
        rw [← hab, QuotientGroup.mk_mul_of_mem _ hk]
