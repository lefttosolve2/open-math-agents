import OMAStatements.S_mo_436106

-- Problem: relating class number and narrow class number of a real field
-- Upstream: formal-conjectures statements/mo-436106.lean:0 (declaration OMA.S_mo_436106.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped nonZeroDivisors
open NumberField

/- Proof idea (valid for every number field K).  Let P be the subgroup of principal
fractional ideals and Q the subgroup of principal ideals with a totally positive generator.
Then Q ≤ P, the class number is the index of P, and the narrow class number is the index
of Q = [P : Q] * [I : P].  As the class number is nonzero, equality holds iff [P : Q] = 1,
i.e. P ≤ Q, i.e. every nonzero x generates the same ideal as a totally positive element;
two generators of the same principal ideal differ by a unit of the ring of integers. -/
theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  have key : ∀ (K : Type) [Field K] [NumberField K],
      OMA.S_mo_436106.narrowClassNumber K = NumberField.classNumber K ↔
        OMA.S_mo_436106.unitsRealizeElementSigns K := by
    intro K _ _
    set P := (toPrincipalIdeal (𝓞 K) K).range with hP
    set Q := (OMA.S_mo_436106.positiveElements K).map (toPrincipalIdeal (𝓞 K) K) with hQ
    have hQP : Q ≤ P := Subgroup.map_le_range _ _
    have hcl : NumberField.classNumber K = P.index := by
      rw [NumberField.classNumber, Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (ClassGroup.equiv K).toEquiv
    have hmul : Q.relIndex P * P.index = Q.index := Subgroup.relIndex_mul_index hQP
    have hpos : P.index ≠ 0 := by
      rw [← hcl]; exact NumberField.classNumber_ne_zero K
    unfold OMA.S_mo_436106.narrowClassNumber
    rw [← hQ, hcl, ← hmul]
    constructor
    · intro h
      have h1 : Q.relIndex P = 1 := by
        have := h
        nth_rewrite 2 [← one_mul P.index] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos) this
      have hPQ : P ≤ Q := Subgroup.relIndex_eq_one.mp h1
      intro x
      have hx : toPrincipalIdeal (𝓞 K) K x ∈ Q := hPQ (MonoidHom.mem_range.mpr ⟨x, rfl⟩)
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
      rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal, eq_comm,
        FractionalIdeal.spanSingleton_eq_spanSingleton] at hyx
      obtain ⟨z, hz⟩ := hyx
      refine ⟨z, fun v => ?_⟩
      rw [hz]
      exact hy v
    · intro h
      have hPQ : P ≤ Q := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨u, hu⟩ := h x
        have hne : (u • (x : K)) ≠ 0 := by
          rw [Units.smul_def, Algebra.smul_def]
          refine mul_ne_zero ?_ x.ne_zero
          exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr u.ne_zero
        refine Subgroup.mem_map.mpr ⟨Units.mk0 _ hne, fun v => hu v, ?_⟩
        rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_mk0,
          FractionalIdeal.spanSingleton_eq_spanSingleton]
        exact ⟨u⁻¹, inv_smul_smul u _⟩
      rw [Subgroup.relIndex_eq_one.mpr hPQ, one_mul]
  intro p hp ζ hζ
  letI := OMA.S_mo_436106.realNumberField hp hζ
  exact key _
