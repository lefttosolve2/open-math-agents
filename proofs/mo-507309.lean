import OMAStatements.S_mo_507309

open OMA.S_mo_507309

namespace OMA.P_mo_507309

theorem trivialClass (E : NormData) (P : E.Principal)
    (ha : P.WeakApproximation) (ho : E.OpenNormCosets) (hf : E.nonsplit.Finite) :
    ∀ c : P.ClassCokernel, c = 0 := by
  classical
  intro c
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (P.lower ⊔ E.ideleNorm.range) c
  let O (v : E.Place) := {b : E.Lower v | a.1 v - b ∈ (E.norm v).range}
  obtain ⟨x, hx⟩ := ha hf.toFinset O (fun v _ => ho v (a.1 v)) (fun v _ =>
    ⟨a.1 v, by change a.1 v - a.1 v ∈ (E.norm v).range; simp⟩)
  let d : E.LowerIdele := a - x.1
  have hy (v : E.Place) : ∃ y : E.Upper v, E.norm v y = d.1 v ∧
      (v ∉ E.nonsplit → d.1 v ∈ E.lowerUnit v → y ∈ E.upperUnit v) := by
    by_cases hs : v ∈ E.nonsplit
    · have hm := hx v (hf.mem_toFinset.mpr hs)
      change d.1 v ∈ (E.norm v).range at hm
      obtain ⟨y, hy⟩ := hm
      exact ⟨y, hy, fun hn => (hn hs).elim⟩
    · have hr : v ∉ E.ramified := fun h => hs (Or.inl h)
      have hd : E.residueDegree v = 1 := by
        by_contra h
        exact hs (Or.inr h)
      by_cases hu : d.1 v ∈ E.lowerUnit v
      · obtain ⟨y, hym, hye⟩ := E.unitNorm_split v hr hd _ hu
        exact ⟨y, hye, fun _ _ => hym⟩
      · obtain ⟨y, hy⟩ := E.localNorm_split v hr hd (d.1 v)
        exact ⟨y, hy, fun _ h => (hu h).elim⟩
  choose y hye hyu using hy
  let b : E.UpperIdele := ⟨y, (hf.union d.2).subset (by
    intro v hv
    by_contra hn
    exact hv (hyu v (fun h => hn (Or.inl h)) (by
      by_contra h
      exact hn (Or.inr h))) )⟩
  have hb : E.ideleNorm b = d := Subtype.ext (funext hye)
  change ((a : P.ClassCokernel) = 0)
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  exact AddSubgroup.mem_sup.mpr ⟨x.1, x.2, d, ⟨b, hb⟩, by dsimp [d]; abel⟩

theorem manyDivisors (E : NormData) (hi : E.nonsplit.Infinite) :
    Infinite E.DivisorCokernel := by
  classical
  haveI : Infinite (E.nonsplit \ E.ramified : Set E.Place) :=
    Set.infinite_coe_iff.mpr (hi.sdiff E.ramified_finite)
  let delta (v : E.Place) : Divisor E.Place := ⟨fun w => if w = v then 1 else 0,
    (Set.finite_singleton v).subset (by
      intro w hw
      change w = v
      by_contra h
      exact hw (by simp [h]))⟩
  apply Infinite.of_injective (fun v : (E.nonsplit \ E.ramified : Set E.Place) =>
    (delta v.1 : E.DivisorCokernel))
  intro v w h
  apply Subtype.ext
  by_contra hn
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hzv := congrArg (fun d : Divisor E.Place => d.1 v.1) hz
  change (E.residueDegree v.1 : ℤ) * z.1 v.1 =
    (if v.1 = v.1 then 1 else 0) - (if v.1 = w.1 then 1 else 0) at hzv
  simp [hn] at hzv
  have hd : E.residueDegree v.1 ∣ 1 := by
    refine ⟨(z.1 v.1).natAbs, ?_⟩
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs hzv).symm
  exact (v.2.1.resolve_left v.2.2) (Nat.eq_one_of_dvd_one hd)

theorem divisorSurjective (E : NormData) : Function.Surjective E.lowerDivisor := by
  classical
  intro d
  have h (v : E.Place) : ∃ a : E.Lower v, E.lowerVal v a = d.1 v ∧
      (d.1 v = 0 → a ∈ E.lowerUnit v) := by
    by_cases he : d.1 v = 0
    · exact ⟨0, by simp [he], fun _ => (E.lowerUnit v).zero_mem⟩
    · obtain ⟨a, ha⟩ := E.lowerVal_surjective v (d.1 v)
      exact ⟨a, ha, fun h => (he h).elim⟩
  choose a hav hau using h
  refine ⟨⟨a, d.2.subset (fun v hv hz => hv (hau v hz))⟩, ?_⟩
  exact Subtype.ext (funext hav)

end OMA.P_mo_507309

open OMA.P_mo_507309

theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  classical
  intro G _ _ _ E P M hclass hcyc
  have hn : E.nonsplit.Infinite := by
    intro hf
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let I := M g
    have hfi : I.extension.nonsplit.Finite := (hf.biUnion (fun v _ => I.finite_fiber v)).subset (by
      intro v hv
      exact Set.mem_iUnion₂.mpr ⟨I.below v, I.nonsplit_below v hv, rfl⟩)
    obtain ⟨e⟩ := hcyc g
    let z : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
    have h := congrArg e (trivialClass I.extension I.principal I.approximation I.open_norm hfi
      (e.symm z))
    have h' := congrArg e (trivialClass I.extension I.principal I.approximation I.open_norm hfi
      (e.symm 1))
    exact hg (congrArg Subtype.val ((e.apply_symm_apply z).symm.trans
      (h.trans (h'.symm.trans (e.apply_symm_apply 1)))))
  haveI hd := manyDivisors E hn
  have hm : E.ideleNorm.range ≤ (divisorNorm E.residueDegree).range.comap E.lowerDivisor := by
    rintro _ ⟨b, rfl⟩
    exact ⟨E.upperDivisor b, Subtype.ext (funext fun v => (E.norm_valuation v (b.1 v)).symm)⟩
  haveI hi : Infinite E.IdeleCokernel :=
    Infinite.of_surjective _ (QuotientAddGroup.map_surjective_of_surjective _ _ E.lowerDivisor
      ((QuotientAddGroup.mk'_surjective _).comp (divisorSurjective E)) hm)
  refine ⟨hn, hd, hi, ?_⟩
  cases finite_or_infinite P.PrincipalCokernel with
  | inr hp => exact hp
  | inl hp =>
    let j : P.PrincipalCokernel →+ E.IdeleCokernel :=
      QuotientAddGroup.map _ _ P.lower.subtype (by
        rintro _ ⟨b, rfl⟩
        exact ⟨b.1, rfl⟩)
    let q : E.IdeleCokernel →+ P.ClassCokernel :=
      QuotientAddGroup.map _ _ (AddMonoidHom.id _) le_sup_right
    have hk : q.ker ≤ j.range := by
      intro c hc
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective E.ideleNorm.range c
      have ha : a ∈ P.lower ⊔ E.ideleNorm.range :=
        (QuotientAddGroup.eq_zero_iff a).mp hc
      obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp ha
      exact ⟨QuotientAddGroup.mk' P.principalNorm.range ⟨x, hx⟩,
        QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using E.ideleNorm.range.neg_mem hy)⟩
    letI := Fintype.ofFinite P.PrincipalCokernel
    letI := Fintype.ofFinite P.ClassCokernel
    letI := AddGroup.fintypeOfKerLeRange j q hk
    exact (not_finite E.IdeleCokernel).elim
