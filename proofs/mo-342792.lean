import OMAStatements.S_mo_342792

-- Problem: Pushforward of covering maps
-- Upstream: formal-conjectures statements/mo-342792.lean (declaration OMA.S_mo_342792.main)

theorem OMA.S_mo_342792.mo342792_part1 {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    OMA.S_mo_342792.IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  have gen : ∀ g : G, u (QuotientGroup.mk g) = f g • u (QuotientGroup.mk 1) := by
    intro g
    rw [← hu]
    congr 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have key : ∀ k ∈ K, f k • u (QuotientGroup.mk 1) = u (QuotientGroup.mk 1) := by
    intro k hk
    rw [← gen]
    congr 1
    rw [QuotientGroup.eq]
    simpa using hk
  let v : H ⧸ K.map f → Y := Quotient.lift (fun h : H => h • u (QuotientGroup.mk 1)) (by
    intro a b hab
    have hab' := QuotientGroup.leftRel_apply.mp hab
    obtain ⟨k, hk, hkab⟩ := Subgroup.mem_map.mp hab'
    have hb : b = a * f k := by rw [hkab]; group
    show a • u (QuotientGroup.mk 1) = b • u (QuotientGroup.mk 1)
    rw [hb, mul_smul, key k hk])
  have vmk : ∀ h : H, v (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1) := fun h => rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H x =>
      rw [MulAction.Quotient.smul_mk, vmk, vmk, smul_eq_mul, mul_smul]
  · intro a
    rw [vmk]
    exact (gen a).symm
  · rintro w ⟨hw1, hw2⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H h =>
      have e : (QuotientGroup.mk h : H ⧸ K.map f) = h • QuotientGroup.mk 1 := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [vmk, e, hw1, ← map_one f, hw2]

theorem OMA.S_mo_342792.mo342792_period_mul (n k : ℕ) : period (k * n) = (period n).map (circleMap k) := by
  unfold period circleMap
  rw [MonoidHom.map_zpowers, zpowersHom_apply, toAdd_ofAdd, ← ofAdd_zsmul]
  congr 1
  push_cast
  simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => OMA.S_mo_342792.mo342792_part1 f K, fun n k _ _ => ?_⟩
  rw [OMA.S_mo_342792.mo342792_period_mul]
  exact OMA.S_mo_342792.mo342792_part1 _ _
