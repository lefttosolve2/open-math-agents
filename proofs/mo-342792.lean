import OMAStatements.S_mo_342792

namespace OMA.P_mo_342792

open OMA.S_mo_342792

private lemma isOrbitPushforward_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup G) : IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, fun Y _ u hu => ?_⟩
  have hstab : ∀ k ∈ K, f k • u (QuotientGroup.mk 1) = u (QuotientGroup.mk 1) := by
    intro k hk
    rw [← hu k (QuotientGroup.mk 1)]
    congr 1
    change QuotientGroup.mk (k * 1) = QuotientGroup.mk (1 : G)
    rw [mul_one, QuotientGroup.eq]
    simpa using K.inv_mem hk
  have hwell : ∀ h₁ h₂ : H, QuotientGroup.mk (s := K.map f) h₁ = QuotientGroup.mk (s := K.map f) h₂ →
      h₁ • u (QuotientGroup.mk 1) = h₂ • u (QuotientGroup.mk 1) := by
    intro h₁ h₂ hq
    rw [QuotientGroup.eq] at hq
    rcases hq with ⟨k, hk, hfk⟩
    have hmul : h₂ = h₁ * f k := by
      rw [hfk, mul_inv_cancel_left]
    rw [hmul, mul_smul, hstab k hk]
  let v : H ⧸ K.map f → Y := Quotient.lift (fun h : H => h • u (QuotientGroup.mk 1))
    (fun h₁ h₂ hrel => hwell h₁ h₂ (Quotient.sound hrel))
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H h₀ =>
      change (h * h₀) • u (QuotientGroup.mk 1) = h • (h₀ • u (QuotientGroup.mk 1))
      exact mul_smul h h₀ _
  · intro a
    change f a • u (QuotientGroup.mk 1) = u (QuotientGroup.mk a)
    rw [← hu a (QuotientGroup.mk 1)]
    congr 1
    change QuotientGroup.mk (a * 1) = QuotientGroup.mk a
    rw [mul_one]
  · intro w ⟨hw_act, hw_unit⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H h =>
      have h1 : w (QuotientGroup.mk (1 : H)) = u (QuotientGroup.mk 1) := by
        simpa [map_one] using hw_unit 1
      have h2 : QuotientGroup.mk (s := K.map f) h = h • QuotientGroup.mk (s := K.map f) (1 : H) := by
        change QuotientGroup.mk h = QuotientGroup.mk (h * 1)
        rw [mul_one]
      rw [h2, hw_act h, h1, ← h2]
      rfl

theorem solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => isOrbitPushforward_map f K, fun n k _ _ => ?_⟩
  have hmap : (period n).map (OMA.S_mo_342792.circleMap k) = period (k * n) := by
    ext x
    simp only [Subgroup.mem_map, period, Subgroup.mem_zpowers_iff, OMA.S_mo_342792.circleMap]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      rw [map_zpow, zpowersHom_apply]
      show (Multiplicative.ofAdd ((k * n : ℕ) : ℤ)) ^ m =
        ((Multiplicative.ofAdd (k : ℤ)) ^ (n : ℤ)) ^ m
      rw [← zpow_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul]
      congr 1
      push_cast
      ring
    · rintro ⟨m, rfl⟩
      refine ⟨(Multiplicative.ofAdd (n : ℤ)) ^ m, ⟨m, rfl⟩, ?_⟩
      rw [map_zpow, zpowersHom_apply]
      show ((Multiplicative.ofAdd (k : ℤ)) ^ (n : ℤ)) ^ m =
        (Multiplicative.ofAdd ((k * n : ℕ) : ℤ)) ^ m
      rw [← zpow_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul]
      congr 1
      push_cast
      ring
  rw [← hmap]
  exact isOrbitPushforward_map (OMA.S_mo_342792.circleMap k) (period n)

end OMA.P_mo_342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main :=
  OMA.P_mo_342792.solution
