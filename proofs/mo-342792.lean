import OMAStatements.S_mo_342792

namespace OMA.P_mo_342792

open OMA.S_mo_342792

private lemma isOrbitPushforward_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup G) : IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, fun Y _ u hu => ?_⟩
  have hrel : ∀ h₁ h₂ : H, (QuotientGroup.leftRel (K.map f)) h₁ h₂ →
      h₁ • u (QuotientGroup.mk 1) = h₂ • u (QuotientGroup.mk 1) := by
    intro h₁ h₂ h12
    rw [QuotientGroup.leftRel_apply] at h12
    rcases h12 with ⟨k, hk, hfk⟩
    have hh₂ : h₂ = h₁ * f k := by
      calc h₂ = h₁ * (h₁⁻¹ * h₂) := by group
        _ = h₁ * f k := by rw [hfk]
    have hmk : (QuotientGroup.mk k : G ⧸ K) = QuotientGroup.mk 1 := by
      apply QuotientGroup.eq.mpr
      simpa using K.inv_mem hk
    have hact : k • (QuotientGroup.mk 1 : G ⧸ K) = QuotientGroup.mk k := by
      change QuotientGroup.mk (k * 1) = QuotientGroup.mk k
      rw [mul_one]
    calc h₁ • u (QuotientGroup.mk 1)
        = h₁ • u (QuotientGroup.mk k) := by rw [hmk]
      _ = h₁ • u (k • QuotientGroup.mk 1) := by rw [hact]
      _ = h₁ • (f k • u (QuotientGroup.mk 1)) := by rw [hu k]
      _ = (h₁ * f k) • u (QuotientGroup.mk 1) := by rw [mul_smul]
      _ = h₂ • u (QuotientGroup.mk 1) := by rw [← hh₂]
  let v : H ⧸ K.map f → Y := Quotient.lift (fun h : H => h • u (QuotientGroup.mk 1)) hrel
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    refine Quotient.inductionOn' x fun h' => ?_
    change v (QuotientGroup.mk (h * h')) = h • v (QuotientGroup.mk h')
    change (h * h') • u (QuotientGroup.mk 1) = h • (h' • u (QuotientGroup.mk 1))
    rw [mul_smul]
  · intro a
    change f a • u (QuotientGroup.mk 1) = u (QuotientGroup.mk a)
    rw [← hu a]
    congr 1
    change QuotientGroup.mk (a * 1) = QuotientGroup.mk a
    rw [mul_one]
  · intro v' ⟨hv'_act, hv'_unit⟩
    ext x
    refine Quotient.inductionOn' x fun h => ?_
    have hv1 : v' (QuotientGroup.mk (f 1)) = u (QuotientGroup.mk 1) := hv'_unit 1
    rw [map_one] at hv1
    have hsm : v' (QuotientGroup.mk h) = h • v' (QuotientGroup.mk 1) := by
      rw [← hv'_act h (QuotientGroup.mk 1)]
      rw [show h • (QuotientGroup.mk 1 : H ⧸ K.map f) = QuotientGroup.mk (h * 1) by rfl, mul_one]
    rw [hsm, hv1]
    rfl

private lemma period_map_circleMap (n k : ℕ) :
    (period n).map (S_mo_342792.circleMap k) = period (k * n) := by
  dsimp [period, S_mo_342792.circleMap]
  rw [MonoidHom.map_zpowers, zpowersHom_apply]
  change Subgroup.zpowers (Multiplicative.ofAdd (k : ℤ) ^ (n : ℤ)) =
    Subgroup.zpowers (Multiplicative.ofAdd ((k * n : ℕ) : ℤ))
  rw [← ofAdd_zsmul, zsmul_eq_mul]
  congr 1
  congr 1
  push_cast
  ring

end OMA.P_mo_342792

open OMA.S_mo_342792 OMA.P_mo_342792 in
theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => isOrbitPushforward_map f K, fun n k _ _ => ?_⟩
  rw [← period_map_circleMap n k]
  exact isOrbitPushforward_map (S_mo_342792.circleMap k) (period n)
