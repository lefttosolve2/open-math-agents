import OMAStatements.S_mo_292734

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hpG H _ hcentral
  obtain ⟨a, ha⟩ := hpG.exists_card_dvd_pow
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (H.index_dvd_card.trans ha)
  have hformula (g : G) :
      ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    have hkey (j : ℕ) (x : G) (hx : x⁻¹ * g^j * x ∈ H) : x⁻¹ * g^j * x = g^j := by
      have hc := (Subgroup.mem_center_iff.mp (hcentral hx)) x
      calc
        x⁻¹ * g^j * x = x * (x⁻¹ * g^j * x) * x⁻¹ := by
          rw [hc, mul_inv_cancel_right]
        _ = g^j := by group
    rw [MonoidHom.transfer_eq_pow _ g hkey]
    exact congrArg (g ^ ·) hk
  refine ⟨k, hk, hformula, congrArg Set.range (funext hformula), ?_⟩
  intro hexp
  ext g
  rw [hformula]
  obtain ⟨l, hl⟩ := hexp
  change g ^ (p ^ k) = 1
  rw [hl, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
