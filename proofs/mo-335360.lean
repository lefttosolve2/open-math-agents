import OMAStatements.S_mo_335360

namespace OMA.P_mo_335360

theorem solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hdvd
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := ‹IsCyclic G›
  have hord : orderOf g = Nat.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  obtain ⟨q, hq⟩ := hdvd
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hq
    · exact h
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hq
    · exact h
  let φ : Fin n → {x : G // x ^ n = 1} := fun k =>
    ⟨g ^ (k.1 * q), by
      rw [← pow_mul, show k.1 * q * n = (n * q) * k.1 by ring, pow_mul, ← hq, ← hord,
        pow_orderOf_eq_one, one_pow]⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hval : g ^ (i.1 * q) = g ^ (j.1 * q) := congrArg Subtype.val hij
      have hmod : i.1 * q ≡ j.1 * q [MOD orderOf g] :=
        pow_eq_pow_iff_modEq.mp hval
      rw [hord, hq] at hmod
      have hi_lt : i.1 * q < n * q := Nat.mul_lt_mul_of_pos_right i.2 hq_pos
      have hj_lt : j.1 * q < n * q := Nat.mul_lt_mul_of_pos_right j.2 hq_pos
      have heq_mul : i.1 * q = j.1 * q := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos heq_mul)
    · rintro ⟨x, hx⟩
      have hx_mem : x ∈ Subgroup.zpowers g := hg x
      obtain ⟨m, rfl⟩ := hx_mem
      have hm_pow : g ^ (m * (n : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast]
        exact hx
      have hord_dvd : (orderOf g : ℤ) ∣ m * (n : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hm_pow
      rw [hord, hq] at hord_dvd
      push_cast at hord_dvd
      obtain ⟨t, ht⟩ := hord_dvd
      have hq_dvd_m : (q : ℤ) ∣ m := by
        refine ⟨t, ?_⟩
        have hn_ne : (n : ℤ) ≠ 0 := by omega
        have hmul : (n : ℤ) * m = (n : ℤ) * ((q : ℤ) * t) := by linarith
        exact mul_left_cancel₀ hn_ne hmul
      obtain ⟨r, rfl⟩ := hq_dvd_m
      let k : ℕ := (r % (n : ℤ)).toNat
      have hk_lt : k < n := by
        have h1 : 0 ≤ r % (n : ℤ) := Int.emod_nonneg r (by omega)
        have h2 : r % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos r (by omega)
        omega
      refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
      dsimp only [φ]
      have hdiff : ((q : ℤ) * r) - ((k * q : ℕ) : ℤ) = (orderOf g : ℤ) * (r / (n : ℤ)) := by
        have hdiv : (n : ℤ) * (r / (n : ℤ)) + r % (n : ℤ) = r := Int.mul_ediv_add_emod r n
        have hk_cast : (k : ℤ) = r % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))
        rw [hord, hq]
        push_cast
        rw [hk_cast]
        linear_combination (q : ℤ) * hdiv.symm
      rw [← zpow_natCast]
      have hinv : g ^ ((q : ℤ) * r) * (g ^ ((k * q : ℕ) : ℤ))⁻¹ = 1 := by
        rw [← zpow_sub, hdiff, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      exact (eq_of_mul_inv_eq_one hinv).symm
  rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_fin]

end OMA.P_mo_335360

theorem OMA.solution : type_of% @OMA.S_mo_335360.main :=
  OMA.P_mo_335360.solution
