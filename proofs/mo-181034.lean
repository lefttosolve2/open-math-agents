import OMAStatements.S_mo_181034

namespace OMA.P_mo_181034

open OMA.S_mo_181034

theorem solution : ∀ (G : Type*) [Group G] (M : ℕ),
    (∀ g : G, IsOfFinOrder g) →
    (∀ H : Subgroup G, (H : Set G).Finite → Nat.card H ≤ M) →
    ∀ g : G, g ^ M.factorial = 1 := by
  intro G _ M hfin hbound g
  have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (hfin g)
  have hfin_zpow : ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := by
    have : Finite (Subgroup.zpowers g) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hord_pos.ne')
    exact Set.toFinite _
  have hle : orderOf g ≤ M := by
    have h := hbound (Subgroup.zpowers g) hfin_zpow
    rwa [Nat.card_zpowers] at h
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hord_pos hle)

end OMA.P_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := OMA.P_mo_181034.solution
