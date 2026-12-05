import OMAStatements.S_mo_181034
open OMA.S_mo_181034
namespace OMAAux_S_mo_181034

theorem main_aux : ∀ (G : Type*) [Group G] (M : ℕ),
    (∀ g : G, IsOfFinOrder g) →
    (∀ H : Subgroup G, (H : Set G).Finite → Nat.card H ≤ M) →
    ∀ g : G, g ^ M.factorial = 1  := by
  intro G _ M hfin hbound g
  have hg := hfin g
  have fin : ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := hg.finite_zpowers
  have h := hbound (Subgroup.zpowers g) fin
  rw [Nat.card_zpowers] at h
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hg.orderOf_pos h)
end OMAAux_S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by exact @OMAAux_S_mo_181034.main_aux
