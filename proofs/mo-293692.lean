import OMAStatements.S_mo_293692
import Mathlib

-- Problem: Elements of a group than can achieve all orders in its quotients (MathOverflow 293692)

namespace OMA.P293692

theorem key {G : Type} [Group G] (g : G) (k : ℕ) (N : Subgroup G) [N.Normal]
    (hN : orderOf (QuotientGroup.mk g : G ⧸ N) = k) :
    orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k}) = k := by
  have hgk : g ^ k ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hN, pow_orderOf_eq_one]
  have hle : Subgroup.normalClosure {g ^ k} ≤ (N.comap (MonoidHom.id G)) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hgk)
  have d1 : orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k}) ∣ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure rfl
  have d2 : k ∣ orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k}) := by
    have := orderOf_map_dvd (QuotientGroup.map _ N (MonoidHom.id G) hle)
      (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k})
    rw [QuotientGroup.map_mk, MonoidHom.id_apply, hN] at this
    exact this
  exact Nat.dvd_antisymm d1 d2

end OMA.P293692

open OMA.P293692 in
theorem OMA.solution : type_of% @OMA.S_mo_293692.main := by
  intro G _ g
  constructor
  · rintro ⟨-, h⟩ k hk
    exact ⟨_, inferInstance, h k hk⟩
  · intro h
    have hk : ∀ k : ℕ, 0 < k →
        orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k}) = k := by
      intro k hk
      obtain ⟨N, hN, hNk⟩ := h k hk
      exact key g k N hNk
    refine ⟨?_, hk⟩
    by_contra hne
    have h1 := hk (orderOf g + 1) (by omega)
    have h2 := orderOf_map_dvd
      (QuotientGroup.mk' (Subgroup.normalClosure {g ^ (orderOf g + 1)})) g
    rw [QuotientGroup.mk'_apply, h1] at h2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h2
    omega
