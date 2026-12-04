import OMAStatements.S_mo_357900
import Mathlib

theorem OMA.lemL {H G : Type*} [Group H] [Group G] (π : H →* G) (g : G) (hg : orderOf g = 2)
    (y : H) (hy : π y = g) : orderOf y = 2 * orderOf (y ^ 2) := by
  have h1 : orderOf g ∣ orderOf y := by
    rw [← hy]; exact orderOf_map_dvd π y
  rw [hg] at h1
  rw [orderOf_pow_of_dvd two_ne_zero h1, Nat.mul_div_cancel' h1]

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hker g hg x hx
  have hsq : ∀ (k : H), k ∈ π.ker → (x * k) ^ 2 = x ^ 2 * k ^ 2 := by
    intro k hk
    have hc : k * x = x * k := (Subgroup.mem_center_iff.mp (hker hk) x).symm
    simp only [pow_two]
    rw [mul_assoc, ← mul_assoc k x k, hc]
    simp only [mul_assoc]
  refine ⟨?_, OMA.lemL π g hg x hx, ?_⟩
  · rw [MonoidHom.mem_ker, map_pow, hx, ← hg, pow_orderOf_eq_one]
  · ext n
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hk : x⁻¹ * y ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hy, inv_mul_cancel]
      refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
      have h2 := hsq _ hk
      simp only [mul_inv_cancel_left] at h2
      rw [OMA.lemL π g hg y hy, h2]
    · rintro ⟨k, rfl⟩
      have hk1 : π (k : H) = 1 := MonoidHom.mem_ker.mp k.2
      have hy : π (x * k) = g := by rw [map_mul, hx, hk1, mul_one]
      refine ⟨x * k, hy, ?_⟩
      rw [OMA.lemL π g hg _ hy, hsq _ k.2]
