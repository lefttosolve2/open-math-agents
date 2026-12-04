import OMAStatements.S_mo_357900
import Mathlib

/-!
Any lift `y` of `g` has order divisible by `2 = orderOf g`, so `orderOf (y ^ 2) = orderOf y / 2`.
Lifts of `g` are exactly `x * k` with `k` in the central kernel, and `(x * k) ^ 2 = x ^ 2 * k ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hcen g hg x hx
  have L : ∀ y : H, π y = g → orderOf y = 2 * orderOf (y ^ 2) := by
    intro y hy
    have h2 : 2 ∣ orderOf y := by
      have := orderOf_map_dvd π y
      rwa [hy, hg] at this
    rw [orderOf_pow y, Nat.gcd_eq_right h2, Nat.mul_div_cancel' h2]
  have hsq : ∀ k ∈ π.ker, (x * k) ^ 2 = x ^ 2 * k ^ 2 := by
    intro k hk
    have hc : x * k = k * x := Subgroup.mem_center_iff.1 (hcen hk) x
    exact Commute.mul_pow hc 2
  refine ⟨MonoidHom.mem_ker.2 (by rw [map_pow, hx, ← hg, pow_orderOf_eq_one]), L x hx, ?_⟩
  ext n
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hk : x⁻¹ * y ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hy, inv_mul_cancel]
    refine ⟨⟨x⁻¹ * y, hk⟩, ?_⟩
    change 2 * orderOf (x ^ 2 * (x⁻¹ * y) ^ 2) = orderOf y
    rw [← hsq _ hk, mul_inv_cancel_left, ← L y hy]
  · rintro ⟨k, rfl⟩
    have hk : π (x * k) = g := by
      rw [map_mul, hx, MonoidHom.mem_ker.1 k.2, mul_one]
    refine ⟨x * k, hk, ?_⟩
    rw [← hsq _ k.2]
    exact L _ hk
