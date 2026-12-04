import OMAStatements.S_mo_283201
import Mathlib

namespace OMA.P_mo_283201

open OMA.S_mo_283201

theorem solution :
    ∀ (p : ℕ) (m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ : ℤ), p.Prime → ¬ (p : ℤ) ∣ m ^ 2 - 4 * p * n →
      (∀ x y : ℤ, (p : ℤ) ∣ m * x + n * y ↔ ∃ a b : ℤ, x = a * u₁ + b * u₂ ∧ y = a * v₁ + b * v₂) →
      (∀ x y : ℤ, p * (u₁ * x + u₂ * y) ^ 2 + m * (u₁ * x + u₂ * y) * (v₁ * x + v₂ * y) +
          n * (v₁ * x + v₂ * y) ^ 2 = p * (s₂ * x ^ 2 + s₁ * x * y + s₀ * y ^ 2)) →
      s₁ ^ 2 - 4 * s₂ * s₀ = m ^ 2 - 4 * p * n := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hndiv hlat hform
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndiv_m : ¬ (p : ℤ) ∣ m := by
    intro hm
    apply hndiv
    obtain ⟨c, rfl⟩ := hm
    exact ⟨(p : ℤ) * c ^ 2 - 4 * n, by ring⟩
  have h10 := hform 1 0
  have h01 := hform 0 1
  have h11 := hform 1 1
  have hs2 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by
    linarith [h10]
  have hs0 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by
    linarith [h01]
  have hs1 : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linarith [h10, h01, h11]
  let D : ℤ := u₁ * v₂ - u₂ * v₁
  have hdisc_id : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (m ^ 2 - 4 * p * n) * D ^ 2 := by
    have h1 : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = ((p : ℤ) * s₁) ^ 2 - 4 * ((p : ℤ) * s₂) * ((p : ℤ) * s₀) := by ring
    rw [h1, hs1, hs2, hs0]
    dsimp only [D]
    ring
  have hL1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hlat u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have hL2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hlat u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hp_dvd_mD : (p : ℤ) ∣ m * D := by
    obtain ⟨c₁, hc₁⟩ := hL1
    obtain ⟨c₂, hc₂⟩ := hL2
    refine ⟨v₂ * c₁ - v₁ * c₂, ?_⟩
    dsimp only [D]
    linear_combination v₂ * hc₁ - v₁ * hc₂
  have hp_dvd_D : (p : ℤ) ∣ D := by
    rcases hp_prime.dvd_or_dvd hp_dvd_mD with hm | hD
    · exact absurd hm hndiv_m
    · exact hD
  obtain ⟨k, hk⟩ := hp_dvd_D
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (hlat p 0).mp ⟨m, by ring⟩
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := (hlat (-n) m).mp ⟨0, by ring⟩
  obtain ⟨a₃, b₃, ha₃, hb₃⟩ := (hlat 0 p).mp ⟨n, by ring⟩
  have hD_dvd_pm : D ∣ (p : ℤ) * m := by
    refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
    calc (p : ℤ) * m
        = (a₁ * u₁ + b₁ * u₂) * (a₂ * v₁ + b₂ * v₂) -
          (a₁ * v₁ + b₁ * v₂) * (a₂ * u₁ + b₂ * u₂) := by
          rw [← ha₁, ← hb₂, ← hb₁, ← ha₂]; ring
      _ = D * (a₁ * b₂ - b₁ * a₂) := by dsimp only [D]; ring
  have hD_dvd_p2 : D ∣ (p : ℤ) ^ 2 := by
    refine ⟨a₁ * b₃ - b₁ * a₃, ?_⟩
    calc (p : ℤ) ^ 2
        = (a₁ * u₁ + b₁ * u₂) * (a₃ * v₁ + b₃ * v₂) -
          (a₁ * v₁ + b₁ * v₂) * (a₃ * u₁ + b₃ * u₂) := by
          rw [← ha₁, ← hb₃, ← hb₁, ← ha₃]; ring
      _ = D * (a₁ * b₃ - b₁ * a₃) := by dsimp only [D]; ring
  have hk_dvd_m : k ∣ m := by
    obtain ⟨q, hq⟩ := hD_dvd_pm
    refine ⟨q, ?_⟩
    rw [hk] at hq
    exact mul_left_cancel₀ hp_ne (by linarith)
  have hk_dvd_p : k ∣ (p : ℤ) := by
    obtain ⟨q, hq⟩ := hD_dvd_p2
    refine ⟨q, ?_⟩
    rw [hk] at hq
    exact mul_left_cancel₀ hp_ne (by linarith)
  have hk_unit : IsUnit k := by
    rcases hp_prime.irreducible.dvd_iff.mp hk_dvd_p with hu | ha
    · exact hu
    · exfalso
      apply hndiv_m
      exact ha.dvd.trans hk_dvd_m
  have hk_sq : k ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hk_unit with rfl | rfl <;> norm_num
  have hD_sq : D ^ 2 = (p : ℤ) ^ 2 := by
    rw [hk, mul_pow, hk_sq, mul_one]
  rw [hD_sq] at hdisc_id
  have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  exact mul_left_cancel₀ hp2_ne (by linarith)

end OMA.P_mo_283201

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := OMA.P_mo_283201.solution
