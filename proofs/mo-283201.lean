import OMAStatements.S_mo_283201
import Mathlib

/-!
# Proof for mo-283201: Discriminant under lattice change of coordinates

We prove `OMA.S_mo_283201.main`:
1. Evaluating the quadratic identity at `(1, 0)`, `(0, 1)`, and `(1, 1)` expresses
   `p * s₂`, `p * s₀`, and `p * s₁` in terms of `p, m, n, u₁, v₁, u₂, v₂`, giving
   `p ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * p * n)`.
2. Since `p` is prime and `p ∤ m ^ 2 - 4 * p * n`, we have `p ∤ m`. Lattice membership of
   `(u₁, v₁)`, `(u₂, v₂)`, `(p, 0)`, `(0, p)`, and `(n, -m)` yields `p ∣ Δ`, `Δ ∣ p ^ 2`,
   and `Δ ∣ p * m` for `Δ = u₁ * v₂ - u₂ * v₁`, which forces `Δ ^ 2 = p ^ 2`.
3. Cancelling `p ^ 2 ≠ 0` completes the proof.
-/

open OMA.S_mo_283201

/-- Full proof of `OMA.S_mo_283201.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hndvd hlat hquad
  have hs2 : (p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 = (p : ℤ) * s₂ := by
    simpa using hquad 1 0
  have hs0 : (p : ℤ) * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 = (p : ℤ) * s₀ := by
    simpa using hquad 0 1
  have hs11 : (p : ℤ) * (u₁ + u₂) ^ 2 + m * (u₁ + u₂) * (v₁ + v₂) + n * (v₁ + v₂) ^ 2 =
      (p : ℤ) * (s₂ + s₁ + s₀) := by
    simpa using hquad 1 1
  have hs1 : 2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ =
      (p : ℤ) * s₁ := by
    linarith
  have hdisc : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) =
      (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * (p : ℤ) * n) := by
    calc (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀)
        = ((p : ℤ) * s₁) ^ 2 - 4 * ((p : ℤ) * s₂) * ((p : ℤ) * s₀) := by ring
      _ = (2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂) ^ 2 -
            4 * ((p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2) *
              ((p : ℤ) * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2) := by
          rw [← hs1, ← hs2, ← hs0]
      _ = (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * (p : ℤ) * n) := by ring
  have hnm : ¬ (p : ℤ) ∣ m := by
    intro hm
    exact hndvd (dvd_sub (dvd_pow hm (by decide)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hd1 : (p : ℤ) ∣ m * u₁ + n * v₁ :=
    (hlat u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have hd2 : (p : ℤ) ∣ m * u₂ + n * v₂ :=
    (hlat u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hm_det : (p : ℤ) ∣ m * (u₁ * v₂ - u₂ * v₁) := by
    rw [show m * (u₁ * v₂ - u₂ * v₁) = (m * u₁ + n * v₁) * v₂ - (m * u₂ + n * v₂) * v₁ by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd1 v₂) (dvd_mul_of_dvd_left hd2 v₁)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_det : (p : ℤ) ∣ u₁ * v₂ - u₂ * v₁ :=
    (hp_int.dvd_or_dvd hm_det).resolve_left hnm
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (hlat p 0).mp ⟨m, by ring⟩
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := (hlat 0 p).mp ⟨n, by ring⟩
  obtain ⟨c₁, d₁, hc₁, hd₁⟩ := (hlat n (-m)).mp ⟨0, by ring⟩
  have hdet_dvd_p2 : u₁ * v₂ - u₂ * v₁ ∣ (p : ℤ) ^ 2 := by
    refine ⟨a₁ * b₂ - a₂ * b₁, ?_⟩
    calc (p : ℤ) ^ 2
        = (p : ℤ) * p - 0 * 0 := by ring
      _ = (a₁ * u₁ + b₁ * u₂) * (a₂ * v₁ + b₂ * v₂) -
            (a₂ * u₁ + b₂ * u₂) * (a₁ * v₁ + b₁ * v₂) := by
          rw [← ha₁, ← hb₁, ← ha₂, ← hb₂]
      _ = (u₁ * v₂ - u₂ * v₁) * (a₁ * b₂ - a₂ * b₁) := by ring
  have hdet_dvd_pm : u₁ * v₂ - u₂ * v₁ ∣ (p : ℤ) * m := by
    refine ⟨-(a₁ * d₁ - b₁ * c₁), ?_⟩
    calc (p : ℤ) * m
        = 0 * n - (p : ℤ) * (-m) := by ring
      _ = (a₁ * v₁ + b₁ * v₂) * (c₁ * u₁ + d₁ * u₂) -
            (a₁ * u₁ + b₁ * u₂) * (c₁ * v₁ + d₁ * v₂) := by
          rw [← ha₁, ← hb₁, ← hc₁, ← hd₁]
      _ = (u₁ * v₂ - u₂ * v₁) * (-(a₁ * d₁ - b₁ * c₁)) := by ring
  obtain ⟨k, hk⟩ := hp_dvd_det
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk_dvd_p : k ∣ (p : ℤ) := by
    rw [hk, sq] at hdet_dvd_p2
    exact (Int.mul_dvd_mul_iff_left hp_ne).mp hdet_dvd_p2
  have hk_nat_dvd : k.natAbs ∣ p :=
    Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hk_dvd_p)
  have hΔ2 : (u₁ * v₂ - u₂ * v₁) ^ 2 = (p : ℤ) ^ 2 := by
    rcases hp.eq_one_or_self_of_dvd k.natAbs hk_nat_dvd with hk1 | hkp
    · have hk_sq : k ^ 2 = 1 := by
        rw [← Int.natAbs_sq k, hk1]
        norm_num
      rw [hk, mul_pow, hk_sq, mul_one]
    · have hp_dvd_k : (p : ℤ) ∣ k := by
        rw [← hkp]
        exact Int.natCast_dvd.mpr dvd_rfl
      have hp2_dvd_det : (p : ℤ) * (p : ℤ) ∣ u₁ * v₂ - u₂ * v₁ := by
        rw [hk]
        exact mul_dvd_mul_left (p : ℤ) hp_dvd_k
      have hp2_dvd_pm : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * m := dvd_trans hp2_dvd_det hdet_dvd_pm
      exact absurd ((Int.mul_dvd_mul_iff_left hp_ne).mp hp2_dvd_pm) hnm
  rw [hΔ2] at hdisc
  exact mul_left_cancel₀ (pow_ne_zero 2 hp_ne) hdisc
