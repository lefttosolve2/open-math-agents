import OMAStatements.S_mo_283201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hdisc hlat hform
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : ¬ (p : ℤ) ∣ m := by
    intro h; apply hdisc
    exact dvd_sub (dvd_pow h two_ne_zero) ⟨4 * n, by ring⟩
  have E2 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by
    linear_combination -(hform 1 0)
  have E0 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by
    linear_combination -(hform 0 1)
  have EB : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linear_combination -(hform 1 1) + hform 1 0 + hform 0 1
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = u₁ * v₂ - u₂ * v₁ := ⟨_, rfl⟩
  have key : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (m ^ 2 - 4 * p * n) * d ^ 2 := by
    rw [hd]
    linear_combination ((p : ℤ) * s₁ + (2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂)) * EB
      - 4 * ((p : ℤ) * s₀) * E2 - 4 * ((p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2) * E0
  have c1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hlat u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have c2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hlat u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hpd : (p : ℤ) ∣ d := by
    have h' : (p : ℤ) ∣ m * d := by
      have e : m * d = v₂ * (m * u₁ + n * v₁) - v₁ * (m * u₂ + n * v₂) := by rw [hd]; ring
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right c1 _) (dvd_mul_of_dvd_right c2 _)
    exact (hpz.dvd_or_dvd h').resolve_left hm
  obtain ⟨a, b, ha, hb⟩ := (hlat p 0).mp ⟨m, by ring⟩
  obtain ⟨c, e, hc, he⟩ := (hlat 0 p).mp ⟨n, by ring⟩
  have hpp : (p : ℤ) * p = d * (a * e - b * c) := by
    rw [hd]
    linear_combination (p : ℤ) * ha + (a * u₁ + b * u₂) * he - (c * u₁ + e * u₂) * hb
  have ra : a * d = p * v₂ := by rw [hd]; linear_combination u₂ * hb - v₂ * ha
  have rb : b * d = -(p * v₁) := by rw [hd]; linear_combination v₁ * ha - u₁ * hb
  obtain ⟨t, ht⟩ := hpd
  have hpt' : (p : ℤ) = t * (a * e - b * c) :=
    mul_left_cancel₀ hp0 (by rw [hpp, ht]; ring)
  have htp : t.natAbs ∣ p := by
    have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ hpt'.symm)
    simpa using this
  have hd2 : d ^ 2 = (p : ℤ) ^ 2 := by
    rcases hp.eq_one_or_self_of_dvd _ htp with h1 | h1
    · have ht2 : t ^ 2 = 1 := by rw [← Int.natAbs_sq, h1]; norm_num
      rw [ht, mul_pow, ht2, mul_one]
    · exfalso
      have hpt : (p : ℤ) ∣ t := Int.natAbs_dvd_natAbs.mp (by rw [h1]; simp)
      obtain ⟨w, hw⟩ := hpt
      have hv2 : (p : ℤ) ∣ v₂ := ⟨a * w, mul_left_cancel₀ hp0 (by
        linear_combination -ra + a * ht + a * (p : ℤ) * hw)⟩
      have hv1 : (p : ℤ) ∣ v₁ := ⟨-(b * w), mul_left_cancel₀ hp0 (by
        linear_combination rb - b * ht - b * (p : ℤ) * hw)⟩
      obtain ⟨a', b', -, h2'⟩ := (hlat (-n) m).mp ⟨0, by ring⟩
      exact hm (by rw [h2']; exact dvd_add (dvd_mul_of_dvd_right hv1 _) (dvd_mul_of_dvd_right hv2 _))
  rw [hd2] at key
  exact mul_left_cancel₀ (pow_ne_zero 2 hp0) (key.trans (mul_comm _ _))
