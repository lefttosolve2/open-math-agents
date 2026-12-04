import OMAStatements.S_mo_283201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hnd hL hF
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpp.ne_zero
  -- coefficient identities
  have E1 : (p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 = p * s₂ := by
    linear_combination hF 1 0
  have E0 : (p : ℤ) * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 = p * s₀ := by
    linear_combination hF 0 1
  have EB : 2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ = p * s₁ := by
    linear_combination hF 1 1 - E1 - E0
  have key : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀)
      = (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * p * n) := by
    linear_combination
      (-(2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ + p * s₁)) * EB
      + 4 * ((p : ℤ) * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2) * E1 + 4 * (p : ℤ) * s₂ * E0
  -- p does not divide m
  have hm : ¬ (p : ℤ) ∣ m := by
    rintro ⟨c, hc⟩
    exact hnd ⟨c * m - 4 * n, by linear_combination m * hc⟩
  -- lattice memberships
  obtain ⟨a₁, b₁, h1x, h1y⟩ := (hL p 0).mp ⟨m, by ring⟩
  obtain ⟨a₂, b₂, h2x, h2y⟩ := (hL 0 p).mp ⟨n, by ring⟩
  obtain ⟨a₃, b₃, h3x, h3y⟩ := (hL n (-m)).mp ⟨0, by ring⟩
  have g1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hL u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have g2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hL u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  -- determinant relation
  have hk : (u₁ * v₂ - u₂ * v₁) * (a₁ * b₂ - a₂ * b₁) = (p : ℤ) ^ 2 := by
    linear_combination (-(a₂ * v₁ + b₂ * v₂)) * h1x + (a₂ * u₁ + b₂ * u₂) * h1y - (p : ℤ) * h2y
  have hpD : (p : ℤ) ∣ u₁ * v₂ - u₂ * v₁ := by
    have h : (p : ℤ) ∣ (u₁ * v₂ - u₂ * v₁) * m := by
      have e : (u₁ * v₂ - u₂ * v₁) * m
          = (m * u₁ + n * v₁) * v₂ - (m * u₂ + n * v₂) * v₁ := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_left g1 v₂) (dvd_mul_of_dvd_left g2 v₁)
    exact (hpp.dvd_or_dvd h).resolve_right hm
  obtain ⟨D', hD'⟩ := hpD
  have hk' : D' * (a₁ * b₂ - a₂ * b₁) = (p : ℤ) := by
    apply mul_left_cancel₀ hp0
    linear_combination hk - (a₁ * b₂ - a₂ * b₁) * hD'
  -- p does not divide D'
  have hnD' : ¬ (p : ℤ) ∣ D' := by
    rintro ⟨D'', hD''⟩
    have c1 : a₁ * (u₁ * v₂ - u₂ * v₁) = p * v₂ := by
      linear_combination (-v₂) * h1x + u₂ * h1y
    have c2 : b₁ * (u₁ * v₂ - u₂ * v₁) = -(p * v₁) := by
      linear_combination v₁ * h1x - u₁ * h1y
    have d2 : v₂ = p * (a₁ * D'') := by
      apply mul_left_cancel₀ hp0
      linear_combination -c1 + a₁ * hD' + a₁ * (p : ℤ) * hD''
    have d1 : v₁ = p * (-(b₁ * D'')) := by
      apply mul_left_cancel₀ hp0
      linear_combination c2 - b₁ * hD' - b₁ * (p : ℤ) * hD''
    apply hm
    refine ⟨-(a₃ * (-(b₁ * D'')) + b₃ * (a₁ * D'')), ?_⟩
    linear_combination -h3y - a₃ * d1 - b₃ * d2
  have hpk : (p : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
    have h : (p : ℤ) ∣ D' * (a₁ * b₂ - a₂ * b₁) := ⟨1, by rw [hk']; ring⟩
    exact (hpp.dvd_or_dvd h).resolve_left hnD'
  obtain ⟨k', hk''⟩ := hpk
  have hu : D' * k' = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination hk' - D' * hk''
  have hD2 : D' ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> rw [h] <;> norm_num
  have hfin : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) := by
    linear_combination key
      + (m ^ 2 - 4 * p * n) * (u₁ * v₂ - u₂ * v₁ + p * D') * hD'
      + (m ^ 2 - 4 * p * n) * (p : ℤ) ^ 2 * hD2
  exact mul_left_cancel₀ (pow_ne_zero 2 hp0) hfin
