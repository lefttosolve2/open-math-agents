import OMAStatements.S_mo_283201
import Mathlib

/-- The determinant of a basis of the lattice `m x + n y ≡ 0 (mod p)` has square `p ^ 2`. -/
theorem OMA.det283201 (p : ℕ) (hp : p.Prime) (m n u₁ v₁ u₂ v₂ : ℤ)
    (hnd : ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n))
    (hlat : ∀ x y : ℤ, (p : ℤ) ∣ m * x + n * y ↔
      ∃ a b : ℤ, x = a * u₁ + b * u₂ ∧ y = a * v₁ + b * v₂) :
    (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ - u₂ * v₁) = (p : ℤ) * p := by
  obtain ⟨a, b, e1, e2⟩ := (hlat p 0).1 ⟨m, by ring⟩
  obtain ⟨c, d, e3, e4⟩ := (hlat 0 p).1 ⟨n, by ring⟩
  have hDE : (u₁ * v₂ - u₂ * v₁) * (a * d - b * c) = (p : ℤ) ^ 2 := by
    linear_combination (-(c * v₁ + d * v₂)) * e1 + (-(p : ℤ)) * e4 + (a * v₁ + b * v₂) * e3
  have hdvd : (u₁ * v₂ - u₂ * v₁).natAbs ∣ p ^ 2 := by
    have h1 : (u₁ * v₂ - u₂ * v₁) ∣ ((p ^ 2 : ℕ) : ℤ) := ⟨a * d - b * c, by rw [hDE]; push_cast; ring⟩
    exact Int.natAbs_dvd_natAbs.2 h1
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  interval_cases k
  · -- determinant ±1: the lattice is everything
    exfalso
    have hD1 : (u₁ * v₂ - u₂ * v₁) * (u₁ * v₂ - u₂ * v₁) = 1 := by
      rcases Int.natAbs_eq (u₁ * v₂ - u₂ * v₁) with h | h <;> rw [h, hk] <;> norm_num
    apply hnd
    constructor
    · have h1 := (hlat 1 0).2 ⟨(u₁ * v₂ - u₂ * v₁) * v₂, -((u₁ * v₂ - u₂ * v₁) * v₁),
        by linear_combination (-1 : ℤ) * hD1, by ring⟩
      simpa using h1
    · have h1 := (hlat 0 1).2 ⟨-((u₁ * v₂ - u₂ * v₁) * u₂), (u₁ * v₂ - u₂ * v₁) * u₁,
        by ring, by linear_combination (-1 : ℤ) * hD1⟩
      simpa using h1
  · -- determinant ±p
    rcases Int.natAbs_eq (u₁ * v₂ - u₂ * v₁) with h | h <;> rw [h, hk] <;> push_cast <;> ring
  · -- determinant ±p²: the lattice is inside `p ℤ²`
    exfalso
    have hE1 : (a * d - b * c).natAbs = 1 := by
      have h1 := congrArg Int.natAbs hDE
      rw [Int.natAbs_mul, hk, Int.natAbs_pow, Int.natAbs_natCast] at h1
      have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
      exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h1, mul_one])
    have hEE : (a * d - b * c) * (a * d - b * c) = 1 := by
      rcases Int.natAbs_eq (a * d - b * c) with h | h <;> rw [h, hE1] <;> norm_num
    have hu1 : (p : ℤ) ∣ u₁ := ⟨(a * d - b * c) * d, by
      linear_combination (a * d - b * c) * ((-d) * e1 + b * e3) - u₁ * hEE⟩
    have hu2 : (p : ℤ) ∣ u₂ := ⟨-((a * d - b * c) * c), by
      linear_combination (a * d - b * c) * (c * e1 - a * e3) - u₂ * hEE⟩
    have hv1 : (p : ℤ) ∣ v₁ := ⟨-((a * d - b * c) * b), by
      linear_combination (a * d - b * c) * ((-d) * e2 + b * e4) - v₁ * hEE⟩
    have hv2 : (p : ℤ) ∣ v₂ := ⟨(a * d - b * c) * a, by
      linear_combination (a * d - b * c) * (c * e2 - a * e4) - v₂ * hEE⟩
    obtain ⟨a', b', en, em⟩ := (hlat n (-m)).1 ⟨0, by ring⟩
    apply hnd
    constructor
    · have h1 : (p : ℤ) ∣ -m := by
        rw [em]
        exact dvd_add (Dvd.dvd.mul_left hv1 _) (Dvd.dvd.mul_left hv2 _)
      exact (dvd_neg.1 h1)
    · rw [en]
      exact dvd_add (Dvd.dvd.mul_left hu1 _) (Dvd.dvd.mul_left hu2 _)

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hnd hlat hform
  have hnd' : ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n) := by
    rintro ⟨hm, hn⟩
    exact hnd (dvd_sub (Dvd.dvd.pow hm two_ne_zero) (Dvd.intro (4 * n) (by ring)))
  have hD := OMA.det283201 p hp m n u₁ v₁ u₂ v₂ hnd' hlat
  have h10 := hform 1 0
  have h01 := hform 0 1
  have h11 := hform 1 1
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : ((p : ℤ) * p) ≠ 0 := mul_ne_zero hpz hpz
  have key : ((p : ℤ) * p) * (s₁ ^ 2 - 4 * s₂ * s₀) = ((p : ℤ) * p) * (m ^ 2 - 4 * p * n) := by
    have E2 : (p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 = p * s₂ := by
      linear_combination h10
    have E0 : (p : ℤ) * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 = p * s₀ := by
      linear_combination h01
    have E1 : 2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ = p * s₁ := by
      linear_combination h11 - h10 - h01
    linear_combination (-(2 * (p : ℤ) * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ + p * s₁)) * E1
      + (4 * p * s₀) * E2 + (4 * ((p : ℤ) * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2)) * E0
      + (m ^ 2 - 4 * p * n) * hD
  exact mul_left_cancel₀ hp2 key
