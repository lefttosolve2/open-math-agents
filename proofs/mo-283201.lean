import OMAStatements.S_mo_283201
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: discriminant of the form obtained from an index-p sublattice (MathOverflow 283201)
-- Proof: with D = u₁v₂ - u₂v₁, the substitution identity gives p² (s₁² - 4s₂s₀) = D² (m² - 4pn).
-- Writing (p,0), (0,p) in the basis gives D j = p² with j an integer; p ∣ D since
-- m D = v₂(m u₁ + n v₁) - v₁(m u₂ + n v₂) and p ∤ m. So D = p k with k j = p; if j = ±1 then
-- p divides u₁, u₂, v₁, v₂, contradicting a lattice point (x₀, 1); hence k = ±1 and D² = p².

open OMA.S_mo_283201 in
theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hdisc hL hh
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- coefficient equations
  have e1 := hh 1 0
  have e2 := hh 0 1
  have e3 := hh 1 1
  -- the discriminant identity
  have hdet : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) =
      (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * p * n) := by
    have hs1 : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
      linear_combination e1 + e2 - e3
    have hs2 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by linear_combination -e1
    have hs0 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by linear_combination -e2
    linear_combination (p * s₁ + (2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂)) * hs1
      - 4 * (p * s₀) * hs2 - 4 * (p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2) * hs0
  -- the basis vectors lie in L
  have hu1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hL u₁ v₁).2 ⟨1, 0, by ring, by ring⟩
  have hu2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hL u₂ v₂).2 ⟨0, 1, by ring, by ring⟩
  have hm : ¬ (p : ℤ) ∣ m := by
    intro h
    apply hdisc
    exact dvd_sub (dvd_pow h two_ne_zero) ⟨4 * n, by ring⟩
  -- p ∣ D
  have hpD : (p : ℤ) ∣ u₁ * v₂ - u₂ * v₁ := by
    have h : (p : ℤ) ∣ m * (u₁ * v₂ - u₂ * v₁) := by
      have : m * (u₁ * v₂ - u₂ * v₁) = v₂ * (m * u₁ + n * v₁) - v₁ * (m * u₂ + n * v₂) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hu1 _) (dvd_mul_of_dvd_right hu2 _)
    exact (hpz.dvd_or_dvd h).resolve_left hm
  obtain ⟨k, hk⟩ := hpD
  -- (p, 0) and (0, p) in the basis
  obtain ⟨a, b, ha1, ha2⟩ := (hL p 0).1 ⟨m, by ring⟩
  obtain ⟨c, d, hc1, hc2⟩ := (hL 0 p).1 ⟨n, by ring⟩
  have hDj : (u₁ * v₂ - u₂ * v₁) * (a * d - b * c) = (p : ℤ) * p := by
    linear_combination (-(c * v₁ + d * v₂)) * ha1 + (-(p : ℤ)) * hc2 + (c * u₁ + d * u₂) * ha2
  have hkj : (p : ℤ) = k * (a * d - b * c) := by
    rw [hk] at hDj
    have : (p : ℤ) * (k * (a * d - b * c)) = p * p := by linear_combination hDj
    exact (mul_left_cancel₀ hp0 this).symm
  -- a lattice point (x₀, 1)
  have hcop : IsCoprime (p : ℤ) m := hpz.coprime_iff_not_dvd.2 hm
  obtain ⟨s, t, hst⟩ := hcop.symm
  obtain ⟨e, f, -, hf2⟩ := (hL (-n * s) 1).1 ⟨n * t, by linear_combination (-n) * hst⟩
  have hD2 : (u₁ * v₂ - u₂ * v₁) ^ 2 = (p : ℤ) ^ 2 := by
    rcases (hpz.irreducible).isUnit_or_isUnit hkj with hu | hu
    · rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [hk, h1] <;> ring
    · exfalso
      have hv1 : v₁ * (a * d - b * c) = -(b * p) := by
        linear_combination (-d) * ha2 + b * hc2
      have hv2 : v₂ * (a * d - b * c) = a * p := by
        linear_combination (-a) * hc2 + c * ha2
      have hd1 : (p : ℤ) ∣ v₁ := by
        rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [h1] at hv1
        · exact ⟨-b, by linear_combination hv1⟩
        · exact ⟨b, by linear_combination -hv1⟩
      have hd2 : (p : ℤ) ∣ v₂ := by
        rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [h1] at hv2
        · exact ⟨a, by linear_combination hv2⟩
        · exact ⟨-a, by linear_combination -hv2⟩
      have h1 : (p : ℤ) ∣ 1 := by
        rw [hf2]
        exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
      exact hpz.not_unit (isUnit_of_dvd_one h1)
  rw [hD2] at hdet
  exact mul_left_cancel₀ (pow_ne_zero 2 hp0) hdet
