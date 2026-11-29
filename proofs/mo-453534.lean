import OMAStatements.S_mo_453534
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Disproof of MathOverflow 453534

We define a Euclidean degree function `deg : ℤ → ℕ` on the integral domain `ℤ` by
`deg 0 = 0`, `deg n = |n| + 10` for nonzero even `n`, and `deg n = |n|` for odd `n`.
We prove that `deg` satisfies both axioms of `OMA.S_mo_453534.IsEuclideanDegree`, and then
specialize to `a = 5` and `b = 3` to obtain a contradiction: the only valid remainder is `r = -1`,
for which `5 - r = 6` has `deg 6 = 16 > 5 = deg 5`.
-/

namespace OMA.S_mo_453534_Disproof

private def deg (n : ℤ) : ℕ :=
  if n = 0 then 0 else if (2 : ℤ) ∣ n then n.natAbs + 10 else n.natAbs

private lemma deg_isEuclideanDegree : OMA.S_mo_453534.IsEuclideanDegree deg := by
  refine ⟨?_, ?_⟩
  · intro a b hb
    let q₀ : ℤ := a / b
    let r₀ : ℤ := a % b
    have hdiv : a = b * q₀ + r₀ := (Int.mul_ediv_add_emod a b).symm
    have hr0_nonneg : 0 ≤ r₀ := Int.emod_nonneg a hb
    have hr0_lt : r₀ < (b.natAbs : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.emod_lt_abs a hb
    by_cases hr0 : r₀ = 0
    · exact ⟨q₀, 0, by omega, Or.inl rfl⟩
    · by_cases h2b : (2 : ℤ) ∣ b
      · refine ⟨q₀, r₀, hdiv, Or.inr ?_⟩
        simp only [deg, hr0, hb, h2b, ↓reduceIte]
        split_ifs <;> omega
      · by_cases h2r : (2 : ℤ) ∣ r₀
        · by_cases hb_pos : 0 < b
          · refine ⟨q₀ + 1, r₀ - b, by linarith, Or.inr ?_⟩
            have hne : r₀ - b ≠ 0 := by omega
            have hndvd : ¬ (2 : ℤ) ∣ (r₀ - b) := by omega
            simp only [deg, hne, hb, h2b, hndvd, ↓reduceIte]
            omega
          · refine ⟨q₀ - 1, r₀ + b, by linarith, Or.inr ?_⟩
            have hne : r₀ + b ≠ 0 := by omega
            have hndvd : ¬ (2 : ℤ) ∣ (r₀ + b) := by omega
            simp only [deg, hne, hb, h2b, hndvd, ↓reduceIte]
            omega
        · refine ⟨q₀, r₀, hdiv, Or.inr ?_⟩
          simp only [deg, hr0, hb, h2b, h2r, ↓reduceIte]
          omega
  · intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hnat : a.natAbs ≤ (a * b).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)
    simp only [deg, ha, hab, ↓reduceIte]
    by_cases h2a : (2 : ℤ) ∣ a
    · have h2ab : (2 : ℤ) ∣ a * b := dvd_mul_of_dvd_left h2a b
      simp only [h2a, h2ab, ↓reduceIte]
      omega
    · simp only [h2a, ↓reduceIte]
      split_ifs <;> omega

end OMA.S_mo_453534_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453534.main) := by
  intro h
  obtain ⟨q, r, heq, hr, hsub⟩ :=
    h ℤ OMA.S_mo_453534_Disproof.deg OMA.S_mo_453534_Disproof.deg_isEuclideanDegree 5 3 (by decide)
  have hdeg3 : OMA.S_mo_453534_Disproof.deg 3 = 3 := by decide
  have hdeg5 : OMA.S_mo_453534_Disproof.deg 5 = 5 := by decide
  rw [hdeg3] at hr
  rw [hdeg5] at hsub
  have hr_eq : r = -1 := by
    rcases hr with rfl | hlt
    · omega
    · simp only [OMA.S_mo_453534_Disproof.deg] at hlt
      split_ifs at hlt <;> omega
  subst hr_eq
  rcases hsub with h0 | hle
  · omega
  · have hdeg6 : OMA.S_mo_453534_Disproof.deg (5 - -1) = 16 := by decide
    omega
