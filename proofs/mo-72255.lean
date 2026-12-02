import OMAStatements.S_mo_72255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  have hG : Real.Gamma (s : ℝ) = ((s - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    simp [Real.Gamma_nat_eq_factorial]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [OMA.S_mo_72255.P, hG]
  rw [Real.cos_eq_zero_iff]
  have key : (∃ k : ℤ, Real.pi / 2 * ((((s - 1).factorial : ℝ) + 1) / s) =
      (2 * k + 1) * Real.pi / 2) ↔ ∃ k : ℤ, ((s - 1).factorial : ℤ) + 1 = s * (2 * k + 1) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : (((s - 1).factorial : ℝ) + 1) / s = 2 * k + 1 := by
        have hpi : Real.pi / 2 ≠ 0 := by positivity
        exact mul_left_cancel₀ hpi (by rw [hk]; ring)
      rw [div_eq_iff hs0.ne'] at h1
      exact_mod_cast (by linarith : (((s - 1).factorial : ℝ) + 1) = s * (2 * k + 1))
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : (((s - 1).factorial : ℝ) + 1) = s * (2 * k + 1) := by exact_mod_cast hk
      rw [h1, mul_div_cancel_left₀ _ hs0.ne']
      ring
  rw [key]
  constructor
  · rintro ⟨k, hk⟩
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hk
      omega
    rw [Nat.prime_iff_fac_equiv_neg_one hs1]
    have hdvd : (s : ℤ) ∣ ((s - 1).factorial : ℤ) + 1 := ⟨_, hk⟩
    have : ((((s - 1).factorial : ℤ) + 1 : ℤ) : ZMod s) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at this
    linear_combination this
  · intro hp
    have hw := (Nat.prime_iff_fac_equiv_neg_one hp.one_lt.ne').1 hp
    have hdvd : (s : ℤ) ∣ ((s - 1).factorial : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hw]; ring
    obtain ⟨m, hm⟩ := hdvd
    have hodd : Odd m := by
      rcases hp.eq_two_or_odd' with rfl | hso
      · simp at hm; exact ⟨0, by omega⟩
      · have hfe : Even ((s - 1).factorial : ℤ) := by
          have h2 : 2 ≤ s - 1 := by
            have := hp.two_le
            rcases hso with ⟨j, hj⟩; omega
          exact_mod_cast (even_iff_two_dvd.2 (Nat.dvd_factorial (by norm_num) h2))
        have hlhs : Odd (((s - 1).factorial : ℤ) + 1) := hfe.add_one
        rw [hm] at hlhs
        exact (Int.odd_mul.1 hlhs).2
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨k, by rw [hm]⟩
