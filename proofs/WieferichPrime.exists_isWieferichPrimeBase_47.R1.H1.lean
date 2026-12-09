import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1
import Mathlib

-- Proof of WieferichPrime.exists_isWieferichPrimeBase_47.R1.H1
-- Credit: @DiscoCharlie

open WieferichPrime

namespace OMA.P_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1

private lemma not_wieferich_47_of_zmod {p : ℕ}
    (h : ((47 : ZMod (p ^ 2)) ^ (p - 1)) ≠ 1) : ¬ IsWieferichPrimeBase 47 p := by
  intro hw
  have hmod : 47 ^ (p - 1) ≡ 1 [MOD p ^ 2] := hw.pow_modEq (by norm_num)
  have hz : ((47 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simp at hz
  exact h hz

private lemma half_pow_split_47 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : IsWieferichPrimeBase 47 p) :
    p ^ 2 ∣ 47 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 47 ^ ((p - 1) / 2) + 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h'
    · omega
    · exact h'
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  set x := 47 ^ m
  have hx : 1 ≤ x := Nat.one_le_pow m 47 (by norm_num)
  have hfac : (x - 1) * (x + 1) = 47 ^ (p - 1) - 1 := by
    have hxsq : x * x = 47 ^ (p - 1) := by
      rw [← pow_add, show m + m = 2 * m by ring, h2m]
    zify [hx, Nat.one_le_pow (p - 1) 47 (by norm_num)]
    have : (x : ℤ) * x = (47 ^ (p - 1) : ℤ) := by exact_mod_cast hxsq
    linarith
  have hdvd : p ^ 2 ∣ (x - 1) * (x + 1) := by
    rw [hfac]
    exact h.sq_dvd_pow_sub_one
  by_cases h1 : p ∣ x - 1
  · have hnot : ¬ p ∣ x + 1 := by
      intro h2
      have hsub : p ∣ (x + 1) - (x - 1) := Nat.dvd_sub h2 h1
      have htwo : (x + 1) - (x - 1) = 2 := by omega
      rw [htwo] at hsub
      have := Nat.le_of_dvd (by norm_num) hsub
      omega
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hnot).pow_left 2).dvd_of_dvd_mul_right hdvd)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hdvd)

theorem proof : OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1.H1 := by
  constructor
  · rintro ⟨p, hw⟩
    have hp : p.Prime := hw.prime
    have hge23 : 23 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p
      all_goals
        first
        | exact absurd hp (by decide)
        | exact not_wieferich_47_of_zmod (by decide) hw
    have hne47 : p ≠ 47 := by
      rintro rfl
      have hdvd : 47 ∣ 47 ^ 46 - 1 := dvd_trans (dvd_pow_self 47 (by norm_num)) hw.sq_dvd_pow_sub_one
      have h47 : 47 ∣ 47 ^ 46 := dvd_pow_self 47 (by norm_num)
      have h1 : 47 ∣ 1 := by
        have hsub := Nat.dvd_sub h47 hdvd
        have hpos : 1 ≤ 47 ^ 46 := Nat.one_le_pow 46 47 (by norm_num)
        have heq : 47 ^ 46 - (47 ^ 46 - 1) = 1 := by omega
        rwa [heq] at hsub
      omega
    have hpow : ∀ k : ℕ, IsWieferichPrimeBase (47 ^ k) p := by
      intro k
      rw [isWieferichPrimeBase_iff_pow_modEq (by positivity)]
      refine ⟨hp, ?_⟩
      have h47 := hw.pow_modEq (by norm_num)
      rw [← pow_mul, mul_comm k (p - 1), pow_mul]
      simpa using h47.pow k
    exact ⟨p, hp, hge23, hne47, hpow, half_pow_split_47 hp (by omega) hw⟩
  · rintro ⟨p, _, _, _, hpow, _⟩
    exact ⟨p, by simpa using hpow 1⟩

end OMA.P_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1

theorem OMA.solution : OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1.H1 :=
  OMA.P_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1.proof
