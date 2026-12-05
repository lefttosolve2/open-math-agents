import OMAReductions.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1
import Mathlib

-- Proof of WieferichMirimanoffPrime.exists_isWieferichPrime_and_isMirimanoffPrime.R1.H1
-- Credit: @DiscoCharlie

open WieferichMirimanoffPrime

namespace OMA.P_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1_H1

private lemma half_pow_split {c p : ℕ} (hc : 1 ≤ c) (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : IsWieferichPrimeBase c p) :
    p ^ 2 ∣ c ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ c ^ ((p - 1) / 2) + 1 := by
  have hodd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl | h'
    · exact absurd rfl h2
    · exact h'
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  set x := c ^ m
  have hx : 1 ≤ x := Nat.one_le_pow m c (by omega)
  have hfac : (x - 1) * (x + 1) = c ^ (p - 1) - 1 := by
    have hxsq : x * x = c ^ (p - 1) := by
      rw [← pow_add, show m + m = 2 * m by ring, h2m]
    zify [hx, Nat.one_le_pow (p - 1) c (by omega)]
    have : (x : ℤ) * x = (c ^ (p - 1) : ℤ) := by exact_mod_cast hxsq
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
    have hcop : Nat.Coprime (p ^ 2) (x + 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
    exact Or.inl (hcop.dvd_of_dvd_mul_right hdvd)
  · have hcop : Nat.Coprime (p ^ 2) (x - 1) :=
      (hp.coprime_iff_not_dvd.mpr h1).pow_left 2
    exact Or.inr (hcop.dvd_of_dvd_mul_left hdvd)

theorem proof : OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1.H1 := by
  constructor
  · rintro ⟨p, hw, hm⟩
    have hp : p.Prime := hw.prime
    have hge13 : 13 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p
      all_goals
        first
        | exact absurd hw (by decide)
        | exact absurd hm (by decide)
    have hsmooth : ∀ a b : ℕ, IsWieferichPrimeBase (2 ^ a * 3 ^ b) p := by
      intro a b
      have hne : 2 ^ a * 3 ^ b ≠ 0 := by positivity
      rw [isWieferichPrimeBase_iff_pow_modEq hne]
      refine ⟨hp, ?_⟩
      have h2 : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := hw.pow_modEq (by norm_num)
      have h3 : 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] := hm.pow_modEq (by norm_num)
      have heq : (2 ^ a * 3 ^ b) ^ (p - 1) = (2 ^ (p - 1)) ^ a * (3 ^ (p - 1)) ^ b := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a (p - 1), mul_comm b (p - 1), pow_mul, pow_mul]
      rw [heq]
      simpa using (h2.pow a).mul (h3.pow b)
    exact ⟨p, hp, hge13, hsmooth,
      half_pow_split (by norm_num) hp (by omega) hw,
      half_pow_split (by norm_num) hp (by omega) hm⟩
  · rintro ⟨p, _, _, hsmooth, _, _⟩
    have h2 : IsWieferichPrime p := by simpa using hsmooth 1 0
    have h3 : IsMirimanoffPrime p := by simpa using hsmooth 0 1
    exact ⟨p, h2, h3⟩

end OMA.P_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1_H1

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1.H1 :=
  OMA.P_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1_H1.proof
