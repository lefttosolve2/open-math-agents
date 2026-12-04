import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Prime support and multiplicity of cyclotomic values without primitive factors. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

open Polynomial

-- An old prime divisor is the largest prime factor of the index.
def H1 : Prop :=
  ∀ q n r k : ℕ, 2 ≤ q → 3 ≤ n → r.Prime →
    r ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs →
    0 < k → k < n → r ∣ q ^ k - 1 →
    r ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ r

-- At indices divisible by the residue characteristic, its multiplicity is at most one.
def H2 : Prop :=
  ∀ q n r : ℕ, 2 ≤ q → 3 ≤ n → r.Prime → r ∣ n →
    ¬ r ^ 2 ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hmax hsq q n hq hn hold
  let v := ((cyclotomic n ℤ).eval (q : ℤ)).natAbs
  have classify (r : ℕ) (hr : r.Prime) (hd : r ∣ v) :
      r ∣ n ∧ ∀ s : ℕ, s.Prime → s ∣ n → s ≤ r := by
    obtain ⟨k, hk, hkn, hdiv⟩ := hold r hr hd
    exact hmax q n r k hq hn hr hd hk hkn hdiv
  by_cases hv : v = 1
  · exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, by change v ∣ n.minFac; simp [hv]⟩
  let r := v.minFac
  have hr : r.Prime := Nat.minFac_prime hv
  have hd : r ∣ v := Nat.minFac_dvd _
  obtain ⟨hrn, hlargest⟩ := classify r hr hd
  obtain ⟨t, ht⟩ := hd
  have htone : t = 1 := by
    by_contra h
    let s := t.minFac
    have hs : s.Prime := Nat.minFac_prime h
    have hst : s ∣ t := Nat.minFac_dvd _
    have hsv : s ∣ v := ht ▸ hst.trans (dvd_mul_left _ _)
    obtain ⟨hsn, hsmax⟩ := classify s hs hsv
    have heq : s = r := le_antisymm (hlargest s hs hsn) (hsmax r hr hrn)
    apply hsq q n r hq hn hr hrn
    change r ^ 2 ∣ v
    rw [ht, pow_two]
    exact Nat.mul_dvd_mul_left r (heq ▸ hst)
  exact ⟨r, hr, hrn, by change v ∣ r; simp [ht, htone]⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
