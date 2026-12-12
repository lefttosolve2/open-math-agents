import OMAReductions.R_oeis_a083876_R1
import Mathlib

-- First part: a base b with 2 <= b <= P < minFac k is coprime to k, so the Carmichael property applies.
-- Second part: if q = minFac m <= P, then q divides both m and q^(m-1), hence q divides 1.

theorem OMA.solution : OMA.R_oeis_a083876_R1.H1 := by
  intro n _
  refine ⟨?_, ?_⟩
  · rintro k ⟨hk1, hkp, hc⟩ hP
    refine ⟨hk1, hkp, fun b hb2 hbP => hc b ?_⟩
    by_contra hg
    have hp := Nat.minFac_prime hg
    have hpb : (Nat.gcd b k).minFac ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left b k)
    have hpk : (Nat.gcd b k).minFac ∣ k := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right b k)
    have h1 : k.minFac ≤ (Nat.gcd b k).minFac := Nat.minFac_le_of_dvd hp.two_le hpk
    have h2 : (Nat.gcd b k).minFac ≤ b := Nat.le_of_dvd (by omega) hpb
    omega
  · rintro m ⟨hm1, _, hb⟩
    by_contra hle
    have hq := Nat.minFac_prime (by omega : m ≠ 1)
    have h1 := hb m.minFac hq.two_le (by omega)
    have hd : m.minFac ∣ m.minFac ^ (m - 1) % m :=
      (Nat.dvd_mod_iff (Nat.minFac_dvd m)).mpr (dvd_pow_self _ (by omega))
    rw [h1] at hd
    exact absurd (Nat.dvd_one.mp hd) hq.one_lt.ne'
