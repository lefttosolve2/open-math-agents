import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R3
-- Credit: @muhuuh
-- Every s ∈ S is an odd prime (2 divides 2^a·c), so 2 | 1 + s and 2^|S| divides ∏ (1 + s), hence the
-- right side 2^(a+1) · (c · ∏ s). Since c · ∏ s is odd, 2^|S| | 2^(a+1), i.e. |S| ≤ a + 1.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro a c S ha hc hS u hbal
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2pow : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have hPodd : Odd (∏ s ∈ S, s) :=
    Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one hodd
  have hdiv : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h := dvd_mul_of_dvd_right h2pow u
    rw [hbal] at h
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rwa [e] at h
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hc.mul hPodd))
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hdiv)
