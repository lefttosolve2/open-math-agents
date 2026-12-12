import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro a c S ha hc hS u hu
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    rcases (hS s hs).1.eq_two_or_odd' with h | h
    · exfalso
      apply (hS s hs).2
      rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c
    · exact h
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have hprod : Odd (∏ s ∈ S, s) :=
    Finset.prod_induction (fun s => s) (fun n => Odd n) (fun x y hx hy => hx.mul hy) odd_one hodd
  have h2 : Odd (c * ∏ s ∈ S, s) := hc.mul hprod
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have e : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = u * ∏ s ∈ S, (1 + s) := by
      rw [hu]; ring
    rw [e]
    exact Dvd.dvd.mul_left h1 u
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 h2)
  have h4 : 2 ^ S.card ∣ 2 ^ (a + 1) := Nat.Coprime.dvd_of_dvd_mul_right hcop h3
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4
