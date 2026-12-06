import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H2_R4
import Mathlib

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H2_R4.H1 := by
  intro a c S ha hc hS u hu
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hp, hn⟩ := hS s hs
    refine hp.odd_of_ne_two ?_
    rintro rfl
    exact hn (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s hs => (odd_one.add_odd (hodd s hs)).two_dvd
  have h2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = u * (∏ s ∈ S, (1 + s)) := by
      rw [hu]; ring
    rw [this]
    exact Dvd.dvd.mul_left h1 u
  have hprod : Odd (∏ s ∈ S, s) := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun s hs => hodd s hs)
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hc.mul hprod))
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3
