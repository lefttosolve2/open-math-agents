import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H2 := by
  intro c0 hc Y hY a S
  dsimp only
  intro hSu hS heq T hT hTv
  have hc0 : 0 < c0 := by obtain ⟨k, hk⟩ := hc; omega
  set L := ∏ t ∈ T, ordCompl[2] (1 + t) with hL
  have hprime : ∀ v, v.Prime → v ∣ L → v ≠ 2 ∧ Y < v := by
    intro v hv hvL
    obtain ⟨t, ht, hvt⟩ := (Prime.dvd_finset_prod_iff hv.prime _).mp hvL
    have hn0 : 1 + t ≠ 0 := by omega
    have hv2 : v ≠ 2 := by
      intro h
      subst h
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
        (Nat.coprime_ordCompl Nat.prime_two hn0) hvt
    refine ⟨hv2, ?_⟩
    by_contra hle
    push_neg at hle
    have := hv.two_le
    exact hTv t ht ⟨v, Finset.mem_Icc.mpr ⟨by omega, hle⟩, hv,
      hvt.trans (Nat.ordCompl_dvd _ _)⟩
  have h1 : L ∣ ∏ q ∈ S, (1 + q) :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun t _ => Nat.ordCompl_dvd (1 + t) 2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have h2 : L ∣ 2 * (2 ^ a * c0) * ∏ q ∈ S, q := by
    rw [← heq]; exact h1.trans (dvd_mul_left _ _)
  have hcop1 : Nat.Coprime L (2 * (2 ^ a * c0)) := by
    apply Nat.coprime_of_dvd
    intro k hk hkL hkd
    obtain ⟨hk2, hkY⟩ := hprime k hk hkL
    rcases (Nat.Prime.dvd_mul hk).mp hkd with h | h
    · exact hk2 ((Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp h)
    · rcases (Nat.Prime.dvd_mul hk).mp h with h' | h'
      · exact hk2 ((Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp (hk.dvd_of_dvd_pow h'))
      · have := Nat.le_of_dvd hc0 h'
        omega
  have h3 : L ∣ ∏ q ∈ S, q := hcop1.dvd_of_dvd_mul_left h2
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun s => Y < s)] at h3
  have hcop2 : Nat.Coprime L (∏ s ∈ S.filter (fun s => ¬ Y < s), s) := by
    apply Nat.Coprime.prod_right
    intro s hs
    obtain ⟨hsS, hsY⟩ := Finset.mem_filter.mp hs
    have hsp := (hS s hsS).1
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hsp).mpr
    intro hsL
    exact hsY (hprime s hsp hsL).2
  exact hcop2.dvd_of_dvd_mul_right h3
