import OMAStatements.S_mo_425716
import Mathlib

open OMA.S_mo_425716

theorem OMA.solution : type_of% @OMA.S_mo_425716.main := by
  intro p hp
  unfold relTot
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hm1, hmp⟩, hcop⟩
    by_contra hne
    have hm : m ≠ 1 := hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
    have hqle : q ≤ p := le_trans (Nat.le_of_dvd (by omega) hqm) hmp
    have hqn : q ∣ primorial p := by
      unfold primorial
      exact Finset.dvd_prod_of_mem (fun x => x)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
    have h1 : q ∣ Nat.gcd (primorial p) m := Nat.dvd_gcd hqn hqm
    rw [hcop] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  · rintro rfl
    exact ⟨⟨le_refl _, hp.one_lt.le⟩, Nat.coprime_one_right _⟩
