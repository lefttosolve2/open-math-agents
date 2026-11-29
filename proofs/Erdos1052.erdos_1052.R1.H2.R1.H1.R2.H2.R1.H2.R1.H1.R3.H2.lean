import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro n p i hn S hS hpS _ hp31 hp15 hchain
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hpp, hp2, _⟩ := (hS p).mp hpS
  have hp_odd : p % 2 = 1 := (hpp.eq_two_or_odd).resolve_left hp2
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  have hv2p : (1 + p ^ 2).factorization 2 = 1 := by
    have h2d : 2 ∣ 1 + p ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have h4nd : ¬ 2 ^ 2 ∣ 1 + p ^ 2 := by
      intro h4; have : (1 + p ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4; omega
    have hge1 : 1 ≤ (1 + p ^ 2).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2d
    have hlt2 : (1 + p ^ 2).factorization 2 < 2 := by
      by_contra hge2; push Not at hge2
      exact h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hge2)
    omega
  have hp23 : (1 + p ^ 2) % 3 = 2 := by
    have h3 : p % 3 = 1 := by omega
    rw [Nat.add_mod, pow_two, Nat.mul_mod, h3]
  have hp25 : (1 + p ^ 2) % 5 = 2 := by
    have h5 : p % 5 = 1 := by omega
    rw [Nat.add_mod, pow_two, Nat.mul_mod, h5]
  let f : ℕ → ℕ := fun j => 2 ^ (j + 1) * (p - 1) + 1
  have hf_inj : Set.InjOn f (Finset.range (i + 1)) := by
    intro a _ b _ hab
    dsimp [f] at hab
    have hpow : 2 ^ (a + 1) = 2 ^ (b + 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (by omega)
    have := Nat.pow_right_injective (by decide : 1 < 2) hpow
    omega
  have himg_sub : (Finset.range (i + 1)).image f ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hq
    have hji : j ≤ i := by have := Finset.mem_range.mp hjr; omega
    have hqm : f j ∈ n.primeFactors := (hchain j hji).1
    have hqgt2 : 2 < f j := by
      dsimp [f]
      have hp1 : 30 ≤ p - 1 := by omega
      have : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    exact Finset.mem_erase.mpr ⟨by omega, hqm⟩
  have hil : i + 1 ≤ (n.primeFactors.erase 2).card := by
    calc i + 1 = (Finset.range (i + 1)).card := (Finset.card_range (i + 1)).symm
      _ = ((Finset.range (i + 1)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (n.primeFactors.erase 2).card := Finset.card_le_card himg_sub
  have hq1 : ∀ j ≤ i, n.factorization (2 ^ (j + 1) * (p - 1) + 1) = 1 := by
    intro j hji
    obtain ⟨hqm, hqnS⟩ := hchain j hji
    set q := 2 ^ (j + 1) * (p - 1) + 1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqm
    have hq2 : q ≠ 2 := by
      dsimp [q]
      have hp1 : 30 ≤ p - 1 := by omega
      have : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn0).mp hqd
    have hlt2 : n.factorization q < 2 := by
      by_contra hge; push Not at hge
      exact hqnS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  exact ⟨hv2p, hp23, hp25, hil, hq1⟩
