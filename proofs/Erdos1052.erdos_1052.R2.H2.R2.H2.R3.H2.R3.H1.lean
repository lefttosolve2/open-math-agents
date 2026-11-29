import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3
-- Credit: @huddster2000
-- H1 := ∀ c : ℕ, ∀ Y : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,     let b := 2 ^ a * c     let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)     S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →     ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →       (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →       1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧         Odd (ordCompl[2] (1 + t)) ∧         2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H1 := by
  intro c Y a S b u
  intro hSu hSp t ht hne hno
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hSu ht)).1
  have htp : t.Prime := (hSp t ht).1
  have hodd : Odd t := htp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ 1 + t := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hm0 : 1 + t ≠ 0 := by omega
  have hcop := Nat.coprime_ordCompl Nat.prime_two hm0
  have hoddo : Odd (ordCompl[2] (1 + t)) := Nat.coprime_two_left.mp hcop
  refine ⟨Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm0 h2, ?_, hoddo,
    Nat.ordProj_mul_ordCompl_eq_self _ _⟩
  by_contra hY
  push_neg at hY
  have hpos : 0 < ordCompl[2] (1 + t) := hoddo.pos
  have hvp : (ordCompl[2] (1 + t)).minFac.Prime := Nat.minFac_prime hne
  have hvd : (ordCompl[2] (1 + t)).minFac ∣ ordCompl[2] (1 + t) := Nat.minFac_dvd _
  have hv2 : (ordCompl[2] (1 + t)).minFac ≠ 2 := by
    intro h
    rw [h] at hvd
    exact (Nat.not_even_iff_odd.mpr hoddo) (even_iff_two_dvd.mpr hvd)
  have hv3 : 3 ≤ (ordCompl[2] (1 + t)).minFac := by
    have := hvp.two_le
    omega
  have hvle : (ordCompl[2] (1 + t)).minFac ≤ ordCompl[2] (1 + t) := Nat.minFac_le hpos
  exact hno ⟨_, Finset.mem_Icc.mpr ⟨hv3, by omega⟩, hvp, hvd.trans (Nat.ordCompl_dvd _ _)⟩
