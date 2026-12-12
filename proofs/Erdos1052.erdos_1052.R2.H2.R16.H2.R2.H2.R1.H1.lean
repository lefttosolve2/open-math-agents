import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R16.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R16.H2.R2.H2.R1
-- Credit: @gbkr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1.H1 := by
  intro r n hr h2 hch
  by_contra hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  haveI : Fact (k + 1).Prime := ⟨hr⟩
  have hN := hch k (by omega)
  simp only [Nat.add_sub_cancel] at hN
  have h2ne : (2 : ZMod (k + 1)) ≠ 0 := by
    intro h
    have : k + 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (k + 1)).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hf : (2 : ZMod (k + 1)) ^ k = 1 := by
    have := ZMod.pow_card_sub_one_eq_one h2ne
    simpa using this
  have hdvd : k + 1 ∣ 2 ^ k * k + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hf, one_mul]
    exact_mod_cast ZMod.natCast_self (k + 1)
  rcases (Nat.dvd_prime hN).mp hdvd with h | h
  · omega
  · have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
