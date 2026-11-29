import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W15P_R2H2R3H2R3H2R3H2R1H1

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  intro L f hf3 hstep
  have h1step : ∀ i < L, 31 * f (i + 1) ≤ f i ∧ f (i + 1) < f i := by
    intro i hi
    obtain ⟨h32, hord⟩ := hstep i hi
    have hv5 : 5 ≤ (1 + f i).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h32
    have h2v : 32 ≤ 2 ^ (1 + f i).factorization 2 :=
      le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hv5)
    have hmul : 2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i := by
      rw [← hord]; exact Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
    have h32f : 32 * f (i + 1) ≤ 1 + f i := by
      rw [← hmul]; exact Nat.mul_le_mul_right _ h2v
    have hf3' : 3 ≤ f (i + 1) := hf3 (i + 1) (by omega)
    omega
  have hind : ∀ j ≤ L, 31 ^ j * f j ≤ f 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hst := (h1step k (by omega)).1
      have hih := ih (by omega)
      calc 31 ^ (k + 1) * f (k + 1) = 31 ^ k * (31 * f (k + 1)) := by ring
        _ ≤ 31 ^ k * f k := Nat.mul_le_mul_left _ hst
        _ ≤ f 0 := hih
  exact ⟨hind L le_rfl, fun i hi => (h1step i hi).2⟩

end W15P_R2H2R3H2R3H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 :=
  W15P_R2H2R3H2R3H2R3H2R1H1.sol
