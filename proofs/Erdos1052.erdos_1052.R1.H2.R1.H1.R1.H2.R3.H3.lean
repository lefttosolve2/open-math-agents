import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Pre-verified proof of PR #41927 H3 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H3`)
For odd `z` and any `e`, `(1 + z^e).factorization 2 ≤ (1 + z).factorization 2`.
Credit: @DPS0340
-/

namespace Scratch41927H3

theorem h3 :
    ∀ z e : ℕ, Odd z → (1 + z ^ e).factorization 2 ≤ (1 + z).factorization 2 := by
  intro z e hz
  obtain ⟨k, rfl⟩ := hz
  have h1z_ne : 1 + (2 * k + 1) ≠ 0 := by omega
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even e = m + m: (2k+1)^(2m) ≡ 1 (mod 4), so 1 + z^e ≡ 2 (mod 4), v_2 = 1 ≤ v_2(1 + z)
    have hmod4 : (2 * k + 1) ^ (m + m) % 4 = 1 := by
      rw [← two_mul, pow_mul]
      have hsq : (2 * k + 1) ^ 2 % 4 = 1 := by
        have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        rw [this, Nat.mul_add_mod]
      induction m with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, Nat.mul_mod, ih, hsq]
    have h1ze_ne : 1 + (2 * k + 1) ^ (m + m) ≠ 0 := by positivity
    have hnot4 : ¬ (2 ^ 2 ∣ 1 + (2 * k + 1) ^ (m + m)) := by
      intro hd
      have h0 : (1 + (2 * k + 1) ^ (m + m)) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    have hv_le1 : (1 + (2 * k + 1) ^ (m + m)).factorization 2 ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ (1 + (2 * k + 1) ^ (m + m)).factorization 2 := by omega
      exact hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization h1ze_ne).mpr h2le)
    have hv_ge1 : 1 ≤ (1 + (2 * k + 1)).factorization 2 := by
      have hd2 : 2 ^ 1 ∣ 1 + (2 * k + 1) := ⟨k + 1, by omega⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization h1z_ne).mp hd2
    omega
  · -- Odd e = 2*m + 1: 1 + z^e = (1 + z) * Q with Q odd!
    have hfactor : ∃ Q : ℕ, Odd Q ∧ 1 + (2 * k + 1) ^ (2 * m + 1) = (1 + (2 * k + 1)) * Q := by
      induction m with
      | zero =>
        exact ⟨1, ⟨0, rfl⟩, by ring⟩
      | succ r ih =>
        obtain ⟨Q, ⟨t, rfl⟩, hQ⟩ := ih
        set a := 2 * k + 1
        have ha1 : 1 ≤ a := by dsimp [a]; omega
        have h1le : a - 1 ≤ a ^ 2 * (2 * t + 1) := by
          have ha_le : a ≤ a ^ 2 := by nlinarith
          have : a ^ 2 ≤ a ^ 2 * (2 * t + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        refine ⟨(a ^ 2) * (2 * t + 1) - (a - 1), ?_, ?_⟩
        · have ha_odd : Odd a := ⟨k, rfl⟩
          have ha2_odd : Odd (a ^ 2) := ha_odd.pow
          have hprod_odd : Odd (a ^ 2 * (2 * t + 1)) := ha2_odd.mul ⟨t, rfl⟩
          obtain ⟨u, hu⟩ := hprod_odd
          refine ⟨u - k, ?_⟩
          have : a - 1 = 2 * k := rfl
          omega
        · have hsub_le : (1 + a) * (a - 1) ≤ (1 + a) * (a ^ 2 * (2 * t + 1)) :=
            Nat.mul_le_mul_left (1 + a) h1le
          have hstep : 1 + a ^ (2 * (r + 1) + 1) + (1 + a) * (a - 1) =
              a ^ 2 * (1 + a ^ (2 * r + 1)) := by
            zify [ha1]
            ring
          rw [hQ] at hstep
          have hmul_sub : (1 + a) * (a ^ 2 * (2 * t + 1) - (a - 1)) =
              (1 + a) * (a ^ 2 * (2 * t + 1)) - (1 + a) * (a - 1) := Nat.mul_sub _ _ _
          rw [hmul_sub]
          have : a ^ 2 * ((1 + a) * (2 * t + 1)) = (1 + a) * (a ^ 2 * (2 * t + 1)) := by ring
          omega
    obtain ⟨Q, hQodd, hQeq⟩ := hfactor
    have hQne : Q ≠ 0 := hQodd.pos.ne'
    have hQfac : Q.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨t, rfl⟩ := hQodd
      omega
    rw [hQeq, Nat.factorization_mul h1z_ne hQne]
    simp [hQfac]

end Scratch41927H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 := Scratch41927H3.h3
