import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

/-!
# Step `Erdos342.erdos_342.parts.iii.R1.H2.R1.H1`

Bridge from dyadic superlinear growth to superlinear growth at *all* indices, for Ulam sequences.

`H1` of the merged reduction `R1.H2.R1` (@Oceanswave) is
`(∀ a IsUlam, ∀ M ∃ K ∀ k ≥ K, M * 2^k ≤ a (2^k)) → (∀ a IsUlam, ∀ M, ∀ᶠ n, M * n ≤ a n)`.
Proof: given `M`, apply the dyadic hypothesis with `2 * M` to get `K`. For `n ≥ 2^K`, bracket
`2^k ≤ n < 2^(k+1)` with `k = Nat.log 2 n` (so `K ≤ k`), and use strict monotonicity of Ulam
sequences (`ulam_strictMono`, from the parent reduction `R1`):
`M * n ≤ M * 2^(k+1) = (2 * M) * 2^k ≤ a (2^k) ≤ a n`.
-/

namespace Erdos342R1H2R1H1Proof

open Filter
open scoped Classical

private theorem dyadic_bracket (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  refine ⟨Nat.log 2 n, Nat.pow_log_le_self 2 hn.ne', ?_⟩
  exact Nat.lt_pow_succ_log_self (by norm_num) n

private theorem bridge :
    OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro hdyad a ha M
  obtain ⟨K, hK⟩ := hdyad a ha (2 * M)
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hn1 : 1 ≤ n := le_trans hK1 hn
  have hnpos : 0 < n := hn1
  obtain ⟨k, hk_le, hk_lt⟩ := dyadic_bracket n hnpos
  have hKk : K ≤ k := by
    by_contra h
    push Not at h
    have hmono : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hstep1 : M * n ≤ M * 2 ^ (k + 1) := Nat.mul_le_mul_left M (le_of_lt hk_lt)
  have hstep2 : M * 2 ^ (k + 1) = (2 * M) * 2 ^ k := by ring
  have hstep3 : (2 * M) * 2 ^ k ≤ a (2 ^ k) := hK k hKk
  have hstep4 : a (2 ^ k) ≤ a n :=
    (OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha).monotone hk_le
  calc M * n ≤ M * 2 ^ (k + 1) := hstep1
    _ = (2 * M) * 2 ^ k := hstep2
    _ ≤ a (2 ^ k) := hstep3
    _ ≤ a n := hstep4

end Erdos342R1H2R1H1Proof

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 :=
  Erdos342R1H2R1H1Proof.bridge
