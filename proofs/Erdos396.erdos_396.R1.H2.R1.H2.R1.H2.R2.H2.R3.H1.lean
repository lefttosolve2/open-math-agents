import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R3.H1`

Substituting `r = p + 2 * d`, we have `r - p = 2 * d`, so `2 * (c * (r - p)) = 4 * c * d`.
The bounds `(4 * c - 2) * d ≤ p ≤ 4 * c * d` immediately yield `p ≤ 2 * (c * (r - p)) ≤ r`,
and `c * (2 * d) < p` holds for `c ≥ 2` since `2 * c < 4 * c - 2`, while for `c = 1` equality
`p = 2 * d` is ruled out because `p + 2 * d = 4 * d` cannot be prime.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro c p d hc hd hp hr hle1 hle2
  have hsub : p + 2 * d - p = 2 * d := Nat.add_sub_cancel_left p (2 * d)
  have h4c : (4 * c - 2) + 2 = 4 * c := by omega
  have hmul_eq : (4 * c - 2) * d + 2 * d = 4 * c * d := by
    calc (4 * c - 2) * d + 2 * d = ((4 * c - 2) + 2) * d := by ring
      _ = 4 * c * d := by rw [h4c]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hsub]
    by_cases hc1 : c = 1
    · subst hc1
      have h2d : 2 * d ≤ p := by omega
      have hne : p ≠ 2 * d := by
        intro heq
        have hr4 : p + 2 * d = 2 * (2 * d) := by omega
        have hdvd2 : 2 ∣ p + 2 * d := ⟨2 * d, hr4⟩
        have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hdvd2
        omega
      omega
    · have hlt : 2 * c < 4 * c - 2 := by omega
      have hstrict : (2 * c) * d < (4 * c - 2) * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      nlinarith
  · rw [hsub]; nlinarith
  · rw [hsub]; nlinarith

