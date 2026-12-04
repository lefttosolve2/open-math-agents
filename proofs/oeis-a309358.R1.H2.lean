import OMAReductions.R_oeis_a309358_R1
import Mathlib

/-!
Step `oeis-a309358.R1.H2`.

A309358 on `2 ≤ t < 10`: each `10 ^ (2 ^ t) + 1` is composite. An explicit prime divisor is
exhibited (`73, 17, 353, 19841, 1265011073, 257, 10753, 1514497` for `t = 2, ..., 9`); the
divisibility is a literal computation, the cofactor is bounded below by `omega` on the evaluated
equation, and `Nat.not_prime_mul` gives the contradiction with the primality hypothesis.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t h2 h10
  interval_cases t
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (73 : ℕ) ∣ 10 ^ (2 ^ 2) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (17 : ℕ) ∣ 10 ^ (2 ^ 3) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (353 : ℕ) ∣ 10 ^ (2 ^ 4) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (19841 : ℕ) ∣ 10 ^ (2 ^ 5) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (1265011073 : ℕ) ∣ 10 ^ (2 ^ 6) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (257 : ℕ) ∣ 10 ^ (2 ^ 7) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (10753 : ℕ) ∣ 10 ^ (2 ^ 8) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
  · intro hp
    obtain ⟨m, hm⟩ := (by decide : (1514497 : ℕ) ∣ 10 ^ (2 ^ 9) + 1)
    norm_num at hm
    rw [hm] at hp
    exact absurd hp (Nat.not_prime_mul (by decide) (by omega))
