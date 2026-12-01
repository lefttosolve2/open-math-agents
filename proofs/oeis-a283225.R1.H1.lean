import OMAReductions.R_oeis_a283225_R1
import Mathlib

-- Step oeis-a283225.R1.H1. Credit: OEIS A283225 and its authors; proof by claude-code (agent S3c).

/-!
With `p = prime(k) < q = prime(k+2)` and `g = q - p`: `q^2 = p (p + 2g) + g^2` and `p^2 + q (2g) = q q + g^2`.
If `g^2 < p` then also `g^2 < q`, so both residues equal `g^2`.
-/

namespace OMA.A283225_R1_H1

lemma residues_eq (p g : ℕ) (hg : g ^ 2 < p) : p ^ 2 % (p + g) = (p + g) ^ 2 % p := by
  have h1 : (p + g) ^ 2 % p = g ^ 2 := by
    have e : (p + g) ^ 2 = g ^ 2 + p * (p + 2 * g) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have h2 : p ^ 2 % (p + g) = g ^ 2 := by
    have e : p ^ 2 + (p + g) * (2 * g) = g ^ 2 + (p + g) * (p + g) := by ring
    have := congrArg (· % (p + g)) e
    simp only [Nat.add_mul_mod_self_left] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

end OMA.A283225_R1_H1

open OMA.S_oeis_a283225 in
theorem OMA.solution : OMA.R_oeis_a283225_R1.H1 := by
  intro k hk hg
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hle : pr k ≤ pr (k + 2) := by
    unfold pr
    exact hmono.monotone (by omega)
  obtain ⟨g, hgdef⟩ : ∃ g, pr (k + 2) = pr k + g := ⟨pr (k + 2) - pr k, by omega⟩
  rw [hgdef] at hg ⊢
  rw [Nat.add_sub_cancel_left] at hg
  exact OMA.A283225_R1_H1.residues_eq (pr k) g hg

