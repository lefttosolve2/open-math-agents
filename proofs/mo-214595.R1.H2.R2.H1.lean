import OMAReductions.R_mo_214595_R1_H2_R2

namespace OMA.R_mo_214595_R1_H2_R2

def squareResidue (p x : ℕ) : ℕ := x ^ 2 % p

theorem squareResidue_iterate (p r : ℕ) :
    ((squareResidue p)^[r]) (10 % p) = 10 ^ 2 ^ r % p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ 2 r, pow_mul]
    exact (Nat.pow_mod _ _ _).symm

theorem excludeResidue (r p k m s : ℕ) (hr : 600 ≤ r)
    (base : r % 6 = 3) (residue : r % m = s % m)
    (coprime : Nat.Coprime 6 m) (startBase : s % 6 = 3) (startLt : s < 6 * m)
    (divisorGe : 2 ≤ p) (divisorLt : p < 10 ^ 8) (hk : k ∈ ({1, 3, 7, 9} : Finset ℕ))
    (cycle : ((squareResidue p)^[6 * m]) (((squareResidue p)^[s]) (10 % p)) =
      ((squareResidue p)^[s]) (10 % p))
    (hit : (((squareResidue p)^[s]) (10 % p) + k) % p = 0) :
    ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬(10 ^ 2 ^ r + k).Prime := by
  have congruence : r ≡ s [MOD 6 * m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨base.trans startBase.symm, residue⟩
  change r % (6 * m) = s % (6 * m) at congruence
  have remainder : r % (6 * m) = s := congruence.trans (Nat.mod_eq_of_lt startLt)
  have decompose : s + (6 * m) * (r / (6 * m)) = r := by
    simpa only [remainder] using Nat.mod_add_div r (6 * m)
  have periodic : ((squareResidue p)^[r]) (10 % p) = ((squareResidue p)^[s]) (10 % p) := by
    rw [← decompose, Nat.add_comm s, Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed cycle _
  have divides : p ∣ 10 ^ 2 ^ r + k := by
    apply Nat.dvd_of_mod_eq_zero
    rwa [← Nat.mod_add_mod, ← squareResidue_iterate, periodic]
  have exponentGe : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
  have powerGe : 10 ^ 8 ≤ 10 ^ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 10) exponentGe
  exact ⟨k, hk, Nat.not_prime_of_dvd_of_lt divides divisorGe
    (divisorLt.trans_le (powerGe.trans (Nat.le_add_right _ _)))⟩

end OMA.R_mo_214595_R1_H2_R2

open OMA.R_mo_214595_R1_H2_R2

theorem OMA.solution : OMA.R_mo_214595_R1_H2_R2.H1 := by
  intro r hr base residues
  rcases residues with h | h | h | h | h | h | h | h
  · exact excludeResidue r 1229 7 17 63 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 283 3 23 111 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 56197 3 37 165 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 29881 9 41 63 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 643 3 53 3 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 1499 7 53 135 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 7013 9 73 285 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact excludeResidue r 86923 7 73 243 hr base h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
