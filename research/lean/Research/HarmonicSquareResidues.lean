import Research.HarmonicPowerBlocks

/-!
# The second block of harmonic-factorial residues

For modulus m ≥ 2, A000276 at 2m+k+2 reduces modulo m² to
3m ((m−1)!)² (k+1)!. For prime m the Wilson factor disappears.
-/

namespace HarmonicFactorialResidues

private theorem lift_residue (m : ℕ) (a b : ℤ) (h : (a : ZMod m) = (b : ZMod m)) :
    (m : ZMod (m ^ 2)) * a = m * b := by
  have hi := (ZMod.intCast_eq_intCast_iff ..).mp h
  have hx : (m : ℤ) * a ≡ m * b [ZMOD (m ^ 2 : ℕ)] := by
    simpa only [sq, Nat.cast_mul] using (hi.mul_left' (c := (m : ℤ)))
  simpa using (ZMod.intCast_eq_intCast_iff ..).mpr hx

theorem square_residue (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (term (2*m+k+2) : ZMod (m ^ 2)) =
      3 * m * ((m-1).factorial : ZMod (m ^ 2)) ^ 2 * (k+1).factorial := by
  have h := power_residue m (by omega) 1 k
  rw [show harmonicInteger 2 = 3 by decide] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

theorem prime_square_residue (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (term (2*p+k+2) : ZMod (p ^ 2)) = 3 * p * (k+1).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hl := lift_residue p (((p-1).factorial : ℤ) ^ 2) 1 (by simp)
  push_cast at hl
  rw [square_residue p hp.two_le]
  linear_combination 3 * ((k+1).factorial : ZMod (p ^ 2)) * hl

theorem end_of_second_block (p : ℕ) (hp : p.Prime) :
    (term (3*p) : ZMod (p ^ 2)) = - (3 * p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := prime_square_residue p hp (p-2)
  have htwo := hp.two_le
  rw [show 2*p + (p-2) + 2 = 3*p by omega, show p-2+1=p-1 by omega] at h
  have hl := lift_residue p (p-1).factorial (-1) (by simp)
  push_cast at hl
  rw [h]
  linear_combination 3 * hl

theorem square_cutoff {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    ¬ (p : ℤ) ^ 2 ∣ term (3*p) ∧ ∀ j > 3*p, (p : ℤ) ^ 2 ∣ term j := by
  refine ⟨(power_cutoff_sharp_iff p hp 1).2 ?_, fun j hj => power_dvd_from p hp.pos 2 j hj⟩
  change ¬p ∣ 3
  exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)

theorem three_square_cutoff : ¬ (9 : ℤ) ∣ term 7 ∧ ∀ j > 7, (9 : ℤ) ∣ term j :=
  exceptional_cutoff 3 0 (by decide) (by decide) (by decide)

#print axioms square_residue
#print axioms square_cutoff
#print axioms three_square_cutoff

end HarmonicFactorialResidues
