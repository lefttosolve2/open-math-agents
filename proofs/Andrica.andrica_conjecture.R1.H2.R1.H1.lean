import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

-- Credit: @ledester
-- One bounded universal test, also used under negation for witness search.
namespace IntervalSieve

def check (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n+1 => f a && check f (a+1) n

theorem spec (f : ℕ → Bool) (a n : ℕ) :
    check f a n = true ↔ ∀ i, a ≤ i → i < a+n → f i = true := by
  induction n generalizing a with
  | zero => simp [check]; omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha, h⟩ i lo hi
      rcases lo.eq_or_lt with rfl | lt
      · exact ha
      · exact h i lt (by omega)
    · exact fun h => ⟨h a le_rfl (by omega), fun i lo hi => h i (by omega) (by omega)⟩

def certificate (x : ℕ) : Bool :=
  !check (fun p => !check (fun d => Nat.blt 0 (p % d)) 2 (x-1)) (x^2+1) (x-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem verified (j : ℕ) (hj : j < 40) : check certificate (25*j+2) 25 = true := by
  interval_cases j <;> decide +kernel

end IntervalSieve

open IntervalSieve in
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  intro x lo hi
  have h := (spec ..).mp (verified ((x-2)/25) (by omega)) x (by omega) (by omega)
  simp only [certificate, Bool.not_eq_true', Bool.eq_false_iff] at h
  by_contra! none
  apply h
  rw [spec]
  intro p hp hu
  have upper : p < x * (x+1) := by rw [mul_add, mul_one, ← sq]; omega
  have comp := none p (Finset.mem_Ioo.mpr ⟨hp, upper⟩)
  have large : 1 < p := by nlinarith
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) comp
  have small : p.minFac ≤ x := by nlinarith
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro test
  have bad := (spec ..).mp test p.minFac (Nat.minFac_prime large.ne').two_le (by omega)
  simp [Nat.blt_eq, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)] at bad
