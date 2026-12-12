import OMAReductions.R_Erdos366_erdos_366_R2
import Mathlib.Tactic
-- Step Erdos366.erdos_366.R2.H1: hypothesis H1 of reduction Erdos366.erdos_366.R2
-- Credit: @ehsanmok
-- If every prime of A divides X, then every prime p of A * X ^ k divides X, so p ^ k divides X ^ k
-- and hence A * X ^ k: the number is k-full (used with k = 2 and k = 3).

namespace OMA.AErdos366H1

theorem full_aux (k A X : ℕ) (hA : 0 < A) (h : ∀ p ∈ A.primeFactors, p ∣ X) :
    Nat.Full k (A * X ^ k) := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hpX : p ∣ X := by
    rcases (Nat.Prime.dvd_mul hpp).mp hd with h1 | h1
    · exact h p (Nat.mem_primeFactors.mpr ⟨hpp, h1, hA.ne'⟩)
    · exact hpp.dvd_of_dvd_pow h1
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hpX k) A

end OMA.AErdos366H1

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R2.H1 := by
  intro A B X Y hA hB _ _ hAX hBY
  exact ⟨OMA.AErdos366H1.full_aux 2 A X hA hAX, OMA.AErdos366H1.full_aux 3 B Y hB hBY⟩
