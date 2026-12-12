import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

namespace CollatzRepeatResidue

/-- An odd coefficient is cancellable modulo every power of two. -/
theorem cancel_odd (h z : ℤ) (k : ℕ) :
    (2 : ℤ)^k ∣ (2*h+1)*z ↔ (2 : ℤ)^k ∣ z := by
  have base : IsCoprime (2 : ℤ) (2*h+1) := ⟨-h, 1, by ring⟩
  exact ⟨base.pow_left.dvd_of_dvd_mul_left, fun hz => dvd_mul_of_dvd_right hz _⟩

/-- Compare the affine gap at a candidate and a known prefix realizer.
The earlier prefix's coefficient is multiplied by a positive power of two. -/
theorem repeat_residue (h b c n r : ℤ) (k : ℕ)
    (realizer : (2 : ℤ)^k ∣ ((2*h+1)-2*b)*r+c) :
    (2 : ℤ)^k ∣ ((2*h+1)-2*b)*n+c ↔ (2 : ℤ)^k ∣ n-r := by
  have diff :
      (((2*h+1)-2*b)*n+c) - (((2*h+1)-2*b)*r+c) =
        (2*(h-b)+1)*(n-r) := by ring
  constructor
  · intro hn
    have hd := dvd_sub hn realizer
    rw [diff] at hd
    exact (cancel_odd (h-b) (n-r) k).mp hd
  · intro hn
    have hd := (cancel_odd (h-b) (n-r) k).mpr hn
    rw [← diff] at hd
    have hs := dvd_add hd realizer
    have identity :
        (((2*h+1)-2*b)*n+c) - (((2*h+1)-2*b)*r+c) +
          (((2*h+1)-2*b)*r+c) = ((2*h+1)-2*b)*n+c := by ring
    rw [identity] at hs
    exact hs

#print axioms cancel_odd
#print axioms repeat_residue

end CollatzRepeatResidue
