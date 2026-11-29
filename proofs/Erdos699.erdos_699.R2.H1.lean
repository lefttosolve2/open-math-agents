import OMAReductions.R_Erdos699_erdos_699_R2
import Mathlib

/-!
Step H1 of reduction R2: the Erdős 699 statement for lower index `i = 1, 2`.

The argument is the divisor-transfer lemma: if the two binomial coefficients
were coprime, a divisor of `n.choose i` coprime to `n.choose j` would divide
`j.choose i`, which contradicts monotonicity of binomial coefficients on this
range.
-/
namespace OMA.E699SmallIndex

/-- A divisor of one binomial coefficient, coprime to another, transfers to a
binomial coefficient with a smaller upper argument. -/
lemma divisor_transfer {n i j d : ℕ} (hij : i ≤ j)
    (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) : d ∣ j.choose i := by
  apply hc.dvd_mul_left.mp
  rw [Nat.choose_mul hij]
  exact dvd_mul_of_dvd_left hd _

/-- The full conjectured conclusion for `i = 1` and `i = 2`. -/
lemma small_index {n i j : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2)
    (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hnc : ¬(n.choose i).Coprime (n.choose j) := by
    intro hc
    have hle := Nat.le_of_dvd (Nat.choose_pos (Nat.le_of_lt hij))
      (divisor_transfer (Nat.le_of_lt hij) (dvd_refl _) hc)
    have hpos := Nat.choose_pos (by omega : i - 1 ≤ j)
    have hstep := Nat.choose_succ_left j i (by omega)
    have hmono := Nat.choose_le_choose i (by omega : j + 1 ≤ n)
    omega
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p, hp, hi2.trans hp.two_le, Nat.dvd_gcd hpi hpj⟩

end OMA.E699SmallIndex

open OMA.E699SmallIndex in
theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2.H1 := by
  intro n i j hi hi2 hij hjn
  exact small_index hi hi2 hij hjn
