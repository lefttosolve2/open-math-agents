import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

open scoped Classical

/- Seek a primitive prime divisor of a bounded Mersenne number at which
   the signed root difference is a root of unity of the same exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ, Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    let C := (Finset.Icc 5 (2^a+1)).filter fun p =>
      ∃ t : ℕ, t.Prime ∧ t ∉ ({2,3,139} : Finset ℕ) ∧ t ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun q r : ℕ =>
          r.Prime ∧ r ∉ ({2,3,139} : Finset ℕ) ∧ r ∣ q+1) t p
    (∀ q ∈ C, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ C, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ C, q) →
    ∀ p ∈ C, ¬ 3 ∣ p+1 → (p+1)/2 ∉ C → ∃ d ≤ K, 0 < d ∧ ∃ r : ℕ,
      r.Prime ∧ Odd r ∧ r ∣ 2^d-1 ∧ orderOf (2 : ZMod r) = d ∧
      (-(↑(p-1 : ℕ) : ZMod r))^d = 1

/- In a prime field the powers of an element of order d exhaust the d-th
   roots of unity. Apply this to the inverse of the signed coefficient. -/
def H2 : Prop :=
  ∀ r m d : ℕ, r.Prime → Odd r → orderOf (2 : ZMod r) = d →
    (-(m : ZMod r))^d = 1 → ∃ j : ℕ, r ∣ 2^j*m+1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨K, estimate⟩ orbit
  refine ⟨2^K, ?_⟩
  intro a odd prime low avoid C good balance p hp hthree hhalf
  obtain ⟨d, hd, hdpos, r, hr, ho, hdiv, hord, hroot⟩ :=
    estimate a odd prime low avoid good balance p hp hthree hhalf
  have hpow : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have hle := Nat.le_of_dvd (by omega : 0 < 2^d-1) hdiv
  refine ⟨r, le_trans (by omega : r ≤ 2^d) (Nat.pow_le_pow_right (by decide) hd),
    hr, ho, orbit r (p-1) d hr ho hord hroot⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
