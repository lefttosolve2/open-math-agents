import OMAReductions.R_Erdos647_erdos_647_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Compare a predecessor m with a reference B using τ(m)^r/m^s.
At each prime, the ratios of successive local factors decrease. To
compare with exponent b in B, only the two steps adjacent to b matter.
The hypotheses use divisibility by two powers of p to determine which
side needs checking. Primes outside B with p^s ≥ 2^r need no test.
The reference and the ratio r/s may vary with the shift. -/
namespace OMA.R_Erdos647_erdos_647_R2_H3_R2
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m B r s : ℕ, 0 < m → 0 < B →
    (∀ p : ℕ, p.Prime → (p ∣ B ∨ p^s < 2^r) →
      let b := B.factorization p
      (p^(b+1) ∣ m → (b+2)^r ≤ p^s*(b+1)^r) ∧ (¬p^b ∣ m → p^s*b^r ≤ (b+1)^r)) →
    (σ 0 m)^r * B^s ≤ (σ 0 B)^r * m^s

def H2 : Prop :=
  ∃ t : ℕ, 0 < t ∧
    (∀ k ∈ ({1,2,3,4,5,6,8,9,10,12,16,18,20,24} : Finset ℕ),
      Nat.Prime ((720720/k)*t-1)) ∧
    ∀ k : ℕ, 0 < k → k < 720720*t →
      k ∉ ({1,2,3,4,5,6,8,9,10,12,16,18,20,24} : Finset ℕ) →
      (k+3)^8 ≤ 45197^8*(720720*t-k) →
      ∃ B r s : ℕ, 0 < B ∧ 0 < r ∧ 0 < s ∧
        (∀ p : ℕ, p.Prime → (p ∣ B ∨ p^s < 2^r) →
          let b := B.factorization p
          (p^(b+1) ∣ 720720*t-k → (b+2)^r ≤ p^s*(b+1)^r) ∧
          (¬p^b ∣ 720720*t-k → p^s*b^r ≤ (b+1)^r)) ∧
        (σ 0 B)^r*(720720*t-k)^s < (k+3)^r*B^s

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R2.H3 := by
  rintro compare ⟨t,ht,primes,cert⟩
  refine ⟨t,ht,primes,?_⟩
  intro k kp le out cut
  by_cases eq : k=720720*t
  · simp [eq]
  obtain ⟨B,r,s,bp,_,_,checks,low⟩ := cert k kp (by omega) out cut
  have h := compare (720720*t-k) B r s (by omega) bp checks
  by_contra! high
  have v := Nat.mul_le_mul_right (B^s) (Nat.pow_le_pow_left (by omega : k+3 ≤ σ 0 (720720*t-k)) r)
  exact (not_le_of_gt low) (v.trans h)
end OMA.R_Erdos647_erdos_647_R2_H3_R2
