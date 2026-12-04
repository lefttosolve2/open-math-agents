import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2_H2_R1
open scoped Classical

/-- Apart from 3, Mersenne prime divisors of the unitary sum must come
from the odd component, since their binary order is odd. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a →
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    ∀ p : ℕ, p.Prime → (∃ k : ℕ, p+1 = 2^k) → p ∣ u →
      p ∈ insert 3 (∏ q ∈ c.primeFactors, (1+q^c.factorization q)).primeFactors

/-- Bound the distinct Mersenne primes supplied by successors of larger
members of a balanced set. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun p => (∃ k : ℕ, p+1 = 2^k) ∧ ∃ q ∈ S, p < q ∧ p ∣ 1+q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2.H2 := by
  classical
  intro intrinsic supplied c hc hf he
  obtain ⟨K, hk⟩ := supplied c hc hf he
  let A := insert 3 (∏ q ∈ c.primeFactors, (1+q^c.factorization q)).primeFactors
  refine ⟨A.card + K, ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp eqn
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
  let B := S.filter (fun p => (∃ k : ℕ, p+1 = 2^k) ∧ ∃ q ∈ S, p < q ∧ p ∣ 1+q)
  have cover : S.filter (fun p => ∃ k : ℕ, p+1 = 2^k) ⊆ A ∪ B := by
    intro p h
    obtain ⟨hS, hm⟩ := Finset.mem_filter.mp h
    have pp := (hp p hS).1
    have hd : p ∣ (2*b)*∏ q ∈ S, q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hS) _
    rw [← eqn] at hd
    rcases pp.dvd_mul.mp hd with hu | ht
    · exact Finset.mem_union_left _ (intrinsic c a hc (by omega) p pp hm hu)
    · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff pp.prime (fun q : ℕ => 1+q)).mp ht
      have hle := Nat.le_of_dvd (by omega : 0 < 1+q) hdq
      have po := pp.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hS)).1; omega)
      have qo := (hp q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
      have hne : p ≠ q := by
        rintro rfl
        have := (Nat.dvd_add_iff_right (dvd_refl p)).mpr (by simpa [Nat.add_comm] using hdq : p ∣ p+1)
        exact (hp p hq).1.not_dvd_one this
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hm, q, hq, by
        obtain ⟨i, hi⟩ := po
        obtain ⟨j, hj⟩ := qo
        omega, hdq⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hk a ha S hs hsub hp eqn) _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2_H2_R1
