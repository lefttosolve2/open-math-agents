import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-!
Split the fixed core 3^7 * 139^2 by the number of extra primes. The core forces the block
F = {5, 19, 23, 137, 151, 547, 4831, 9661} (from 547 | 2188 and 9661 | 19322), and the rest P = S \ F
satisfies (2^a+1) * 2^21 * prod (q+1) = 2^(a+1) * 3^4 * 139^2 * prod q, so a >= 20. Every prime of F is
used once inside F, so no q in P has q+1 divisible by a prime of F. The abundancy of P lies in the window
[U * 2^20/(2^20+1), U) with U = 1565001/1048576, and an exhaustive branch and bound shows that at most
seven such primes never balance. So at most fifteen extra primes are impossible (H1, proved), and H2 keeps
the parent with at least sixteen.
Credit: @ptc-prover-bot (the H1 argument), @jakubkrcmar (the parent R10 and balance_of_test),
@ubuwaits (the fixed-core branch).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

/-- At most fifteen extra primes cannot balance the core 3^7 * 139^2. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5 ≤ a → S.card ≤ 15 → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) → False

/-- The parent with at least sixteen extra primes instead of four. -/
def H2 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^7*139^2)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    ((Odd a ∧ a.Prime) ∨ a.factorization 2=2 ∨ a.factorization 2=3 ∨
      (14≤a.factorization 2 ∧ a=2^(a.factorization 2))) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 16 ≤ S.card ∧
      S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H1 := by
  intro h1 h2
  refine Set.Finite.subset h2 ?_
  rintro a ⟨hs, h5, S, _, hsub, hp, E⟩
  refine ⟨hs, h5, S, ?_, hsub, hp, E⟩
  by_contra hc
  exact h1 a S h5 (by omega) hp E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

