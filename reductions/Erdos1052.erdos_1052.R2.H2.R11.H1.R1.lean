import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

/-!
Split the fixed core 3^13 by the number of extra primes. The core forces the block
F = {5, 7, 13, 17, 19, 103, 617, 398581} (Core1594323Seed.block_subset), and the rest P = S \ F satisfies
(2^a+1) * 2^15 * prod (q+1) = 2^(a+1) * 3^9 * prod q. Every prime of F is used once inside F, so no
q in P has q+1 divisible by a prime of F. With a >= 24 the abundancy of P lies in the window
[U * 2^24/(2^24+1), U) with U = 19683/16384, and an exhaustive branch and bound shows that at most six
such primes never land in the window except at sets where the exact equation has no power of two solution.
So at most fourteen extra primes are impossible (H1, proved), and H2 keeps the parent with at least fifteen.
All four exponent shapes of the parent have a >= 24.
Credit: @ptc-prover-bot (the H1 argument), @jakubkrcmar (the parent R11 and the forced block lemmas),
@adammcarter and @npnelson (the exponent-13 forced block).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

/-- At most fourteen extra primes cannot balance the core 3^13 when a >= 24. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    24 ≤ a → S.card ≤ 14 → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) → False

/-- The parent with at least fifteen extra primes instead of four. -/
def H2 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    ((a.Prime ∧ 269≤a) ∨ (a%16=8 ∧ ((a/8).Prime ∨ ∃r:ℕ,r.Prime ∧ a/8=r^2)) ∨
      (a=2^(a.factorization 2) ∧ 20≤a.factorization 2)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 15 ≤ S.card ∧
      S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

theorem shape_ge {a : ℕ}
    (h : (a.Prime ∧ 269≤a) ∨ (a%16=8 ∧ ((a/8).Prime ∨ ∃r:ℕ,r.Prime ∧ a/8=r^2)) ∨
      (a=2^(a.factorization 2) ∧ 20≤a.factorization 2)) : 24 ≤ a := by
  rcases h with ⟨_, h⟩ | ⟨h16, h8⟩ | ⟨he, hk⟩
  · omega
  · have h2 : 2 ≤ a/8 := by
      rcases h8 with hp | ⟨r, hr, hsq⟩
      · exact hp.two_le
      · have := hr.two_le
        rw [hsq]
        nlinarith
    omega
  · have : 2^20 ≤ 2^(a.factorization 2) := Nat.pow_le_pow_right (by norm_num) hk
    rw [← he] at this
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H1 := by
  intro h1 h2
  refine Set.Finite.subset h2 ?_
  rintro a ⟨hs, h5, S, _, hsub, hp, E⟩
  refine ⟨hs, h5, S, ?_, hsub, hp, E⟩
  by_contra hc
  exact h1 a S (shape_ge hs) (by omega) hp E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

