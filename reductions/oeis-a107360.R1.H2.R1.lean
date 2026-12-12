import OMAReductions.R_oeis_a107360_R1

/-!
# Restrict the Wagstaff-to-Mersenne implication to admissible exponents

An odd exponent giving a prime generalized Wagstaff quotient must be prime.
Among the four admissible forms in A107360, primality forces the usual
Fermat and Mersenne restrictions and excludes two residue classes of the
indices in the forms `4^k±3`.
-/

namespace OMA.R_oeis_a107360_R1_H2_R1

open OMA.S_oeis_a107360 (NA)

/-- Prime generalized Wagstaff quotients have prime odd exponents. -/
def H1 : Prop :=
  ∀ x p : ℕ, 1 < x → Odd p → ((x^p+1)/(x+1)).Prime → p.Prime

/-- The Wagstaff-to-Mersenne implication in the remaining four forms. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ((2^p+1)/3).Prime →
    ((∃ k : ℕ, p = 2^(2^k)+1) ∨
      (∃ k : ℕ, k.Prime ∧ p+1 = 2^k) ∨
      (∃ k : ℕ, (k % 3 ≠ 1 ∨ k = 1) ∧ p = 4^k+3) ∨
      (∃ k : ℕ, (k % 6 ≠ 2 ∨ k = 2) ∧ p+3 = 4^k)) →
    (2^p-1).Prime

private theorem plus_three_filter {k : ℕ} (h : (4^k+3).Prime) :
    k % 3 ≠ 1 ∨ k = 1 := by
  by_contra! contra
  obtain ⟨hmod, hne⟩ := contra
  have expand : 4^k = (4^3)^(k/3)*4 := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have cycle := (by decide : 4^3 ≡ 1 [MOD 7]).pow (k/3)
  have hpow : 4^k ≡ 4 [MOD 7] := by
    rw [expand]
    simpa only [one_pow, one_mul] using cycle.mul_right 4
  have hdvd : 7 ∣ 4^k+3 :=
    Nat.modEq_zero_iff_dvd.mp ((hpow.add_right 3).trans (by decide))
  have lower := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ k)
  exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) (by omega) h

private theorem minus_three_filter {p k : ℕ} (hp : p.Prime) (e : p+3 = 4^k) :
    k % 6 ≠ 2 ∨ k = 2 := by
  by_contra! contra
  obtain ⟨hmod, hne⟩ := contra
  have expand : 4^k = (4^6)^(k/6)*4^2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have cycle := (by decide : 4^6 ≡ 1 [MOD 13]).pow (k/6)
  have hpow : 4^k ≡ 3 [MOD 13] := by
    rw [expand]
    have h' : (4^6)^(k/6)*4^2 ≡ 4^2 [MOD 13] := by
      simpa only [one_pow, one_mul] using cycle.mul_right (4^2)
    exact h'.trans (by decide)
  have hdvd : 13 ∣ p := by simpa [← e] using Nat.ModEq.dvd' hpow.symm
  have lower := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 3 ≤ k)
  exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) (by omega) hp

theorem main : H1 → H2 → OMA.R_oeis_a107360_R1.H2 := by
  rintro prime_exponent rest p odd ⟨⟨k, form⟩, wagstaff⟩
  have hp := prime_exponent 2 p (by decide) odd wagstaff
  apply rest p hp wagstaff
  rcases form with eq | eq | eq | eq
  · rw [eq] at hp
    have nonzero : k ≠ 0 := by
      rintro rfl
      exact (by decide : ¬ Odd ((2 : ℕ)^0+1)) (eq ▸ odd)
    obtain ⟨s, hs⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) nonzero hp
    exact Or.inl ⟨s, by rw [eq, hs]⟩
  · have hnotone : k ≠ 1 := by
      have := hp.two_le
      rintro rfl
      omega
    have e : 2^k-1 = p := by omega
    have mprime : (2^k-1).Prime := e.symm ▸ hp
    have hk := (Nat.prime_of_pow_sub_one_prime hnotone mprime).2
    exact Or.inr (Or.inl ⟨k, hk, eq⟩)
  · have hk := plus_three_filter (eq ▸ hp)
    exact Or.inr (Or.inr (Or.inl ⟨k, hk, eq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, minus_three_filter hp eq, eq⟩))

end OMA.R_oeis_a107360_R1_H2_R1
