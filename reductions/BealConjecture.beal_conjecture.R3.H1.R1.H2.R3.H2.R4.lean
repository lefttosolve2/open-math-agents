import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
import Mathlib

/-! The normalized integer root has a least distinguishing precision at
each prime. The same precisions decide whether an arbitrary prescribed
family of exact local roots equals the integer at every selected prime. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R4

def H1 : Prop := ∀ N r:ℕ, 0<N → 0<r →
    let c := Nat.nthRoot r N
    (∃ q∈N.primeFactors, ¬r∣N.factorization q ∧
       (∀ k≤N.factorization q, 0^r ≡ N [MOD q^k]) ∧
       (∀ a:ℕ, ¬a^r ≡ N [MOD q^(N.factorization q+1)]) ∧
       (∀ _hp:Fact q.Prime, ¬∃ z:ℤ_[q], (N:ℤ_[q])=z^r)) ∨
    (0<c ∧ c^r=N ∧ (let D := fun q:ℕ => if r.Coprime (q-1) ∧ (q≠2 ∨ Odd r) then 0 else N.factorization q/r+(if q=2 ∧ Even r then 2 else 1)
    (∀ q:ℕ, ∀ _hq:Fact q.Prime, ∀ k:ℕ, D q≤k ↔ ∀ z:ℤ_[q], z^r=(N:ℤ_[q]) → PadicInt.toZModPow k z=(c:ZMod (q^k)) → z=(c:ℤ_[q])) ∧
    (letI (t:Nat.Primes) : Fact t.val.Prime := ⟨t.property⟩
     ∀ (S:Set Nat.Primes) (k:Nat.Primes → ℕ), (∀ q∈S, D q.val≤k q) ↔
       ∀ z:(q:Nat.Primes) → ℤ_[q.val], (∀ q∈S, (z q)^r=(N:ℤ_[q.val])) →
       (∀ q∈S, PadicInt.toZModPow (k q) (z q)=(c:ZMod (q.val^k q))) →
       ∀ q∈S, z q=(c:ℤ_[q.val]))))

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    (let D := fun q:ℕ => if r.Coprime (q-1) ∧ (q≠2 ∨ Odd r) then 0 else N.factorization q/r+(if q=2 ∧ Even r then 2 else 1)
    (∀ q:ℕ, ∀ _hq:Fact q.Prime, ∀ k:ℕ, D q≤k ↔ ∀ z:ℤ_[q], z^r=(N:ℤ_[q]) → PadicInt.toZModPow k z=(c:ZMod (q^k)) → z=(c:ℤ_[q])) ∧
    (letI (t:Nat.Primes) : Fact t.val.Prime := ⟨t.property⟩
     ∀ (S:Set Nat.Primes) (k:Nat.Primes → ℕ), (∀ q∈S, D q.val≤k q) ↔
       ∀ z:(q:Nat.Primes) → ℤ_[q.val], (∀ q∈S, (z q)^r=(N:ℤ_[q.val])) →
       (∀ q∈S, PadicInt.toZModPow (k q) (z q)=(c:ZMod (q.val^k q))) →
       ∀ q∈S, z q=(c:ℤ_[q.val]))) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem residual_iff (sharp : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := by
  classical
  constructor
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small
    have pos : 0<a^i+b^j := by positivity
    have rp : 0<r := by
      rcases hr with e|⟨prime,_⟩
      · omega
      · exact prime.pos
    rcases sharp (a^i+b^j) r pos rp with ⟨q,hit,bad,_⟩|⟨_,_,branch⟩
    · exact ⟨q,hit,by by_contra! low; exact bad (small q hit low),bad⟩
    · exact residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small branch
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small _
    exact residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := fun sharp => (residual_iff sharp).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R4
