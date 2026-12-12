import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
import Mathlib

/-! Unramified primitive cubic representations require two additional split primes. If the restriction fails, a supporting prime already
obstructs the proposed ordinary root at its first missing valuation. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3

def H1 : Prop := ∀ U V r : ℕ, 0<U → 0<V → U.Coprime V → 3≤r → ¬3∣U+V → 
    let N := U^3+V^3
    (∃ q∈N.primeFactors, ¬r∣N.factorization q ∧
      (∀ k≤N.factorization q, 0^r ≡ N [MOD q^k]) ∧
      (∀ x:ℕ, ¬x^r ≡ N [MOD q^(N.factorization q+1)]) ∧
      (∀ _hp:Fact q.Prime, ¬∃ z:ℤ_[q], (N:ℤ_[q])=z^r)) ∨ ((U+V).primeFactors.card+2≤N.primeFactors.card ∧
    (∃ s∈N.primeFactors, ∃ q∈N.primeFactors, s≠q ∧ ¬s∣U+V ∧ ¬q∣U+V ∧ 3∣s-1 ∧ 3∣q-1) ∧
    (N.primeFactors.card≤3 → ∃ ℓ t p:ℕ, ℓ.Prime ∧ ℓ≠3 ∧ 0<t ∧ U+V=ℓ^t ∧ p.Prime ∧ 5≤p ∧ (r=p ∨ r=2*p)) ∧
    (∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ (z:QuadraticAlgebra ℤ (-1) (-1)) (u v:ℕ),
    U+V=u^p ∧ N=(u*v)^p ∧ z.norm=(v:ℤ) ∧ 2*(z^p).re-(z^p).im=(u:ℤ)^p ∧
    (let F:ℤ := (u:ℤ)^2-(2*z.re-z.im)*u+v
     (¬p∣v → ∃ (d:ℕ) (w:QuadraticAlgebra ℤ (-1) (-1)), F=(d:ℤ)^p ∧ w^p=u-z ∧ w.norm=(d:ℤ) ∧ 0<w.norm ∧ w.norm<z.norm ∧ (w^p).im= -z.im) ∧
     (p∣v → ∃ d:ℕ, F=(p:ℤ)^(p-1)*(d:ℤ)^p ∧ F.natAbs.factorization p+1=p*v.factorization p))))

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
    (∀ U V:ℕ, a^i=U^3 → b^j=V^3 → ¬3∣U+V → (U+V).primeFactors.card+2≤N.primeFactors.card ∧
    (∃ s∈N.primeFactors, ∃ q∈N.primeFactors, s≠q ∧ ¬s∣U+V ∧ ¬q∣U+V ∧ 3∣s-1 ∧ 3∣q-1) ∧
    (N.primeFactors.card≤3 → ∃ ℓ t p:ℕ, ℓ.Prime ∧ ℓ≠3 ∧ 0<t ∧ U+V=ℓ^t ∧ p.Prime ∧ 5≤p ∧ (r=p ∨ r=2*p)) ∧
    (∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ (z:QuadraticAlgebra ℤ (-1) (-1)) (u v:ℕ),
    U+V=u^p ∧ N=(u*v)^p ∧ z.norm=(v:ℤ) ∧ 2*(z^p).re-(z^p).im=(u:ℤ)^p ∧
    (let F:ℤ := (u:ℤ)^2-(2*z.re-z.im)*u+v
     (¬p∣v → ∃ (d:ℕ) (w:QuadraticAlgebra ℤ (-1) (-1)), F=(d:ℤ)^p ∧ w^p=u-z ∧ w.norm=(d:ℤ) ∧ 0<w.norm ∧ w.norm<z.norm ∧ (w^p).im= -z.im) ∧
     (p∣v → ∃ d:ℕ, F=(p:ℤ)^(p-1)*(d:ℤ)^p ∧ F.natAbs.factorization p+1=p*v.factorization p)))) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

private theorem cube_pos {x i U : ℕ} (xp : 0<x) (cube : x^i=U^3) : 0<U := by
  have pos := Nat.pow_pos xp (n:=i)
  rw [cube] at pos
  by_contra! hz
  simp [Nat.le_zero.mp hz] at pos

theorem residual_iff (signature : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := by
  classical
  constructor
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small
    by_contra absent
    apply absent
    refine residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small ?_
    intro U V au bv ram
    have rg : 3≤r := by
      rcases hr with h|⟨prime,m,hm⟩
      · omega
      · have := prime.two_le
        omega
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
    have sig := signature U V r (cube_pos ha au) (cube_pos hb bv) cop rg ram
    dsimp only at sig
    rw [←au,←bv] at sig
    rcases sig with ⟨q,hit,bad,_⟩|ok
    · have high : 7<q := by by_contra! lo; exact bad (small q hit lo)
      exact (absent ⟨q,hit,high,bad⟩).elim
    · exact ok
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small _
    exact residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := fun signature => (residual_iff signature).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3
