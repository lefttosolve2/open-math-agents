import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
import Mathlib

/-! Each prime step in the common index forces fresh output support.
For a ramified two-prime output, both bases also obey the same Fermat residues. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1

def H1 : Prop := ∀ U V C d k : ℕ, 0<U → 0<V → U.Coprime V → Odd d → 3≤d → 3≤k →
    U^d+V^d=C^k → (U+V).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card ∧
    (d.Prime → C.primeFactors.card=2 → d∣U+V →
      ∃ q a b : ℕ, q.Prime ∧ d≠q ∧ 0<a ∧ 0<b ∧ C=d^a*q^b ∧ U+V=d^(k*a-1) ∧ 2*d∣q-1 ∧
        U^(d-1) ≡ q^(k*b) [MOD U+V] ∧ V^(d-1) ≡ q^(k*b) [MOD U+V] ∧
        (∀ h : ℕ, h≤k*a-1 → h≤padicValNat d (q-1)+padicValNat d (k*b) →
          U^(d-1) ≡ 1 [MOD d^h] ∧ V^(d-1) ≡ 1 [MOD d^h]) ∧
        ((d∣k*b ∨ d^2∣q-1) → U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]))

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀ U V C d k : ℕ, Odd d → 3≤d → 3≤k → a^i=U^d → b^j=V^d → N=C^k →
    (U+V).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card ∧
    (d.Prime → C.primeFactors.card=2 → d∣U+V →
      ∃ q a b : ℕ, q.Prime ∧ d≠q ∧ 0<a ∧ 0<b ∧ C=d^a*q^b ∧ U+V=d^(k*a-1) ∧ 2*d∣q-1 ∧
        U^(d-1) ≡ q^(k*b) [MOD U+V] ∧ V^(d-1) ≡ q^(k*b) [MOD U+V] ∧
        (∀ h : ℕ, h≤k*a-1 → h≤padicValNat d (q-1)+padicValNat d (k*b) →
          U^(d-1) ≡ 1 [MOD d^h] ∧ V^(d-1) ≡ 1 [MOD d^h]) ∧
        ((d∣k*b ∨ d^2∣q-1) → U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]))) →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem residual_iff (tower : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := by
  constructor <;> intro h a b i j r <;> dsimp only <;> intro ha hb hc co
  · refine h a b i j r ha hb hc co ?_
    intro U V C d k od dg kg au bv eq
    have up : 0<U := by
      have hh := Nat.pow_pos ha (n:=i)
      rw [au] at hh
      by_contra! hz
      simp [Nat.le_zero.mp hz,zero_pow od.pos.ne'] at hh
    have vp : 0<V := by
      have hh := Nat.pow_pos hb (n:=j)
      rw [bv] at hh
      by_contra! hz
      simp [Nat.le_zero.mp hz,zero_pow od.pos.ne'] at hh
    have cp := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff od.pos,Nat.coprime_pow_right_iff od.pos] at cp
    exact tower U V C d k up vp cp od dg kg (by simpa only [←au,←bv] using eq)
  · intro _
    exact h a b i j r ha hb hc co

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := fun tower => (residual_iff tower).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1
