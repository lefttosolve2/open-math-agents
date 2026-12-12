import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1
import Mathlib

/-! Two distinct odd primes in an opposite-side index force three distinct
primes of the remaining base, with orders indexed by the two primes and their product. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop := ∀ x z c d r p q : ℕ, 0<x → x<z → z.Coprime x → p.Prime → q.Prime →
    Odd p → p<q → p*q∣d → 0<d → 0<r → x^d+c^r=z^d → 3≤c.primeFactors.card

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀ T∈[a^i,b^j], ∀ x z d p q : ℕ, 0<d → p.Prime → q.Prime → Odd p → p<q → p*q∣d →
      T=x^d → N=z^d → 3≤(N-T).primeFactors.card) →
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

theorem coordinate (bound : H1) {u v : ℕ} (hu : 0<u) (hv : 0<v)
    (co : u.Coprime v) (x z d p q : ℕ) (hd : 0<d) (pp : p.Prime) (qp : q.Prime)
    (od : Odd p) (pq : p<q) (pd : p*q∣d) (xu : u=x^d) (zz : u+v=z^d) :
    3≤(u+v-u).primeFactors.card := by
  have hx : 0<x := by
    by_contra! hz
    simp [Nat.le_zero.mp hz,zero_pow hd.ne'] at xu
    omega
  have xz : x<z := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge d
    omega
  have cop : (u+v).Coprime u := (Nat.coprime_self_add_right.mpr co).symm
  rw [zz,xu,Nat.coprime_pow_left_iff hd,Nat.coprime_pow_right_iff hd] at cop
  have he : x^d+v^1=z^d := by simpa only [pow_one,←xu] using zz
  simpa only [Nat.add_sub_cancel_left] using bound x z v d 1 p q hx xz cop pp qp od pq pd hd (by decide) he

theorem residual_iff (bound : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1.H2 := by
  constructor <;> intro h a b i j r <;> dsimp only <;> intro ha hb hc co
  · refine h a b i j r ha hb hc co ?_
    intro T mem x z d p q hd pp qp od pq pd xu zz
    have ab := (co.pow_left i).pow_right j
    rcases (by simpa using mem : T=a^i ∨ T=b^j) with rfl|rfl
    · exact coordinate bound (Nat.pow_pos ha) (Nat.pow_pos hb) ab x z d p q hd pp qp od pq pd xu zz
    · simpa only [Nat.add_comm (b^j) (a^i)] using coordinate bound (Nat.pow_pos hb) (Nat.pow_pos ha)
        ab.symm x z d p q hd pp qp od pq pd xu ((Nat.add_comm _ _).trans zz)
  · intro _
    exact h a b i j r ha hb hc co

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1.H2 := fun bound => (residual_iff bound).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1
