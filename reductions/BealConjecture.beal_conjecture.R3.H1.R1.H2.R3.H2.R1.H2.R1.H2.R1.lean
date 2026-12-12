import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-! Either ramified coordinate selects exactly one exponent class.
The class determines a unique natural exponent under the height cutoff. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ U V C d k q a b : ℕ, 0<U → 0<V → U.Coprime V → Odd d → 3≤d → 3≤k →
    U^d+V^d=C^k → d.Prime → C.primeFactors.card=2 → d∣U+V →
    q.Prime → d≠q → 0<b → C=d^a*q^b → let s := padicValNat d (q-1)
    let H := (d-1)*a
    let M := d^((k*a-1)-(s+padicValNat d k))
    let F (T : ℕ) := T^(d-1)
    s*b<H ∧ (¬d∣k → ¬d^2∣q-1 → H ≤ s*M) ∧ ∀ T∈[U,V],
      (F T-1)/d ≡ k*b*((q-1)/d) [MOD d] ∧
      (¬d∣k → ¬d^2∣q-1 → ∀ j : ℕ, (F T-1)/d ≡ k*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) ∧
      ∀ j : ℕ, (q^(k*j) ≡ F T [MOD U+V] ↔ j ≡ b [MOD M]) ∧
        (H ≤ s*M → s*j<H → (q^(k*j) ≡ F T [MOD U+V] ↔ j=b))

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
        ((d∣k*b ∨ d^2∣q-1) → U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) ∧ (let s := padicValNat d (q-1)
    let H := (d-1)*a
    let M := d^((k*a-1)-(s+padicValNat d k))
    let F (T : ℕ) := T^(d-1)
    s*b<H ∧ (¬d∣k → ¬d^2∣q-1 → H ≤ s*M) ∧ ∀ T∈[U,V],
      (F T-1)/d ≡ k*b*((q-1)/d) [MOD d] ∧
      (¬d∣k → ¬d^2∣q-1 → ∀ j : ℕ, (F T-1)/d ≡ k*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) ∧
      ∀ j : ℕ, (q^(k*j) ≡ F T [MOD U+V] ↔ j ≡ b [MOD M]) ∧
        (H ≤ s*M → s*j<H → (q^(k*j) ≡ F T [MOD U+V] ↔ j=b))))) →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem positive_root {u x i d : ℕ} (hu : 0<u) (hd : 0<d) (eq : u^i=x^d) : 0<x := by
  have h := Nat.pow_pos hu (n:=i)
  rw [eq] at h
  by_contra! hz
  simp [Nat.le_zero.mp hz,zero_pow hd.ne'] at h

theorem residual_iff (recover : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1.H2 := by
  constructor <;> intro h x y i j r <;> dsimp only <;> intro hx hy hc co mixed mark
  · refine h x y i j r hx hy hc co mixed ?_
    intro U V C d k od dg kg xu yv eq
    obtain ⟨count,ram⟩ := mark U V C d k od dg kg xu yv eq
    refine ⟨count,?_⟩
    intro dp card dl
    obtain ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,ru,rv,prec,wie⟩ := ram dp card dl
    have uv := (co.pow_left i).pow_right j
    rw [xu,yv,Nat.coprime_pow_left_iff od.pos,Nat.coprime_pow_right_iff od.pos] at uv
    exact ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,ru,rv,prec,wie,
      recover U V C d k q a b (positive_root hx od.pos xu) (positive_root hy od.pos yv)
        uv od dg kg (by simpa only [←xu,←yv] using eq) dp card dl qp dq bp fac⟩
  · refine h x y i j r hx hy hc co mixed ?_
    intro U V C d k od dg kg xu yv eq
    obtain ⟨count,ram⟩ := mark U V C d k od dg kg xu yv eq
    refine ⟨count,?_⟩
    intro dp card dl
    obtain ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,ru,rv,prec,wie,_⟩ := ram dp card dl
    exact ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,ru,rv,prec,wie⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1.H2 := fun recover => (residual_iff recover).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1
