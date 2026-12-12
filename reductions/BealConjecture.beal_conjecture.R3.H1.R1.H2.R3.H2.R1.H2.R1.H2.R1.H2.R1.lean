import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For a primitive cubic whose linear factor is a multiple of nine
and a pure power of three, the reduced cubic cofactor cannot be a square. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := (∀ U V t W : ℕ, 0<U → 0<V → U.Coprime V → 2≤t → U+V=3^t →
    U^3+V^3≠3*(U+V)*W^2) ∧ (∀ U V C d k : ℕ, 0<U → 0<V → U.Coprime V → d.Prime →
    Odd d → 8∣U+V → ¬d∣U+V → Even k → U^d+V^d=C^k → d ≡ 1 [MOD 8])

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀ U V t W : ℕ, a^i=U^3 → b^j=V^3 → 2≤t → U+V=3^t → N≠3*(U+V)*W^2) →
    (∀ T∈[a^i,b^j], ∀ x z d p q : ℕ, 0<d → p.Prime → q.Prime → Odd p → p<q → p*q∣d →
      T=x^d → N=z^d → 3≤(N-T).primeFactors.card) →
    (∀ U V C d k : ℕ, Odd d → 3≤d → 3≤k → a^i=U^d → b^j=V^d → N=C^k →
    (U+V).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card ∧ (d.Prime → 8∣U+V → ¬d∣U+V → Even k → d ≡ 1 [MOD 8]) ∧
    (d.Prime → C.primeFactors.card=2 → d∣U+V →
      ∃ q a b : ℕ, q.Prime ∧ d≠q ∧ 0<a ∧ 0<b ∧ C=d^a*q^b ∧ U+V=d^(k*a-1) ∧ 2*d∣q-1 ∧ (d=3 → Odd k ∧ Odd b) ∧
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

theorem odd_exponents (obstruction : H1) {U V C k a q b : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (kg : 3≤k) (ap : 0<a) (eq : U^3+V^3=C^k)
    (fac : C=3^a*q^b) (lf : U+V=3^(k*a-1)) : Odd k ∧ Odd b := by
  apply Nat.odd_mul.mp
  by_contra no
  obtain ⟨n,hn⟩ := Nat.not_odd_iff_even.mp no
  have ka : 3≤k*a := kg.trans (by simpa using Nat.mul_le_mul_left k ap)
  have line : 3*(U+V)=3^(k*a) := by
    rw [lf,←pow_succ',Nat.sub_add_cancel (by omega : 1≤k*a)]
  apply obstruction.1 U V (k*a-1) (q^n) up vp co (by omega) lf
  rw [eq,fac,mul_pow,←pow_mul,←pow_mul,line,mul_comm a k,mul_comm b k,hn,pow_add,pow_two]

theorem residual_iff (obstruction : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h x y i j r <;> dsimp only <;> intro hx hy hc co
  · intro mixed mark
    refine h x y i j r hx hy hc co ?_ mixed ?_
    · intro U V t W xu yv tg lf
      have uv := (co.pow_left i).pow_right j
      rw [xu,yv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at uv
      simpa only [xu,yv] using obstruction.1 U V t W
        (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.positive_root hx (by decide) xu) (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.positive_root hy (by decide) yv) uv tg lf
    · intro U V C d k od dg kg xu yv eq
      obtain ⟨count,ram⟩ := mark U V C d k od dg kg xu yv eq
      have uv := (co.pow_left i).pow_right j
      rw [xu,yv,Nat.coprime_pow_left_iff od.pos,Nat.coprime_pow_right_iff od.pos] at uv
      have up := OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.positive_root hx od.pos xu
      have vp := OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.positive_root hy od.pos yv
      have sum : U^d+V^d=C^k := by simpa only [xu,yv] using eq
      refine ⟨count,fun dp dy nd even => obstruction.2 U V C d k up vp uv dp od dy nd even sum,?_⟩
      intro dp card dl
      obtain ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,tail⟩ := ram dp card dl
      refine ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,?_,tail⟩
      rintro rfl
      exact odd_exponents obstruction up vp uv kg ap sum fac lf
  · intro _ mixed mark
    refine h x y i j r hx hy hc co mixed ?_
    intro U V C d k od dg kg xu yv eq
    obtain ⟨count,_,ram⟩ := mark U V C d k od dg kg xu yv eq
    refine ⟨count,?_⟩
    intro dp card dl
    obtain ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,_,tail⟩ := ram dp card dl
    exact ⟨q,a,b,qp,dq,ap,bp,fac,lf,qm,tail⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := fun obstruction => (residual_iff obstruction).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
