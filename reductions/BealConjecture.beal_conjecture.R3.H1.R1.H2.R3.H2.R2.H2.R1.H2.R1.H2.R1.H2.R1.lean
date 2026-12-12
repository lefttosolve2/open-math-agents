import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A primitive positive cubic sum that is a perfect power of exponent
at least three has at least three distinct primes in its output base. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ U V C k : ℕ, 0<U → 0<V → U.Coprime V → 3≤k →
    U^3+V^3=C^k → 3≤C.primeFactors.card

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀d k U V C:ℕ, 0<d → 3∣d → 3≤k → a^i=U^d → b^j=V^d → N=C^k → 3≤C.primeFactors.card) →
    (∀ U V C k ℓ t : ℕ, 0<k → a^i=U^3 → b^j=V^3 → N=C^k → ℓ.Prime → ℓ≠3 → U+V=ℓ^t → (∀ p : ℕ, p.Prime → 5≤p → p∣k →
      ∃ (z : QuadraticAlgebra ℤ (-1) (-1)) (u v : ℕ),
        let T := 2*z.re-z.im
        U+V=u^p ∧ C^(k/p)=u*v ∧ z.norm=(v:ℤ) ∧ (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p ∧
        2*(z^p).re-(z^p).im=(ℓ:ℤ)^t ∧ (T=1 ∨ T= -1) ∧ 4*(v:ℤ)=1+3*z.im^2 ∧
        (ℓ:ℤ)^t ≡ T*(1-(p:ℤ)*v) [ZMOD (v:ℤ)^2] ∧ (let F:ℤ := (u:ℤ)^2-T*u+v
        0<F ∧ F<4*v ∧ ∀ D : ℕ, D∣v → (∀ q∈D.primeFactors, q≠p ∧ p.Coprime (q-1)) → (D:ℤ)^p∣F) ∧ (∀ D E : ℕ, v=D*E → (∀ q∈D.primeFactors, q≠p ∧ p.Coprime (q-1)) → D^(p-1)<4*E)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → 5≤p → 5≤q → ¬ p*q∣k) ∧
    (3≤k → ∃ p : ℕ, p.Prime ∧ 5≤p ∧ (k=p ∨ k=2*p))) →
    (∀ U V C k : ℕ, 0<k → a^i=U^3 → b^j=V^3 → N=C^k → (∀ p S T : ℕ, U+V=3*S*T → p.Prime → 5≤p → p∣k →
      (∀ q∈S.primeFactors, q=3 ∨ (¬q∣p ∧ p.Coprime (if q%3=1 then q-1 else q+1))) →
      (3*S^2)^(p-1)<4^p*T^2) ∧
    ((∀ p S T : ℕ, U+V=3*S*(p*T) → p.Prime → 5≤p → p∣k →
      (∀ q∈S.primeFactors, q=3 ∨ q=p ∨ (¬q∣p ∧ p.Coprime (if q%3=1 then q-1 else q+1))) →
      (3*S^2)^(p-1)<4^p*(p*T)^2) ∧ (∀ p a : ℕ, p.Prime → 5≤p → 2≤a → U+V=3*p^a → ¬p∣k)) ∧
    (3≤k → ∀ m n T : ℕ, U+V=3*(2^m*3^n)*T → (3*(2^m*3^n)^2)^2<32*T)) →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem multiple_three_support (cubic : H1) {U V C d k : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (dv : 3∣d) (kg : 3≤k) (eq : U^d+V^d=C^k) :
    3≤C.primeFactors.card := by
  obtain ⟨m,hm⟩ := dv
  apply cubic (U^m) (V^m) C k (Nat.pow_pos up) (Nat.pow_pos vp) ((co.pow_left m).pow_right m) kg
  simpa only [←pow_mul,Nat.mul_comm m 3,←hm] using eq

theorem positive_root {a i U d : ℕ} (ha : 0<a) (dp : 0<d) (eq : a^i=U^d) : 0<U := by
  have pos:=Nat.pow_pos ha (n:=i)
  rw [eq] at pos
  by_contra! hz
  simp [Nat.le_zero.mp hz,zero_pow dp.ne'] at pos

theorem residual_iff (cubic : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h a b i j r <;> dsimp only <;> intro ha hb hc co
  · refine h a b i j r ha hb hc co ?_
    intro d k U V C dp dv kg au bv eq
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff dp,Nat.coprime_pow_right_iff dp] at cop
    exact multiple_three_support cubic (positive_root ha dp au) (positive_root hb dp bv)
      cop dv kg (by simpa only [au,bv] using eq)
  · intro _
    exact h a b i j r ha hb hc co

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := fun cubic => (residual_iff cubic).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
