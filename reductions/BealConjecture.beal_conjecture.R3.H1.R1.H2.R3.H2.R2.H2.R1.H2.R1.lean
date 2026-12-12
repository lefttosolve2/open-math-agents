import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-! One extra copy of the exponent prime in the linear factor recovers
its contribution to the same joint divisor as the off-index primes. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1

def H1 : Prop := ∀ U V C k : ℕ, 0<U → 0<V → U.Coprime V → 0<k → U^3+V^3=C^k →
    (∀ p S T : ℕ, U+V=3*S*(p*T) → p.Prime → 5≤p → p∣k →
      (∀ q∈S.primeFactors, q=3 ∨ q=p ∨ (¬q∣p ∧ p.Coprime (if q%3=1 then q-1 else q+1))) →
      (3*S^2)^(p-1)<4^p*(p*T)^2) ∧ (∀ p a : ℕ, p.Prime → 5≤p → 2≤a → U+V=3*p^a → ¬p∣k)

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀ U V C k ℓ t : ℕ, 0<k → a^i=U^3 → b^j=V^3 → N=C^k → ℓ.Prime → ℓ≠3 → U+V=ℓ^t → (∀ p : ℕ, p.Prime → 5≤p → p∣k →
      ∃ (z : QuadraticAlgebra ℤ (-1) (-1)) (u v : ℕ),
        let T := 2*z.re-z.im
        U+V=u^p ∧ C^(k/p)=u*v ∧ z.norm=(v:ℤ) ∧ (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p ∧
        2*(z^p).re-(z^p).im=(ℓ:ℤ)^t ∧ (T=1 ∨ T= -1) ∧ 4*(v:ℤ)=1+3*z.im^2 ∧
        (ℓ:ℤ)^t ≡ T*(1-(p:ℤ)*v) [ZMOD (v:ℤ)^2]) ∧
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

theorem positive_cubic_root {a i U : ℕ} (ha : 0<a) (eq : a^i=U^3) : 0<U := by
  have pos:=Nat.pow_pos ha (n:=i)
  rw [eq] at pos
  by_contra! hz
  simp [Nat.le_zero.mp hz] at pos

theorem residual_iff (diagonal : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1.H2 := by
  constructor <;> intro h a b i j r <;> dsimp only <;> intro ha hb hc co trace mark
  · refine h a b i j r ha hb hc co trace ?_
    intro U V C k kp au bv eq
    obtain ⟨earlier,uniform⟩ := mark U V C k kp au bv eq
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
    exact ⟨earlier,diagonal U V C k (positive_cubic_root ha au) (positive_cubic_root hb bv) cop kp
      (by simpa only [au,bv] using eq),uniform⟩
  · refine h a b i j r ha hb hc co trace ?_
    intro U V C k kp au bv eq
    obtain ⟨earlier,_,uniform⟩ := mark U V C k kp au bv eq
    exact ⟨earlier,uniform⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1.H2 := fun diagonal => (residual_iff diagonal).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1
