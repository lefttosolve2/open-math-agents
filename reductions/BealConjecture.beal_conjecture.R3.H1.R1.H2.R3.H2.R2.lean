import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
import Mathlib

/-! A simultaneous divisor of the cubic linear factor increases the lower
bound for the complementary factor. The bound includes the complete
two-primary and three-primary contribution to the admissible divisor. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2

def H1 : Prop := ∀ U V C k : ℕ, 0<U → 0<V → U.Coprime V → 0<k → U^3+V^3=C^k →
    (∀ p S T : ℕ, U+V=3*S*T → p.Prime → 5≤p → p∣k →
      (∀ q∈S.primeFactors, q=3 ∨ (¬q∣p ∧ p.Coprime (if q%3=1 then q-1 else q+1))) →
      (3*S^2)^(p-1)<4^p*T^2) ∧
    (3≤k → ∀ m n T : ℕ, U+V=3*(2^m*3^n)*T → (3*(2^m*3^n)^2)^2<32*T)

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (∀ U V C k : ℕ, 0<k → a^i=U^3 → b^j=V^3 → N=C^k → (∀ p S T : ℕ, U+V=3*S*T → p.Prime → 5≤p → p∣k →
      (∀ q∈S.primeFactors, q=3 ∨ (¬q∣p ∧ p.Coprime (if q%3=1 then q-1 else q+1))) →
      (3*S^2)^(p-1)<4^p*T^2) ∧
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

theorem cube_root_pos {x i U : ℕ} (xp : 0<x) (cube : x^i=U^3) : 0<U := by
  have pos := Nat.pow_pos xp (n:=i)
  rw [cube] at pos
  by_contra! hz
  simp [Nat.le_zero.mp hz] at pos

theorem residual_iff (height : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := by
  constructor <;> intro h a b i j r <;> dsimp only <;> intro ha hb hc co
  · refine h a b i j r ha hb hc co ?_
    intro U V C k kp au bv eq
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
    exact height U V C k (cube_root_pos ha au) (cube_root_pos hb bv) cop kp
      (by simpa only [au,bv] using eq)
  · intro _
    exact h a b i j r ha hb hc co

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H2 := fun height => (residual_iff height).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2
