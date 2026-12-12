import OMAReductions.R_mo_191889_R1_H3_R1

/-! A single Gaussian representation of the squarefree part must have both coordinates quadratic residues at every prime divisor. Checking the possible representations excludes 370 products of two distinct admissible primes between 10,000 and 600,000 for every cofactor. Gaussian descent by @wtho704. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R5
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → (∃ m n : ℤ,m^2+n^2=(b:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣b → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)) → (∃ E : Finset ℕ,E.card=370 ∧ b∉E ∧ (∀ u∈E,10000<u ∧ u≤600000 ∧ (∃ a d : ℕ, a.Prime ∧ d.Prime ∧ a<d ∧ a%8=1 ∧ d%8=1 ∧ u=a*d) ∧ ¬(∃ m n : ℤ,m^2+n^2=(u:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣u → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)))) → False

def H2 : Prop := ∀ b k x y : ℕ,Odd b → 0<k → x.Coprime y → x^4+y^4=b^3*k^2 → (∃ m n : ℤ,m^2+n^2=(b:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣b → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p))

def H3 : Prop := ∃ E : Finset ℕ,E.card=370 ∧ (∀ u∈E,10000<u ∧ u≤600000 ∧ (∃ a d : ℕ, a.Prime ∧ d.Prime ∧ a<d ∧ a%8=1 ∧ d%8=1 ∧ u=a*d) ∧ ¬(∃ m n : ℤ,m^2+n^2=(u:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣u → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)))

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro restricted coordinates eliminated b k x y lo hi sq bp hk kp tail filt triangle xp xy yp cop eq cap
  have odd : Odd b := Nat.odd_iff.mpr (by have h:=filt.1;omega)
  have rep:=coordinates b k x y odd (by omega) cop eq
  obtain ⟨E,card,data⟩:=eliminated
  exact restricted b k x y lo hi sq bp hk kp tail filt triangle xp xy yp cop eq cap rep ⟨E,card,(fun mem=>(data b mem).2.2.2 rep),data⟩
end OMA.R_mo_191889_R1_H3_R1_H2_R5
