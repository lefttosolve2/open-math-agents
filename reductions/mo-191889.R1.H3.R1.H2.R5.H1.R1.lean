import OMAReductions.R_mo_191889_R1_H3_R1_H2_R5

/-! Projection of the Gaussian descent at prime divisors of the cofactor restricts the cubic factor to one quadratic character. At 17 the two roots of minus one are explicit. This excludes all multiples of 17 for 247 prime squarefree parts between 10,000 and 100,000. Gaussian descent by @wtho704. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R5_H1_R1
def H1 : Prop := ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → (∃ m n : ℤ,m^2+n^2=(b:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣b → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)) → (∃ E : Finset ℕ,E.card=370 ∧ b∉E ∧ (∀ u∈E,10000<u ∧ u≤600000 ∧ (∃ a d : ℕ, a.Prime ∧ d.Prime ∧ a<d ∧ a%8=1 ∧ d%8=1 ∧ u=a*d) ∧ ¬(∃ m n : ℤ,m^2+n^2=(u:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣u → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)))) → (∃ B W : GaussianInt, B.norm=b ∧ W.norm=k ∧
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
    ∀ p : ℕ,p.Prime → 2<p → p∣k →
      ∃ s : ZMod p, s*s= -1 ∧ (B.re:ZMod p)+B.im*s≠0 ∧ IsSquare (2*((B.re:ZMod p)+B.im*s))) → (∃ E : Finset ℕ,E.card=247 ∧ (17∣k → b∉E) ∧ (∀ u∈E,10000<u ∧ u≤100000 ∧ u.Prime ∧ u%16=1 ∧ ∀ v i j : ℕ,17∣v → 0<v → i.Coprime j → i^4+j^4≠u^3*v^2)) → False

def H2 : Prop := ∀ b k x y : ℕ,Odd b → 0<k → x.Coprime y → x^4+y^4=b^3*k^2 → (∃ B W : GaussianInt, B.norm=b ∧ W.norm=k ∧
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
    ∀ p : ℕ,p.Prime → 2<p → p∣k →
      ∃ s : ZMod p, s*s= -1 ∧ (B.re:ZMod p)+B.im*s≠0 ∧ IsSquare (2*((B.re:ZMod p)+B.im*s)))

def H3 : Prop := ∃ E : Finset ℕ,E.card=247 ∧ (∀ u∈E,10000<u ∧ u≤100000 ∧ u.Prime ∧ u%16=1 ∧ ∀ v i j : ℕ,17∣v → 0<v → i.Coprime j → i^4+j^4≠u^3*v^2)

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1_H2_R5.H1 := by
  intro rest projection excluded b k x y lo hi sq bp kl kp tail filt triangle xp xy yp cop eq limit g prev
  have odd : Odd b := Nat.odd_iff.mpr (by have h:=filt.1;omega)
  have pos : 0<k := by omega
  obtain ⟨E,card,rows⟩:=excluded
  have missing : 17∣k → b∉E := by
    intro dvd mem
    exact (rows b mem).2.2.2.2 k x y dvd pos cop eq
  exact rest b k x y lo hi sq bp kl kp tail filt triangle xp xy yp cop eq limit g prev
    (projection _ _ _ _ odd pos cop eq) ⟨E,card,missing,rows⟩
end OMA.R_mo_191889_R1_H3_R1_H2_R5_H1_R1
