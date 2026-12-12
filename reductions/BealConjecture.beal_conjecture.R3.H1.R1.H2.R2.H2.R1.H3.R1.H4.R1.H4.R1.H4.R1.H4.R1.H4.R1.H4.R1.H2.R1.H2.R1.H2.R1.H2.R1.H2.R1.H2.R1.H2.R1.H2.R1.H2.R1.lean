import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For every positive three-coordinate power mark, the prime radical of the
ray satisfies a uniform strict height inequality. -/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ X Y Z i j r : ℕ, 0 < X → 0 < Y → X+Y=Z →
    3 ≤ i → 3 ≤ j → 3 ≤ r → (∃ t : ℕ, t < (X*Y*Z)^2 ∧ t^i ≡ X [MOD X^2] ∧ t^j ≡ Y [MOD Y^2] ∧ t^r ≡ Z [MOD Z^2]) → 7^7 * (∏ p ∈ (X*Y*Z).primeFactors, p)^12 < 3^3 * 4^4 * Z^11

def H2 : Prop := ∀ X Y Z i j r:ℕ,
    let m (s k:ℕ):=∃w : ZMod (s^2), (s : ZMod (s^2)) = w^k
    let M (a b c:ℕ):=∃ t : ℕ, t < (X*Y*Z)^2 ∧ t^a ≡ X [MOD X^2] ∧ t^b ≡ Y [MOD Y^2] ∧ t^c ≡ Z [MOD Z^2]
    let cut (u v:ℕ):=¬(M u u v ∨ M u v u ∨ M v u u)
    let all (f:ℕ→ℕ→ℕ→Prop):=f X Y Z ∧ f X Z Y ∧ f Y Z X
    let ord (U V W:ℕ):=∀p k:ℕ,p.Prime → 5≤p → m U (p^(k+1)) → m V (p^(k+1)) →
      ∃q:ℕ,q.Prime ∧ q∣W ∧ 2*p^(k+1)∣q-1
    let cub (U V W:ℕ):=m U 3 → m V 3 → m W 5 → W.Coprime 15 ∧ (42427811839^5≤W ∧ 26001250^3∣U*V) ∧ Odd W ∧ ((W:ZMod 125)^4=1 ∧ (625^3∣U ∨ 625^3∣V)) ∧ (∀q:ℕ,q.Prime → q∣W → 25∣q^4-1) ∧
      ∃p q s:ℕ,p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣W ∧ q∣W ∧ s∣W ∧ p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1
    let S:=(X*Y).primeFactors.erase 2
    let R:=∏p∈S,p
    let norm (k:ℕ):=k=4 ∨ (k.Prime ∧ Odd k)
    let unit (k:ℕ):=m Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧ (min k r=3 ∨ min k r=5 ∨ min k r=7))
    let chord (U V k:ℕ):=m U 3 → m Z 3 → ¬m V 4 ∧ ¬∃q n:ℕ,q.Prime ∧ Nat.nthRoot k V=q^n
    let cell (U:ℕ):=m U 3 ∨ m U 4
    0<X → 0<Y → X.Coprime Y → X+Y=Z → (∀ d k U V C : ℕ, 1<d → Odd d → Squarefree d → 3≤k → X=U^d → Y=V^d → Z=C^k →
      let L := U+V
      let g := L.gcd d
      (∏ p ∈ L.primeFactors, p)^(k-1) ∣ L ∧ ¬Squarefree L ∧
      ∃ w t : ℕ, L=g^(k-1)*w^k ∧ Z=L*(g*t^k) ∧ C=g*w*t ∧ L.Coprime t) → norm i → norm j → norm r → i<j → M i j r → 7^7 * (∏ p ∈ (X*Y*Z).primeFactors, p)^12 < 3^3 * 4^4 * Z^11 →
    (X=1 → ¬unit j) → (Y=1 → ¬unit i) → chord X Y j → chord Y X i → ¬(cell X ∧ cell Y ∧ cell Z) →
    cut 5 2 → cut 4 5 → cut 4 7 → ¬M 5 5 5 → ¬M 7 7 7 → (M 5 5 2 → ¬5∣Z) → all cub →
    (m X 3 → m Y 3 → ∀ c n:ℕ,3≤n → Z=c^n → 3*n≤(∏q∈c.primeFactors,q)+1) →
    ((X≠Y → ord X Y Z) ∧ ord X Z Y ∧ ord Y Z X) →
    (m X 2 → m Y 2 → ∀n:ℕ,2≤n → m Z n → ArithmeticFunction.cardFactors n≤S.card ∧
      (if Odd n then 4 else 2)*n≤R+1 ∧ (Odd n → n.primeFactors.card≤8 →
        n.divisors.card-1≤S.card ∧ (∏d∈n.divisors.erase 1,(4*d-1))≤R)) → False

theorem norm_three {k : ℕ} (h : k=4 ∨ (k.Prime ∧ Odd k)) : 3 ≤ k := by
  rcases h with rfl|⟨prime,odd⟩
  · decide
  · have hp := prime.two_le
    have ne : k ≠ 2 := fun eq => (by decide : ¬ Odd (2 : ℕ)) (eq ▸ odd)
    omega

theorem residual_iff (rad : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h X Y Z i j r <;> dsimp only <;>
    intro hx hy co sum oddFactors hi hj hr ij joint
  · exact h X Y Z i j r hx hy co sum oddFactors hi hj hr ij joint
      (rad X Y Z i j r hx hy sum (norm_three hi) (norm_three hj) (norm_three hr) joint)
  · intro _
    exact h X Y Z i j r hx hy co sum oddFactors hi hj hr ij joint

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun rad => (residual_iff rad).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
