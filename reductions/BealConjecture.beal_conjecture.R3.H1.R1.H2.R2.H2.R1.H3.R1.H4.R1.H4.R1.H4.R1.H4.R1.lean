import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Orders at prime-power subindices of two equally marked entries. -/
def H1 : Prop := ∀X Y Z:ℕ,
    let m (U k:ℕ) := ∃a:ℕ,U=a^k
    let ord (U V W:ℕ) := ∀p k:ℕ, p.Prime → 5≤p → m U (p^(k+1)) → m V (p^(k+1)) →
      ∃q:ℕ, q.Prime ∧ q∣W ∧ 2*p^(k+1)∣q-1
    0<X → 0<Y → X.Coprime Y → X+Y=Z →
    (X≠Y → ord X Y Z) ∧ ord X Z Y ∧ ord Y Z X

/-- Both square legs constrain all prime factors of a hypotenuse exponent. -/
def H2 : Prop := ∀X Y Z:ℕ,
    let m (U k:ℕ) := ∃a:ℕ,U=a^k
    let P := (X*Y).primeFactors.erase 2
    0<X → 0<Y → X.Coprime Y → X+Y=Z →
    m X 2 → m Y 2 → ∀n:ℕ, 2≤n → m Z n → ArithmeticFunction.cardFactors n≤P.card ∧
      (if Odd n then 4 else 2)*n≤(∏q∈P,q)+1

/-- The seventh-power quartic sum and three distinct primes on a cubic quintic. -/
def H3 : Prop := ∀X Y Z:ℕ,
    let m (U k:ℕ) := ∃a:ℕ,U=a^k
    let t (W:ℕ) := ∃ p q s:ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣W ∧ q∣W ∧ s∣W ∧
      p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1
    0<X → 0<Y → X.Coprime Y → X+Y=Z →
    ¬(m X 4 ∧ m Y 4 ∧ m Z 7) ∧ (m X 3 → m Y 3 → m Z 5 → t Z) ∧
    (m X 3 → m Y 5 → m Z 3 → t Y) ∧ (m X 5 → m Y 3 → m Z 3 → t X)

def H4 : Prop := ∀ X Y Z i j r : ℕ,
    let m (s k : ℕ) := ∃ t : ℕ, s=t^k
    let ord (U V W:ℕ) := ∀p k:ℕ, p.Prime → 5≤p → m U (p^(k+1)) → m V (p^(k+1)) →
      ∃q:ℕ, q.Prime ∧ q∣W ∧ 2*p^(k+1)∣q-1
    let P := (X*Y).primeFactors.erase 2
    let t (W:ℕ) := ∃ p q s:ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣W ∧ q∣W ∧ s∣W ∧
      p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1
    let norm (k : ℕ) := k=4 ∨ (k.Prime ∧ Odd k)
    let unit (k : ℕ) := m Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧ (min k r=3 ∨ min k r=5 ∨ min k r=7))
    let chord (U V k : ℕ) := m U 3 → m Z 3 → ¬m V 4 ∧ ¬∃ q n : ℕ, q.Prime ∧ Nat.nthRoot k V=q^n
    let cell (U : ℕ) := m U 3 ∨ m U 4
    0<X → 0<Y → X.Coprime Y → X+Y=Z → norm i → norm j → norm r → i<j →
    m X i → m Y j → m Z r → (X=1 → ¬unit j) → (Y=1 → ¬unit i) →
    chord X Y j → chord Y X i → ¬(cell X ∧ cell Y ∧ cell Z) →
    (¬(m X 5 ∧ m Y 5 ∧ m Z 5) ∧ ¬(m X 4 ∧ m Y 4 ∧ m Z 5) ∧
    ¬(m X 4 ∧ m Y 5 ∧ m Z 4) ∧ ¬(m X 5 ∧ m Y 4 ∧ m Z 4) ∧
    (m X 5 → m Y 5 → m Z 2 → ¬5∣Z)) →
    ((m X 3 → m Y 3 → m Z 5 → Z.Coprime 15) ∧
    (m X 3 → m Y 5 → m Z 3 → Y.Coprime 15) ∧
    (m X 5 → m Y 3 → m Z 3 → X.Coprime 15) ∧
    (m X 3 → m Y 3 → ∀ c n : ℕ, 3≤n → Z=c^n → 3*n≤(∏ q∈c.primeFactors, q)+1)) → ((X≠Y → ord X Y Z) ∧ ord X Z Y ∧ ord Y Z X) →
    (m X 2 → m Y 2 → ∀n:ℕ, 2≤n → m Z n → ArithmeticFunction.cardFactors n≤P.card ∧
      (if Odd n then 4 else 2)*n≤(∏q∈P,q)+1) →
    (¬(m X 4 ∧ m Y 4 ∧ m Z 7) ∧ (m X 3 → m Y 3 → m Z 5 → t Z) ∧
    (m X 3 → m Y 5 → m Z 3 → t Y) ∧ (m X 5 → m Y 3 → m Z 3 → t X)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro ord con small residual X Y Z i j r
  dsimp only
  intro hx hy co sum ni nj nr ij mx my mz ux uy cx cy cells fifth cub
  exact residual X Y Z i j r hx hy co sum ni nj nr ij mx my mz ux uy cx cy cells fifth cub
    (ord X Y Z hx hy co sum) (con X Y Z hx hy co sum) (small X Y Z hx hy co sum)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
