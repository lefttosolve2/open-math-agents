import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

/-- The complete positive scale progression on each compatible ray. -/
def H1 : Prop := ∀ X Y Z i j r D : ℕ,
    let e (k m : ℕ) := (Nat.chineseRemainder' (n:=k) (m:=m) (a:=k-k.gcd m) (b:=0)
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub (Nat.gcd_dvd_left k m) (dvd_refl _)))).val
    let K (x k m : ℕ) := (Nat.nthRoot (k.gcd m) x)^(e k m)
    let seed := K X i (j.lcm r)*K Y j (i.lcm r)*K Z r (i.lcm j)
    let C := seed.factorization.prod (fun p v => p^(v % (i.lcm (j.lcm r))))
    let mark (x k : ℕ) := ∃ t : ℕ, x=t^k
    0<X → 0<Y → 0<Z → 0 < i → 0 < j → 0 < r → X.Coprime Y → X.Coprime Z → Y.Coprime Z → 0<D →
    ((∃ a b c : ℕ, a^i=D*X ∧ b^j=D*Y ∧ c^r=D*Z) ↔
    (mark X (i.gcd (j.lcm r)) ∧ mark Y (j.gcd (i.lcm r)) ∧ mark Z (r.gcd (i.lcm j))) ∧
    ∃ s : ℕ, 0<s ∧ D=C*s^(i.lcm (j.lcm r)))

/-- Restrictions on fourth and fifth marked entries at every primitive point. -/
def H2 : Prop := ∀ X Y Z : ℕ,
    let m (s k : ℕ) := ∃ t : ℕ, s=t^k
    0<X → 0<Y → X.Coprime Y → X+Y=Z →
    ¬(m X 5 ∧ m Y 5 ∧ m Z 5) ∧ ¬(m X 4 ∧ m Y 4 ∧ m Z 5) ∧
    ¬(m X 4 ∧ m Y 5 ∧ m Z 4) ∧ ¬(m X 5 ∧ m Y 4 ∧ m Z 4) ∧
    (m X 5 → m Y 5 → m Z 2 → ¬5∣Z)

/-- Cube pairs force a prime-support condition and a bound on every output exponent. -/
def H3 : Prop := ∀ X Y Z : ℕ,
    let m (s k : ℕ) := ∃ t : ℕ, s=t^k
    0<X → 0<Y → X.Coprime Y → X+Y=Z →
    (m X 3 → m Y 3 → m Z 5 → Z.Coprime 15) ∧
    (m X 3 → m Y 5 → m Z 3 → Y.Coprime 15) ∧
    (m X 5 → m Y 3 → m Z 3 → X.Coprime 15) ∧
    (m X 3 → m Y 3 → ∀ c n : ℕ, 3≤n → Z=c^n → 3*n≤(∏ q∈c.primeFactors, q)+1)

/-- Primitive positive marked rays remaining after the fourth, fifth and cubic cuts. -/
def H4 : Prop := ∀ X Y Z i j r : ℕ,
    let m (s k : ℕ) := ∃ t : ℕ, s=t^k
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
    (m X 3 → m Y 3 → ∀ c n : ℕ, 3≤n → Z=c^n → 3*n≤(∏ q∈c.primeFactors, q)+1)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro scale fifth cubic residual X Y Z i j r
  dsimp only
  intro hx hy xy sum ni nj nr ij overlap unitX unitY chordX chordY cells _ _ hC
  have bound {k : ℕ} (hk : k=4 ∨ (k.Prime ∧ Odd k)) : 0<k := by
    rcases hk with rfl|⟨p,_⟩
    · decide
    · exact p.pos
  have hz : 0<Z := sum ▸ add_pos hx hy
  have xz : X.Coprime Z := by simpa [sum] using xy
  have yz : Y.Coprime Z := by simpa [sum,add_comm X Y] using xy.symm
  have audit := scale X Y Z i j r 1 hx hy hz (bound ni) (bound nj) (bound nr) xy xz yz (by decide)
  obtain ⟨a,b,c,ea,eb,ec⟩ := audit.mpr ⟨overlap,1,by decide,by rw [hC,one_pow,mul_one]⟩
  simp only [one_mul] at ea eb ec
  exact residual X Y Z i j r hx hy xy sum.symm ni nj nr ij ⟨a,ea.symm⟩ ⟨b,eb.symm⟩
    ⟨c,ec.symm⟩ unitX unitY chordX chordY cells (fifth X Y Z hx hy xy sum.symm) (cubic X Y Z hx hy xy sum.symm)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
