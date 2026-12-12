import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1

/-- The unit-scale decision, calculated by Euclidean shifts and valuations. -/
def H1 : Prop := ∀ X Y Z i j r : ℕ,
    let e (k m : ℕ) := (Nat.chineseRemainder' (n:=k) (m:=m) (a:=k-k.gcd m) (b:=0)
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub (Nat.gcd_dvd_left k m) (dvd_refl _)))).val
    let K (x k m : ℕ) := (Nat.nthRoot (k.gcd m) x)^(e k m)
    let D := K X i (j.lcm r)*K Y j (i.lcm r)*K Z r (i.lcm j)
    let C := D.factorization.prod (fun p v => p^(v % (i.lcm (j.lcm r))))
    let mark (x k : ℕ) := ∃ t : ℕ, x=t^k
    0<X → 0<Y → 0<Z → 0 < i → 0 < j → 0 < r → X.Coprime Y → X.Coprime Z → Y.Coprime Z →
    ((∃ a b c : ℕ, a^i=1*X ∧ b^j=1*Y ∧ c^r=1*Z) ↔ (mark X (i.gcd (j.lcm r)) ∧ mark Y (j.gcd (i.lcm r)) ∧ mark Z (r.gcd (i.lcm j))) ∧ C=1)

/-- A primitive point cannot lie on three cubic or quartic marked layers. -/
def H2 : Prop := ∀ X Y Z : ℕ,
    let cell (n : ℕ) := (∃ x : ℕ, n=x^3) ∨ (∃ x : ℕ, n=x^4)
    0<X → 0<Y → X.Coprime Y → X+Y=Z → cell X → cell Y → cell Z → False

/-- Forced prime support of primitive quintic gaps between cubes. -/
def H3 : Prop := ∀ a b c : ℕ, 0<a → 0<b → a.Coprime c → a^3+b^5=c^3 →
    (3∣c-a → 465∣b ∧ 81*155^5∣c-a) ∧
      (¬3∣c-a → ∃ u v h q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
      h.Prime ∧ h∣u ∧ (h=5 ∨ 15∣h-1 ∨ 15∣h+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ h≠q)

/-- Positivity of the scale defect on the remaining marked rays. -/
def H4 : Prop := ∀ X Y Z i j r : ℕ,
    let e (k m : ℕ) := (Nat.chineseRemainder' (n:=k) (m:=m) (a:=k-k.gcd m) (b:=0)
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub (Nat.gcd_dvd_left k m) (dvd_refl _)))).val
    let K (x k m : ℕ) := (Nat.nthRoot (k.gcd m) x)^(e k m)
    let D := K X i (j.lcm r)*K Y j (i.lcm r)*K Z r (i.lcm j)
    let C := D.factorization.prod (fun p v => p^(v % (i.lcm (j.lcm r))))
    let mark (x k : ℕ) := ∃ t : ℕ, x=t^k
    let norm (k : ℕ) := k=4 ∨ (k.Prime ∧ Odd k)
    let cell (x : ℕ) := mark x 3 ∨ mark x 4
    let unit (k : ℕ) := mark Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧ (min k r=3 ∨ min k r=5 ∨ min k r=7))
    let chord (U V k : ℕ) := mark U 3 → mark Z 3 → ¬mark V 4 ∧
      ¬∃ q n : ℕ, q.Prime ∧ Nat.nthRoot k V=q^n
    let gap (U V : ℕ) := ∀ a b c : ℕ, U=a^3 → V=b^5 → Z=c^3 →
      (3∣c-a → 465∣b ∧ 81*155^5∣c-a) ∧
      (¬3∣c-a → ∃ u v h q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
      h.Prime ∧ h∣u ∧ (h=5 ∨ 15∣h-1 ∨ 15∣h+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ h≠q)
    0<X → 0<Y → X.Coprime Y → Z=X+Y → norm i → norm j → norm r → i<j →
    (mark X (i.gcd (j.lcm r)) ∧ mark Y (j.gcd (i.lcm r)) ∧ mark Z (r.gcd (i.lcm j))) → (X=1 → ¬unit j) → (Y=1 → ¬unit i) →
    chord X Y j → chord Y X i → ¬(cell X ∧ cell Y ∧ cell Z) → gap X Y → gap Y X → C≠1

theorem pass_quintic_gaps (quintic : H3) {X Y Z : ℕ} (hx : 0<X) (hy : 0<Y)
    (cop : X.Coprime Z) (sum : X+Y=Z) : ∀ a b c : ℕ, X=a^3 → Y=b^5 → Z=c^3 →
    (3∣c-a → 465∣b ∧ 81*155^5∣c-a) ∧
      (¬3∣c-a → ∃ u v h q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
      h.Prime ∧ h∣u ∧ (h=5 ∨ 15∣h-1 ∨ 15∣h+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ h≠q) := by
  rintro a b c rfl rfl rfl
  apply quintic a b c
  · by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
  · by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hy
  · rwa [Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
  · exact sum

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.H4 := by
  intro algorithm small quintic residual J Z i j r swap
  dsimp only
  intro _ _ _ hx hy co sum ni nj nr ij ix jy rz unitX unitY chordX chordY _
  have step {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (co : X.Coprime Y) (sum : Z=X+Y)
      (ix : i ∣ X.primeFactors.gcd (fun p => X.factorization p))
      (jy : j ∣ Y.primeFactors.gcd (fun p => Y.factorization p))
      (rz : r ∣ Z.primeFactors.gcd (fun p => Z.factorization p)) :
      let mark (x k : ℕ) := ∃ t : ℕ, x=t^k
      let unit (k : ℕ) := mark Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧
        (min k r=3 ∨ min k r=5 ∨ min k r=7))
      let chord (U V k : ℕ) := mark U 3 → mark Z 3 → ¬mark V 4 ∧
        ¬∃ q n : ℕ, q.Prime ∧ Nat.nthRoot k V=q^n
      (X=1 → ¬unit j) → (Y=1 → ¬unit i) → chord X Y j → chord Y X i → False := by
    have hz : 0<Z := sum ▸ add_pos hx hy
    have cx : X.Coprime Z := by simpa [sum] using co
    have cy : Y.Coprime Z := by simpa [sum,add_comm X Y] using co.symm
    obtain ⟨a,ea⟩ := (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.exact_power_iff_dvd_content hx).mpr ix
    obtain ⟨b,eb⟩ := (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.exact_power_iff_dvd_content hy).mpr jy
    obtain ⟨c,ec⟩ := (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.exact_power_iff_dvd_content hz).mpr rz
    have dec := algorithm X Y Z i j r hx hy hz (by have := OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.exponent_bound ni; omega)
      (by have := OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.exponent_bound nj; omega) (by have := OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.exponent_bound nr; omega) co cx cy
    have result := dec.mp ⟨a,b,c,by simpa using ea,by simpa using eb,by simpa using ec⟩
    have rest := residual X Y Z i j r hx hy co sum ni nj nr ij result.1
    have blocked := small X Y Z hx hy co sum.symm
    exact fun X1 Y1 chX chY => rest X1 Y1 chX chY (fun ⟨mx,my,mz⟩ => blocked mx my mz)
      (pass_quintic_gaps quintic hx hy cx sum.symm)
      (pass_quintic_gaps quintic hy hx cy ((add_comm ..).trans sum.symm)) result.2
  exact step hx hy co sum ix jy rz unitX unitY chordX chordY

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1
