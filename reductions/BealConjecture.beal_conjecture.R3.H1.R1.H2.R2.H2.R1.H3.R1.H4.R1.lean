import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1

theorem invariant_cubic_coprime {X Y : ℕ} (cop : X.Coprime Y) :
    (X^2+X*Y+Y^2).Coprime (X*Y*(X+Y)) := by
  have hX : (X^2+X*Y+Y^2).Coprime X := by
    rw [show X^2+X*Y+Y^2 = Y^2+X*(X+Y) by ring, Nat.coprime_add_mul_left_left]
    exact cop.symm.pow_left 2
  have hY : (X^2+X*Y+Y^2).Coprime Y := by
    rw [show X^2+X*Y+Y^2 = X^2+Y*(X+Y) by ring, Nat.coprime_add_mul_left_left]
    exact cop.pow_left 2
  have hZ : (X^2+X*Y+Y^2).Coprime (X+Y) := by
    rw [show X^2+X*Y+Y^2 = X^2+(X+Y)*Y by ring, Nat.coprime_add_mul_left_left]
    exact ((Nat.coprime_self_add_right).mpr cop).pow_left 2
  exact (hX.mul_right hY).mul_right hZ

theorem invariant_of_integer_fraction {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    (256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2)) =
      256*((X:ℚ)^2+X*Y+Y^2)^3 / ((X:ℚ)*Y*(X+Y))^2 := by
  have hX' : (X:ℚ) ≠ 0 := by positivity
  have hY' : (Y:ℚ) ≠ 0 := by positivity
  have hZ' : (X:ℚ)+Y ≠ 0 := by positivity
  have ht : 1 - (X:ℚ)/(X+Y) = Y/(X+Y) := by field_simp; ring
  rw [ht]
  field_simp
  ring

/-- At every positive primitive point the only cancellation in j is at 2.
In particular the denominator is a square with an explicit positive root. -/
theorem invariant_reduced_fraction {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (cop : X.Coprime Y) :
    let S := X^2 + X*Y + Y^2
    let P := X*Y*(X+Y)
    let g := Nat.gcd 16 P
    let J := (256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))
    J.num.natAbs = (16/g)^2*S^3 ∧ J.den = (P/g)^2 := by
  let S := X^2 + X*Y + Y^2
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  let A := 16/g
  let B := P/g
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left P (by decide)
  have divideA : g ∣ 16 := Nat.gcd_dvd_left _ _
  have divideB : g ∣ P := Nat.gcd_dvd_right _ _
  have mulA : A*g = 16 := Nat.div_mul_cancel divideA
  have mulB : B*g = P := Nat.div_mul_cancel divideB
  have hB : 0 < B := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at mulB
    omega
  have copAB : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have copSB : S.Coprime B := (invariant_cubic_coprime cop).coprime_dvd_right (Nat.div_dvd_of_dvd divideB)
  have hred : (A^2*S^3).Coprime (B^2) := ((copAB.pow_left 2).mul_left (copSB.pow_left 3)).pow_right 2
  have hval : (256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2)) = ((A^2*S^3 : ℕ):ℚ)/(B^2 : ℕ) := by
    rw [invariant_of_integer_fraction hX hY]
    have hS : ((S:ℕ):ℚ) = (X:ℚ)^2+X*Y+Y^2 := by dsimp [S]; push_cast; ring
    have hp : ((P:ℕ):ℚ) = (X:ℚ)*Y*(X+Y) := by dsimp [P]; push_cast; ring
    rw [← hS, ← hp, ← mulB]
    push_cast
    have hquot : (A:ℚ)*(g:ℚ) = 16 := by exact_mod_cast mulA
    have h256 : (256:ℚ) = ((A:ℚ)*(g:ℚ))^2 := by rw [hquot]; norm_num
    rw [h256]
    field_simp
  change ((256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))).num.natAbs = A^2*S^3 ∧
    ((256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))).den = B^2
  rw [hval]
  have hn := Rat.num_div_eq_of_coprime (a := ((A^2*S^3:ℕ):ℤ)) (b := ((B^2:ℕ):ℤ))
    (by positivity) (by exact hred)
  have hd := Rat.den_div_eq_of_coprime (a := ((A^2*S^3:ℕ):ℤ)) (b := ((B^2:ℕ):ℤ))
    (by positivity) (by exact hred)
  simp only [Int.cast_natCast] at hn hd
  exact ⟨by rw [hn]; rfl, Int.ofNat_inj.mp hd⟩

theorem eight_dvd_branch_product {a b c i j r : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hr : 3 ≤ r) (he : a^i+b^j=c^r) : 8 ∣ a^i*b^j*c^r := by
  have divide {n k : ℕ} (hn : Even n) (hk : 3 ≤ k) : 8 ∣ n^k :=
    (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hn) 3).trans (pow_dvd_pow n hk)
  by_cases ha : Even a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (divide ha hi) _) _
  by_cases hb : Even b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (divide hb hj) _) _
  have hc : Even c := by
    by_contra h
    have oddC := (Nat.not_even_iff_odd.mp h).pow (n := r)
    have both := ((Nat.not_even_iff_odd.mp ha).pow (n := i)).add_odd
      ((Nat.not_even_iff_odd.mp hb).pow (n := j))
    exact (Nat.not_even_iff_odd.mpr oddC) (he ▸ both)
  exact dvd_mul_of_dvd_right (divide hc hr) _

/-- The reduced j-invariant determines the cubic coefficients and hence the
unordered pair of inputs across all primitive exponent layers. For Beal
exponents, the power of two canceled in j is detected by numerator parity. -/
theorem invariant_recovers_cubic {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (cop : X.Coprime Y)
    (h8 : 8 ∣ X*Y*(X+Y)) :
    let J := (256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))
    let g := if Even J.num.natAbs then 8 else 16
    Nat.sqrt J.den * g = X*Y*(X+Y) ∧
      Nat.nthRoot 3 (J.num.natAbs / (16/g)^2) = X^2+X*Y+Y^2 := by
  let S := X^2 + X*Y + Y^2
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  let J := (256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left P (by decide)
  have hg16 : g ∣ 16 := Nat.gcd_dvd_left _ _
  have hPg : g ∣ P := Nat.gcd_dvd_right _ _
  have h8g : 8 ∣ g := Nat.dvd_gcd (by decide) h8
  have bound := Nat.le_of_dvd (by decide : 0 < 16) hg16
  have hcase : g = 8 ∨ g = 16 := by omega
  have hodd : ¬ Even S := by
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp h)
      ((by decide : 2 ∣ 8).trans h8) (invariant_cubic_coprime cop)
  obtain ⟨hn,hd⟩ := invariant_reduced_fraction hX hY cop
  change J.num.natAbs = (16/g)^2*S^3 at hn
  change J.den = (P/g)^2 at hd
  have actual : (if Even J.num.natAbs then 8 else 16 : ℕ) = g := by
    rw [hn]
    rcases hcase with hg8 | hg16
    · rw [hg8]
      norm_num
    · rw [hg16]
      simp
      exact (Nat.not_even_iff_odd.mp hodd).pow
  change Nat.sqrt J.den * (if Even J.num.natAbs then 8 else 16) = P ∧ _
  rw [actual, hd, Nat.sqrt_eq', Nat.div_mul_cancel hPg]
  refine ⟨rfl, ?_⟩
  change Nat.nthRoot 3 (J.num.natAbs / (16/g)^2) = S
  rw [hn, Nat.mul_div_cancel_left _ (by rcases hcase with h|h <;> rw [h] <;> decide),
    Nat.nthRoot_pow (by decide : 3 ≠ 0)]

theorem invariant_not_integral {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (cop : X.Coprime Y)
    (hlarge : 16 < X*Y*(X+Y)) : 1 < ((256*(1-((X:ℚ)/(X+Y))+((X:ℚ)/(X+Y))^2)^3/(((X:ℚ)/(X+Y))^2*(1-((X:ℚ)/(X+Y)))^2))).den := by
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  have hg16 : g ≤ 16 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
  have mul : (P/g)*g=P := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb : 1 < P/g := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    change 16 < P at hlarge
    omega
  rw [(invariant_reduced_fraction hX hY cop).2]
  exact one_lt_pow₀ hb (by decide)

/-- Recover both members of an ordered pair from the leading eigenvalue
and the quadratic coefficient. All square roots are integer square roots. -/
theorem ordered_pair_from_spectrum {X Y : ℕ} (h : X ≤ Y) :
    let S := X^2+X*Y+Y^2
    let Z := X+Y
    let D := Nat.sqrt (4*S-3*Z^2)
    (Z-D)/2 = X ∧ (Z+D)/2 = Y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp only
  have eqn : 4*(X^2+X*(X+k)+(X+k)^2) = 3*(X+(X+k))^2+k^2 := by ring
  rw [eqn, Nat.add_sub_cancel_left, Nat.sqrt_eq']
  omega

/-- Two complementary unit-input cuts, according to the output mark or
the smaller odd prime exponent. -/
def H1 : Prop := ∀ b c j r : ℕ, 0<b → 0<c → 3≤j → 3≤r →
    ((∃ z : ℕ, c^r=z^2) ∨ (j.Prime ∧ r.Prime ∧ j≠2 ∧ r≠2 ∧
    (min j r=3 ∨ min j r=5 ∨ min j r=7))) → 1+b^j ≠ c^r

/-- Both positive placements of two cubic marks and a quartic mark. -/
def H2 : Prop := ∀ A B C : ℕ, 0<A → 0<B →
    (A.Coprime C → A^3+B^4 ≠ C^3) ∧ (A.Coprime B → A^3+B^3 ≠ C^4)

/-- A prime-power base raised to any Beal exponent between cube-marked terms. -/
def H3 : Prop := ∀ a b c i j r : ℕ, 0<a → a.Coprime c → 3≤j →
    (∃ x : ℕ, a^i=x^3) → (∃ z : ℕ, c^r=z^3) →
    (∃ q k : ℕ, q.Prime ∧ b=q^k) → a^i+b^j ≠ c^r

/-- The common invariant reconstructs both powered terms from one
positive integral spectral root and the orientation of the conic. -/
def H4 : Prop := ∀ (J : ℚ) (Z i j r : ℕ) (swap : Bool),
    let g := if Even J.num.natAbs then 8 else 16
    let P := Nat.sqrt J.den * g
    let S := Nat.nthRoot 3 (J.num.natAbs / (16/g)^2)
    let D := Nat.sqrt (4*S-3*Z^2)
    let X := if swap then (Z+D)/2 else (Z-D)/2
    let Y := if swap then (Z-D)/2 else (Z+D)/2
    let content (s : ℕ) := s.primeFactors.gcd (fun p => s.factorization p)
    let norm (k : ℕ) := k=4 ∨ (k.Prime ∧ Odd k)
    let mark (s k : ℕ) := ∃ t : ℕ, s=t^k
    let pp (s : ℕ) := ∃ q k : ℕ, q.Prime ∧ s=q^k
    let unit (k : ℕ) := mark Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧
        (min k r=3 ∨ min k r=5 ∨ min k r=7))
    let chord (U V k : ℕ) := mark U 3 → mark Z 3 →
        ¬ mark V 4 ∧ ¬ pp (Nat.nthRoot k V)
    1<J.den → 8 ∣ P → Z^3=S*Z+P → 0<X → 0<Y → X.Coprime Y → Z=X+Y →
    norm i → norm j → norm r → i<j →
    i ∣ content X → j ∣ content Y → r ∣ content Z →
    (X=1 → ¬ unit j) → (Y=1 → ¬ unit i) → chord X Y j → chord Y X i →
    (mark X 3 → mark Y 3 → ¬mark Z 4) → False

theorem exponent_bound {s : ℕ} (h : s=4 ∨ (s.Prime ∧ Odd s)) : 3 ≤ s := by
  rcases h with rfl | ⟨hp,ho⟩
  · decide
  · have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega

private theorem chord_cuts (quartic : H2) (cubic : H3) {a b c i j r : ℕ}
    (ha : 0<a) (hb : 0<b) (hac : a.Coprime c) (hj : 3≤j) (he : a^i+b^j=c^r)
    (xmark : ∃ x : ℕ, a^i=x^3) (zmark : ∃ z : ℕ, c^r=z^3) :
    ¬ (∃ y : ℕ, b^j=y^4) ∧ ¬ (∃ q k : ℕ, q.Prime ∧ b=q^k) := by
  refine ⟨?_, fun hpp => cubic _ _ _ _ _ _ ha hac hj xmark zmark hpp he⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := xmark
  obtain ⟨z,hz⟩ := zmark
  have hc := (hac.pow_left i).pow_right r
  rw [hx,hz,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at hc
  have hx0 := Nat.pow_pos (n:=i) ha
  have hy0 := Nat.pow_pos (n:=j) hb
  rw [hx] at hx0
  rw [hy] at hy0
  exact (quartic x y z (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx0)
    (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hy0)).1 hc (by rwa [hx,hy,hz] at he)

private theorem pair_orientation {X Y : ℕ} :
    let S := X^2+X*Y+Y^2
    let Z := X+Y
    let D := Nat.sqrt (4*S-3*Z^2)
    ∃ swap : Bool, (if swap then (Z+D)/2 else (Z-D)/2)=X ∧
      (if swap then (Z-D)/2 else (Z+D)/2)=Y := by
  rcases le_total X Y with h | h
  · exact ⟨false, ordered_pair_from_spectrum h⟩
  · obtain ⟨l,u⟩ := ordered_pair_from_spectrum h
    dsimp only at l u ⊢
    rw [show Y+X=X+Y by omega, show Y^2+Y*X+X^2=X^2+X*Y+Y^2 by ring] at l u
    exact ⟨true,u,l⟩

private theorem product_large {X Y : ℕ} (hX : 0<X) (hY : 0<Y) (z8 : 8≤X+Y) :
    16<X*Y*(X+Y) := by
  have lower : X+Y≤X*Y+1 := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero hX.ne'
    obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero hY.ne'
    rw [hx,hy]
    simp only [Nat.succ_eq_add_one]
    nlinarith
  exact lt_of_lt_of_le (by decide : 16<7*8) (Nat.mul_le_mul (by omega) z8)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.H4 := by
  intro units quartic cubic residual u v i j r
  dsimp only
  intro hu huv cop ni nj nr hij iu jv rv _ _ _ _ _
  have hi := exponent_bound ni
  have hj := exponent_bound nj
  have hr := exponent_bound nr
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,eqA,eqC,eqn⟩ :=
    (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.primitive_fraction_power_iff hu huv cop (by omega) (by omega) (by omega)).mpr ⟨iu,jv,rv⟩
  let X := a^i
  let Y := b^j
  let Z := X+Y
  let S := X^2+X*Y+Y^2
  let P := X*Y*Z
  let J := 256*(1-(X:ℚ)/(X+Y)+((X:ℚ)/(X+Y))^2)^3 /
    (((X:ℚ)/(X+Y))^2*(1-(X:ℚ)/(X+Y))^2)
  have hX : 0<X := Nat.pow_pos ha
  have hY : 0<Y := Nat.pow_pos hb
  have hZ : Z=c^r := eqn
  have hB : Y=v-u := by dsimp [Y]; omega
  have xy : X.Coprime Y := (hab.pow_left i).pow_right j
  have e8 : 8 ∣ P := by
    change 8 ∣ a^i*b^j*Z
    rw [hZ]
    exact eight_dvd_branch_product hi hj hr eqn
  obtain ⟨recP,recS⟩ := invariant_recovers_cubic hX hY xy e8
  change Nat.sqrt J.den*(if Even J.num.natAbs then 8 else 16)=P at recP
  change Nat.nthRoot 3 (J.num.natAbs/(16/(if Even J.num.natAbs then 8 else 16))^2)=S at recS
  obtain ⟨flip,lo,high⟩ := pair_orientation (X:=X) (Y:=Y)
  have c2 : 2≤c := by
    by_contra! h
    have h1 : c=1 := by omega
    rw [h1,one_pow] at eqn
    change X+Y=1 at eqn
    omega
  have z8 : 8≤Z := by
    rw [hZ]
    exact (Nat.pow_le_pow_left c2 3).trans (Nat.pow_le_pow_right hc hr)
  have lp : 16<P := product_large hX hY z8
  have rem := residual J Z i j r flip
  dsimp only at rem
  rw [recP,recS] at rem
  change (if flip then (Z+Nat.sqrt (4*S-3*Z^2))/2 else (Z-Nat.sqrt (4*S-3*Z^2))/2)=X at lo
  change (if flip then (Z-Nat.sqrt (4*S-3*Z^2))/2 else (Z+Nat.sqrt (4*S-3*Z^2))/2)=Y at high
  rw [lo,high] at rem
  apply rem (invariant_not_integral hX hY xy lp) e8 (by dsimp [S,P,Z]; ring) hX hY xy rfl
    ni nj nr hij (by simpa only [X,eqA] using iu) (by simpa only [hB] using jv)
    (by simpa only [hZ,eqC] using rv)
  · intro h bad
    have eq : 1+b^j=c^r := by change X+Y=c^r at eqn; rwa [h] at eqn
    exact units b c j r hb hc hj hr (by simpa only [hZ] using bad) eq
  · intro h bad
    have eq : 1+a^i=c^r := by change X+Y=c^r at eqn; rw [h,add_comm] at eqn; exact eqn
    exact units a c i r ha hc hi hr (by simpa only [hZ] using bad) eq
  · intro hx hz
    change _ ∧ ¬ (∃ q k : ℕ, q.Prime ∧ Nat.nthRoot j (b^j)=q^k)
    rw [Nat.nthRoot_pow (by omega : j≠0)]
    exact chord_cuts quartic cubic ha hb hac hj eqn hx (by simpa only [hZ] using hz)
  · intro hx hz
    change _ ∧ ¬ (∃ q k : ℕ, q.Prime ∧ Nat.nthRoot i (a^i)=q^k)
    rw [Nat.nthRoot_pow (by omega : i≠0)]
    exact chord_cuts quartic cubic hb ha hbc hi (by simpa only [add_comm] using eqn) hx
      (by simpa only [hZ] using hz)
  · rintro ⟨x,mx⟩ ⟨y,my⟩ ⟨z,mz⟩
    have x' : 0<x := by rw [mx] at hX; by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hX
    have y' : 0<y := by rw [my] at hY; by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hY
    have sum : X+Y=Z := rfl
    rw [mx,my,mz] at sum
    rw [mx,my,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at xy
    exact (quartic x y z x' y').2 xy sum

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1
