import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace BealLayers.LocalGlobal

/-- Any representative of a root modulo N times a multiple of its radical
recovers the actual natural root by one gcd. -/
theorem gcd_recovers_support_root {N m r t : ℕ} (hN : 0 < N)
    (support : ∀ p ∈ N.primeFactors, p ∣ m) (cong : t^r ≡ N [MOD N*m]) :
    (t.gcd N)^r = N := by
  obtain ⟨u, hu⟩ : N ∣ t^r := (cong.dvd_iff (dvd_mul_right N m)).mpr dvd_rfl
  have uu : u ≡ 1 [MOD m] := Nat.ModEq.mul_left_cancel' hN.ne'
    (by simpa only [mul_one, ←hu] using cong)
  have co : N.Coprime u := Nat.coprime_of_dvd' fun p hp pn pu =>
    (uu.dvd_iff (support p (Nat.mem_primeFactors.mpr ⟨hp,pn,hN.ne'⟩))).mp pu
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) hu.symm
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((Nat.mul_comm u N).trans hu.symm)
  cases r with
  | zero => simpa only [pow_zero] using ha.symm
  | succ k =>
    have product : t = a*b := (Nat.pow_left_inj (Nat.succ_ne_zero k)).mp
      (by rw [hu, ha, hb, mul_pow])
    rw [ha,hb,Nat.coprime_pow_left_iff (Nat.succ_pos _),Nat.coprime_pow_right_iff (Nat.succ_pos _)] at co
    have small : (a*b).gcd (a^(k+1)) = a := by
      rw [pow_succ', Nat.gcd_mul_left, (co.symm.pow_right k).gcd_eq_one, Nat.mul_one]
    rw [product,ha,small]

theorem gcd_recovers_square_root {N r t : ℕ} (hN : 0 < N) (cong : t^r ≡ N [MOD N^2]) :
    (t.gcd N)^r = N :=
  gcd_recovers_support_root hN (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
    (by simpa only [pow_two] using cong)

/-- One representative determines all three integer power roots of a marked
ray. The three recovery computations take gcds with different coordinates. -/
theorem gcd_recovers_joint_ray {X Y Z i j r t : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (tx : t^i ≡ X [MOD X^2]) (ty : t^j ≡ Y [MOD Y^2])
    (tz : t^r ≡ Z [MOD Z^2]) :
    (t.gcd X)^i = X ∧ (t.gcd Y)^j = Y ∧ (t.gcd Z)^r = Z :=
  ⟨gcd_recovers_square_root hx tx, gcd_recovers_square_root hy ty,
    gcd_recovers_square_root (sum ▸ add_pos hx hy) tz⟩

end BealLayers.LocalGlobal

/-! A uniform radical bound for a positive power-marked additive ray. -/

namespace BealLayers.ConicRadical

open UniqueFactorizationMonoid

/-- The sharp weighted product bound along the line x+y=Z. -/
theorem weighted_chord (x y : ℕ) :
    7^7 * (x^3 * y^4) ≤ 3^3 * 4^4 * (x+y)^7 := by
  have weighted (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      7^7 * (a^3*b^4) ≤ 3^3*4^4*(a+b)^7 := by
    have identity : 3^3*4^4*(a+b)^7 - 7^7*(a^3*b^4) =
        (4*a-3*b)^2 * (432*a^5 + 3672*a^4*b + 14337*a^3*b^2 +
          34560*a^2*b^3 + 7424*a*b^4 + 768*b^5) := by ring
    apply sub_nonneg.mp
    rw [identity]
    positivity
  exact_mod_cast weighted (x:ℤ) (y:ℤ) (by positivity) (by positivity)

private theorem base_bound {a k l : ℕ} (positive : 0 < a) (exp : 12 ≤ k*l) :
    a^12 ≤ (a^k)^l := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right positive exp

/-- Every positive power-marked additive ray with all three exponents at
least three satisfies the same radical bound, including unit inputs. -/
theorem marked_ray_radical_bound {X Y Z A B C i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (ax : X=A^i) (by_ : Y=B^j) (cz : Z=C^r) :
    7^7 * (radical (X*Y*Z))^12 ≤ 3^3 * 4^4 * Z^11 := by
  have hz : 0 < Z := sum ▸ add_pos hx hy
  have base_pos {a n v : ℕ} (hv : 0 < v) (h : v=a^n) (hn : n ≠ 0) : 0 < a := by
    by_contra! bad
    rw [h,Nat.eq_zero_of_le_zero bad,zero_pow hn] at hv
    omega
  have ap := base_pos hx ax (by omega)
  have bp := base_pos hy by_ (by omega)
  have cp := base_pos hz cz (by omega)
  have prod : radical (X*Y*Z) ∣ A*B*C := by
    apply dvd_trans radical_mul_dvd
    apply Nat.mul_dvd_mul
    · apply dvd_trans radical_mul_dvd
      apply Nat.mul_dvd_mul
      · rw [ax,radical_pow A (by omega : i ≠ 0)]
        exact radical_dvd_self
      · rw [by_,radical_pow B (by omega : j ≠ 0)]
        exact radical_dvd_self
    · rw [cz,radical_pow C (by omega : r ≠ 0)]
      exact radical_dvd_self
  have rad := Nat.pow_le_pow_left (Nat.le_of_dvd (mul_pos (mul_pos ap bp) cp) prod) 12
  rw [mul_pow,mul_pow] at rad
  have box {u v w : ℕ} (hu : 12 ≤ i*u) (hv : 12 ≤ j*v) (hw : 12 ≤ r*w) :
      radical (X*Y*Z)^12 ≤ X^u*Y^v*Z^w := by
    rw [ax,by_,cz] at rad ⊢
    exact rad.trans (Nat.mul_le_mul (Nat.mul_le_mul (base_bound ap hu) (base_bound bp hv))
      (base_bound cp hw))
  have finish {U V : ℕ} (add : U+V=Z)
      (bound : radical (X*Y*Z)^12 ≤ U^3*V^4*Z^4) :
      7^7 * radical (X*Y*Z)^12 ≤ 3^3*4^4*Z^11 := by
    calc
      _ ≤ 7^7*(U^3*V^4*Z^4) := Nat.mul_le_mul_left _ bound
      _ = (7^7*(U^3*V^4))*Z^4 := by ring
      _ ≤ (3^3*4^4*(U+V)^7)*Z^4 := Nat.mul_le_mul_right _ (weighted_chord U V)
      _ = _ := by rw [add];ring
  by_cases fi : 4 ≤ i
  · exact finish sum (box (u:=3) (v:=4) (w:=4) (by omega) (by omega) (by omega))
  by_cases fj : 4 ≤ j
  · apply finish ((Nat.add_comm Y X).trans sum)
    simpa only [Nat.mul_comm (Y^3) (X^4)] using
      box (u:=4) (v:=3) (w:=4) (by omega) (by omega) (by omega)
  by_cases fr : 4 ≤ r
  · apply finish sum
    calc
      radical (X*Y*Z)^12 ≤ X^4*Y^4*Z^3 := box (by omega) (by omega) (by omega)
      _ = (X^3*Y^4*Z^3)*X := by ring
      _ ≤ (X^3*Y^4*Z^3)*Z := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · have ei : i=3 := by omega
    have ej : j=3 := by omega
    have er : r=3 := by omega
    subst i
    subst j
    subst r
    exact (fermatLastTheoremThree A B C ap.ne' bp.ne' cp.ne'
      (by simpa only [ax,by_,cz] using sum)).elim

/-- Equality in the radical bound is impossible already at the prime seven:
the order of its left side is 7 or 19, while that of the right side is
divisible by 11. -/
theorem marked_ray_radical_strict {X Y Z A B C i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (ax : X=A^i) (by_ : Y=B^j) (cz : Z=C^r) :
    7^7 * (radical (X*Y*Z))^12 < 3^3 * 4^4 * Z^11 := by
  apply lt_of_le_of_ne (marked_ray_radical_bound hx hy sum hi hj hr ax by_ cz)
  intro equal
  have hz : 0 < Z := sum ▸ add_pos hx hy
  have cap : (radical (X*Y*Z)).factorization 7 ≤ 1 :=
    squarefree_radical.natFactorization_le_one _
  have ord (x y : ℕ) (xb : x ≤ 1) : 7+12*x ≠ 11*y := by omega
  apply ord _ (Z.factorization 7) cap
  calc
    _ = (7^7 * (radical (X*Y*Z))^12).factorization 7 := by
      simp only [Nat.factorization_mul (show (7:ℕ)^7 ≠ 0 by decide)
        (pow_ne_zero _ (radical_ne_zero (a:=X*Y*Z))), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (by decide : Nat.Prime 7).factorization_self, mul_one]
    _ = (3^3*4^4*Z^11).factorization 7 := congrArg (fun n : ℕ => n.factorization 7) equal
    _ = _ := by
      rw [Nat.factorization_mul (show (3:ℕ)^3*4^4 ≠ 0 by decide) (pow_ne_zero _ hz.ne'),
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7∣3^3*4^4)]
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,zero_add]

end BealLayers.ConicRadical

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y Z i j r hx hy sum hi hj hr mark
  obtain ⟨t,_,tx,ty,tz⟩ := mark
  obtain ⟨x,y,z⟩ := BealLayers.LocalGlobal.gcd_recovers_joint_ray hx hy sum tx ty tz
  simpa only [Nat.radical_eq_prod_primeFactors] using
    BealLayers.ConicRadical.marked_ray_radical_strict hx hy sum hi hj hr x.symm y.symm z.symm
