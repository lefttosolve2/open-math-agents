import Research.CubefullBaseDependentExponents
import Research.CubefullPolynomialValues

/-! For exponents dividing a power of the base, a cubefull predecessor
descends all the way to a−1. A cubefull successor descends to the 2-part of
its exponent. These give exact equivalences for the existence of an exponent. -/

open Finset Polynomial
namespace CubeCheck.Density

theorem cube_dvd_away_from_scale {m u p : ℕ} (pos : 0 < m) (up : 0 < u)
    (high : Cubefull (m^3*u)) (hp : p ∈ u.primeFactors) (away : ¬ p ∣ m) : p^3 ∣ u := by
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have lift := high p (Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_right dv _,by positivity⟩)
  exact ((prime.coprime_iff_not_dvd.mpr away).pow_left 3 |>.pow_right 3).dvd_of_dvd_mul_left lift

theorem scaled_predecessor {a m : ℕ} (lo : 1 < a) (mp : 0 < m)
    (full : Cubefull (a^m-1)) : Cubefull (m^3*(a-1)) := by
  have apos : 1 < a^m := one_lt_pow₀ lo mp.ne'
  have az : (1:ℤ)<(a:ℤ)^m := by exact_mod_cast apos
  have absorb : ((a:ℤ)^m-1).natAbs = a^m-1 := by
    rw [← Nat.cast_pow,← Int.natCast_pred_of_pos (by omega : 0 < a^m)]
    rfl
  have base : ((a:ℤ)-1).natAbs = a-1 := by
    rw [← Int.natCast_pred_of_pos (by omega : 0 < a)]; rfl
  have scaled := cubefull_input_of_polynomial_difference ((X:ℤ[X])^m) 1 a
    (by simpa using az.ne') (by simpa [absorb] using full)
  simpa [Polynomial.derivative_X_pow,base] using scaled

theorem scaled_odd_successor {a m : ℕ} (lo : 1 < a) (odd : Odd m)
    (full : Cubefull (a^m+1)) : Cubefull (m^3*(a+1)) := by
  have neg : (-1:ℤ)^m = -1 := odd.neg_one_pow
  have zpos : (0:ℤ)<(a:ℤ)^m := pow_pos (by omega) _
  have deriv : ((m:ℤ)*(-1)^(m-1)).natAbs = m := by rw [Int.natAbs_mul,Int.natAbs_pow]; simp
  have addabs (n : ℕ) : ((n:ℤ)+1).natAbs = n+1 := by rw [← Int.natCast_succ]; rfl
  have powerabs : ((a:ℤ)^m+1).natAbs = a^m+1 := by rw [← Nat.cast_pow]; exact addabs _
  have scaled := cubefull_input_of_polynomial_difference ((X:ℤ[X])^m) (-1) a
    (by simp [neg]; omega) (by simpa [neg,sub_neg_eq_add,powerabs] using full)
  simpa [Polynomial.derivative_X_pow,deriv,sub_neg_eq_add,addabs] using scaled

private theorem remove_scale {m u : ℕ} (mp : 0 < m) (up : 0 < u) (cop : m.Coprime u)
    (full : Cubefull (m^3*u)) : Cubefull u := by
  intro p hp
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact cube_dvd_away_from_scale mp up full hp (fun dm => prime.not_dvd_one (cop ▸ Nat.dvd_gcd dm dv))

theorem predecessor_of_coprime_exponent {a m : ℕ} (lo : 1 < a) (mp : 0 < m)
    (cop : m.Coprime (a-1)) (full : Cubefull (a^m-1)) : Cubefull (a-1) :=
  remove_scale mp (by omega) cop (scaled_predecessor lo mp full)

theorem successor_of_coprime_odd_exponent {a m : ℕ} (lo : 1 < a) (odd : Odd m)
    (cop : m.Coprime (a+1)) (full : Cubefull (a^m+1)) : Cubefull (a+1) :=
  remove_scale odd.pos (by omega) cop (scaled_odd_successor lo odd full)

/-- Allowing every exponent dividing a power of the base adds no new
predecessor examples, even when both the exponent and that power vary. -/
theorem predecessor_divisor_iff {a : ℕ} (ha : 1 < a) (r : ℕ) :
    (∃ m : ℕ, 0 < m ∧ m∣a^r ∧ Cubefull (a^m-1)) ↔ Cubefull (a-1) := by
  constructor
  · rintro ⟨m,mp,dv,full⟩
    have cop : a.Coprime (a-1) := (Nat.coprime_self_sub_right (by omega : 1 ≤ a)).2 (by simp)
    exact predecessor_of_coprime_exponent ha mp (cop.pow_left r |>.of_dvd_left dv) full
  · intro full
    exact ⟨1,by decide,one_dvd _,by simpa using full⟩

/-- Only dyadic exponents need be checked for the successor side. -/
theorem successor_divisor_iff {a : ℕ} (ha : 1 < a) (r : ℕ) :
    (∃ m : ℕ, 0 < m ∧ m∣a^r ∧ Cubefull (a^m+1)) ↔
      ∃ t : ℕ, 2^t ∣ a^r ∧ Cubefull (a^(2^t)+1) := by
  constructor
  · rintro ⟨m,mp,dv,full⟩
    let t := m.factorization 2
    let d := 2^t
    let h := m/d
    have dp : 0 < d := pow_pos (by decide) _
    have fac : d*h=m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have odd : Odd h := by
      have no := Nat.not_dvd_ordCompl Nat.prime_two mp.ne'
      change ¬ 2 ∣ h at no
      exact Nat.odd_iff.mpr (by omega)
    have dh : h∣a^r := (fac ▸ dvd_mul_left h d).trans dv
    have cop : h.Coprime (a^d+1) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
      intro p prime hit
      have da : p ∣ a := prime.dvd_of_dvd_pow (((Nat.dvd_gcd_iff.mp hit).1).trans dh)
      have dd := da.trans (dvd_pow_self a dp.ne')
      exact prime.not_dvd_one ((Nat.dvd_add_iff_right dd).mpr (Nat.dvd_gcd_iff.mp hit).2)
    refine ⟨t,(Nat.ordProj_dvd m 2).trans dv,successor_of_coprime_odd_exponent
      (one_lt_pow₀ ha dp.ne') odd cop ?_⟩
    change Cubefull ((a^d)^h+1)
    rw [←pow_mul,fac]
    exact full
  · rintro ⟨t,dv,full⟩
    exact ⟨2^t,pow_pos (by decide) _,dv,full⟩

/-- Count eligible predecessors through X+1 by the injective shift a↦a−1.
The exponent is allowed to divide any power of the base. -/
theorem predecessor_count (X : ℕ) (S : Finset ℕ)
    (valid : ∀ a ∈ S, 2 ≤ a ∧ a ≤ X+1 ∧ ∃ r m : ℕ, 0 < m ∧ m ∣ a^r ∧ Cubefull (a^m-1)) :
    (S.card : ℝ) ≤ 10*(X:ℝ)^(1/3:ℝ) := by
  classical
  let f (a : ℕ) := a-1
  have into : S.image f ⊆ fullOutside ∅ X := by
    intro n hn
    obtain ⟨a,has,rfl⟩ := mem_image.mp hn
    obtain ⟨lo,hi,r,m,mp,dv,full⟩ := valid a has
    have whole := (predecessor_divisor_iff lo r).mp ⟨m,mp,dv,full⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,fun q hq _ => whole q hq⟩
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb eq
    have al := (valid a ha).1
    have bl := (valid b hb).1
    dsimp [f] at eq
    omega
  have sizes := card_le_card into
  rw [card_image_of_injOn inj] at sizes
  exact (Nat.cast_le.mpr sizes).trans (cubefull_count_real X)

/-- Every cube supplies a distinct base: t³+1 works with exponent one. -/
theorem cube_predecessors (t r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∣ (t^3+1)^r ∧ Cubefull ((t^3+1)^m-1) := by
  refine ⟨1,by decide,one_dvd _,?_⟩
  simpa using cubefull_cube t

end CubeCheck.Density
#print axioms CubeCheck.Density.predecessor_divisor_iff
#print axioms CubeCheck.Density.successor_divisor_iff
#print axioms CubeCheck.Density.predecessor_count
