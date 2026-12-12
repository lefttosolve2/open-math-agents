import OMAReductions.R_mo_262380_R1
-- Credit: @billylubanski
namespace OMA.R_mo_262380_R1_H2_R1
open Finset Polynomial
open OMA.MockTheta

private lemma nested {i j : ℕ} (h : i ≤ j) :
    cyclotomic (3^i) (ZMod 3) ∣ cyclotomic (3^j) (ZMod 3) := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj ih =>
    apply ih.trans
    rw [pow_succ]
    by_cases hzero : j=0
    · subst j
      rw [pow_zero, cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 3) (by decide : ¬ 3 ∣ 1)]
      exact dvd_pow_self _ (by decide)
    · rw [cyclotomic_mul_prime_dvd_eq_pow (ZMod 3) (dvd_pow_self 3 hzero)]
      exact dvd_pow_self _ (by decide)

private lemma geometric_unit {v : ℕ} (hv : ¬3 ∣ v) :
    IsUnit (C (Int.castRingHom (ZMod 3) (∑ i ∈ range v, (4:ℤ)^i)) : (ZMod 3)[X]) := by
  have he : (4 : ZMod 3) = 1 := by decide
  have hu : (v : ZMod 3) ≠ 0 := fun h => hv ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hsum : Int.castRingHom (ZMod 3) (∑ i ∈ range v, (4:ℤ)^i) = (v : ZMod 3) := by
    simp [map_sum, he]
  rw [hsum]
  exact (isUnit_iff_ne_zero.mpr hu).map C

/-- One finite characteristic-three nondivisibility test for each power of three. -/
def H1 : Prop := ∀ e : ℕ, let m := 3^e
  ¬ cyclotomic m (ZMod 3) ∣
    (∑ n ∈ range m, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2).map (Int.castRingHom (ZMod 3))

/-- Whole periods transport the integral polynomial modulo the cyclotomic factor. -/
def H2 : Prop := ∀ m v : ℕ, Odd m →
  let Q := fun t : ℕ => ∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2
  cyclotomic m ℤ ∣ Q (v*m) - C (∑ i ∈ range v, (4:ℤ)^i) * Q m

/-- The residual odd orders are not powers of three. -/
def H3 : Prop :=
  ∀ (m k : ℕ), (∀ e : ℕ, m ≠ 3^e) → Odd m → 5 ≤ k → ∀ P G : ℤ[X], P.Monic → Irreducible P →
    G.Monic → 7 ≤ P.natDegree → 7 ≤ G.natDegree → Odd (G.coeff 1) →
    P ∣ X^m-1 → (P.map (Int.castRingHom (ZMod 2)))^2 ∣
      (∑ n ∈ range (min k m), ∏ j ∈ Icc 1 n,(X:(ZMod 2)[X])*(1+X^j)^2) →
    ∀ z : ℂ, IsPrimitiveRoot z m → aeval z P=0 →
    let q (t : ℕ) := ∑ n ∈ range t, ∏ j ∈ Icc 1 n,z*(1+z^j)^2
    (4:ℂ)^(k/m)*(q m+3*q (k%m))=q m →
    (∀ p e : ℕ, p.Prime → p≠3 → m=p^(e+1) → q m≠0) →
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

theorem main : H1 → H2 → H3 → OMA.R_mo_262380_R1.H2 := by
  classical
  intro diag block rest m k hm hk P G hP hi hG dp dg og dvd htwo z hz hzP q hperiod hex eq
  by_cases hpower : ∃ e : ℕ, m = 3^e
  · obtain ⟨e, rfl⟩ := hpower
    let Q := fun t : ℕ => ∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2
    let f := Int.castRingHom (ZMod 3)
    let hom := (aeval z : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    have zero : aeval z (Q k) = 0 := by rw [show Q k=P^2*G from eq]; simp [hzP]
    have hp : 0 < 3^e := by positivity
    have cycz : aeval z (cyclotomic (3^e) ℤ) = 0 := by
      rw [cyclotomic_eq_minpoly hz hp, minpoly.aeval]
    have dz : cyclotomic (3^e) ℤ ∣ Q k := by
      rw [cyclotomic_eq_minpoly hz hp]
      exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp) zero
    obtain ⟨s,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k≠0 by omega) 3 (by decide)
    by_cases hse : s ≤ e
    · have hM : Odd (3^s : ℕ) := (by decide : Odd (3:ℕ)).pow
      have b := block (3^s) v hM
      change cyclotomic (3^s) ℤ ∣ Q (v*3^s) - C _ * Q (3^s) at b
      rw [← Nat.mul_comm (3^s) v, ← he] at b
      have b' := (Polynomial.mapRingHom f).map_dvd b
      have dz' := (Polynomial.mapRingHom f).map_dvd dz
      change (cyclotomic (3^e) ℤ).map f ∣ (Q k).map f at dz'
      change (cyclotomic (3^s) ℤ).map f ∣ (Q k-C _*Q (3^s)).map f at b'
      simp only [f, map_cyclotomic, Polynomial.map_sub, Polynomial.map_mul, map_C] at b' dz'
      have d := (nested hse).trans dz'
      have dd := dvd_sub d b'
      rw [sub_sub_cancel] at dd
      exact diag s ((geometric_unit hv).dvd_mul_left.mp dd)
    · have hdiv : 3^e ∣ k := by
        rw [he]; exact dvd_trans (pow_dvd_pow 3 (by omega)) (dvd_mul_right ..)
      obtain ⟨v', hv'⟩ := hdiv
      have hb := block (3^e) v' hm
      change cyclotomic (3^e) ℤ ∣ Q (v'*3^e) - C _ * Q (3^e) at hb
      rw [← Nat.mul_comm (3^e) v', ← hv'] at hb
      have ev := hom.map_dvd hb
      change aeval z (cyclotomic (3^e) ℤ) ∣ aeval z (Q k - C (∑ i ∈ range v', (4:ℤ)^i) * Q (3^e)) at ev
      rw [cycz,zero_dvd_iff] at ev
      simp only [map_sub, map_mul, aeval_C, zero, zero_sub, neg_eq_zero] at ev
      have vp : 0 < v' := Nat.pos_of_ne_zero (fun h0 => (by omega : k ≠ 0) (by simpa [h0] using hv'))
      have pos : 0 < ∑ i ∈ range v', (4:ℤ)^i :=
        Finset.sum_pos (fun i _ => by positivity) ⟨0, mem_range.mpr vp⟩
      have nz : algebraMap ℤ ℂ (∑ i ∈ range v', (4:ℤ)^i) ≠ 0 := Int.cast_ne_zero.mpr pos.ne'
      have ev0 := (mul_eq_zero.mp ev).resolve_left nz
      have dv : cyclotomic (3^e) ℤ ∣ Q (3^e) := by
        rw [cyclotomic_eq_minpoly hz hp]
        exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp) ev0
      have ds := (Polynomial.mapRingHom f).map_dvd dv
      apply diag e
      change cyclotomic (3^e) (ZMod 3) ∣ (Q (3^e)).map f
      change (cyclotomic (3^e) ℤ).map f ∣ (Q (3^e)).map f at ds
      rwa [map_cyclotomic] at ds
  · exact rest m k (fun e h => hpower ⟨e,h⟩) hm hk P G hP hi hG dp dg og dvd htwo z hz hzP hperiod hex eq
end OMA.R_mo_262380_R1_H2_R1
