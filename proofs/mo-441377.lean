import OMAStatements.S_mo_441377
import Mathlib

/-!
# A division-free Weierstrass calculation

The defining equation is a contraction in the parameter ideal. Taking
the stable coefficient at each degree constructs the solution over
any commutative ring. Differentiate the series identity to recover
the invariant form. For pole order two the residue kernel is exactly
the span of x modulo regular series. Diagonal restriction loses the
information needed for a tensor product of two traces.
-/

namespace OMA.P441377
open OMA.S_mo_441377 PowerSeries
noncomputable section
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)

lemma next {x y : R⟦X⟧} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    {n : ℕ} (h : X^n ∣ x-y) : X^(n+1) ∣ step W x - step W y := by
  let g := C W.a₁*X + C W.a₂*X^2 + (C W.a₃ + C W.a₄*X)*(x+y) +
    C W.a₆*(x^2+x*y+y^2)
  have hg : X ∣ g := by
    rw [X_dvd_iff]
    simp [g,hx,hy]
  have hh : step W x - step W y = (x-y)*g := by
    unfold step numerator g
    ring
  rw [hh,pow_succ]
  exact mul_dvd_mul h hg

def it (n : ℕ) : R⟦X⟧ := (step W)^[n] 0

lemma it_succ (n : ℕ) : it W (n+1) = step W (it W n) := Function.iterate_succ_apply' _ _ _

lemma it_zero (n : ℕ) : constantCoeff (it W n) = 0 := by
  induction n with
  | zero => simp [it]
  | succ n ih => rw [it_succ]; simp [step,ih]

lemma stable (n m k : ℕ) (hm : n ≤ m) (hk : n ≤ k) :
    X^n ∣ it W m - it W k := by
  induction n generalizing m k with
  | zero => simp
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [it_succ,it_succ]
    exact next W (it_zero W m) (it_zero W k) (ih m k (by omega) (by omega))

lemma parameter : ∃! w : R⟦X⟧, constantCoeff w = 0 ∧ step W w = w := by
  let w : R⟦X⟧ := mk (fun n => coeff n (it W (n+1)))
  have cl (n : ℕ) : X^n ∣ w - it W n := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    rw [map_sub,sub_eq_zero]
    unfold w
    rw [coeff_mk]
    have hh := X_pow_dvd_iff.mp (stable W (m+1) (m+1) n le_rfl hm) m (Nat.lt_succ_self _)
    rwa [map_sub,sub_eq_zero] at hh
  have hw : constantCoeff w = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [w,coeff_mk,coeff_zero_eq_constantCoeff_apply,it_zero]
  have fix : step W w = w := by
    ext n
    have q := X_pow_dvd_iff.mp (next W hw (it_zero W n) (cl n)) n (Nat.lt_succ_self _)
    rw [map_sub,sub_eq_zero,← it_succ] at q
    simpa only [w,coeff_mk] using q
  refine ⟨w,⟨hw,fix⟩,?_⟩
  rintro v ⟨hv,hf⟩
  have all (m : ℕ) : X^m ∣ v - w := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [hf,fix] using next W hv hw ih
  ext n
  have hh := X_pow_dvd_iff.mp (all (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub,sub_eq_zero] at hh
end
end OMA.P441377

namespace OMA.P441377
open OMA.S_mo_441377 PowerSeries
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) (w : R⟦X⟧)

lemma expX (he : step W w = w) : numerator W w * w = X^3 := by
  unfold step at he
  linear_combination -he

lemma form (he : step W w = w) : den W w * (w-X*derivative R w) =
    w * (-2+C W.a₁ * X+C W.a₃*w) := by
  have hh := expX W w he
  have hd := congrArg (derivative R) hh
  unfold numerator at hh hd
  simp only [map_sub, map_add, Derivation.leibniz, derivative_pow, derivative_C,
    derivative_X, Derivation.map_one_eq_zero, smul_eq_mul] at hd
  norm_num at hd
  unfold den
  linear_combination 3*hh - X*hd

lemma coeffs (hw : constantCoeff w = 0) (he : step W w = w) :
    constantCoeff (numerator W w) = 1 ∧ coeff 1 (numerator W w) = -W.a₁ ∧
    constantCoeff (den W w) = 1 ∧ coeff 1 (den W w) = -W.a₁ := by
  have hz : coeff 1 w = 0 := by
    have h := congrArg (coeff 1) he
    simpa [step,numerator,coeff_one_mul,hw,coeff_X_pow,eq_comm] using h
  simp [numerator,den,coeff_one_mul,hw,hz,pow_two w,coeff_X_pow,coeff_one]

lemma kernel (v N : R⟦X⟧) (hv : constantCoeff v = 1) (hv1 : coeff 1 v = W.a₁)
    (hN : constantCoeff N = 1) (hN1 : coeff 1 N = -W.a₁) (f : R⟦X⟧) :
    tracePart v 1 f = 0 ↔ ∃ a : R, X^2 ∣ f-C a*N := by
  simp only [tracePart,coeff_one_mul,hv,hv1,mul_one]
  constructor
  · intro h
    refine ⟨constantCoeff f, X_pow_dvd_iff.mpr ?_⟩
    intro m hm
    interval_cases m
    · simp [coeff_zero_eq_constantCoeff_apply,hN]
    · rw [map_sub,coeff_C_mul,hN1]
      linear_combination h
  · rintro ⟨a,h⟩
    have h0 := X_pow_dvd_iff.mp h 0 (by decide)
    have h1 := X_pow_dvd_iff.mp h 1 (by decide)
    simp only [coeff_zero_eq_constantCoeff_apply,map_sub,map_mul,hN,constantCoeff_C,mul_one,
      sub_eq_zero] at h0
    rw [map_sub,coeff_C_mul,hN1] at h1
    rw [h0]
    linear_combination h1

end OMA.P441377

open OMA.P441377 OMA.S_mo_441377 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_441377.main := by
  intro R _ W
  refine ⟨parameter W,?_⟩
  intro w hw he N
  obtain ⟨h0,h1,d0,d1⟩ := coeffs W w hw he
  change constantCoeff N = 1 at h0
  change coeff 1 N = -W.a₁ at h1
  let v := invOfUnit (den W w) 1
  have hv : den W w * v = 1 := mul_invOfUnit _ _ d0
  have hv0 : constantCoeff v = 1 := by
    simpa only [map_mul,d0,one_mul,map_one] using congrArg constantCoeff hv
  have hv1 : coeff 1 v = W.a₁ := by
    have hh := congrArg (coeff 1) hv
    simp [coeff_one_mul,d1,d0,hv0,coeff_one] at hh
    exact (neg_add_eq_zero.mp hh).symm
  have calcT (f : R⟦X⟧) : tracePart v 1 f = coeff 1 f + W.a₁ * constantCoeff f := by
    simp [tracePart,coeff_one_mul,hv0,hv1]
  have hx : tracePart v 1 N = 0 := by rw [calcT,h0,h1,mul_one,neg_add_cancel]
  refine ⟨expX W w he,form W w he,v,hv,hv0,hv1,?_,calcT,
    kernel W v N hv0 hv1 h0 h1,?_,?_,hx,?_⟩
  · intro n f
    rw [tracePart,mul_assoc,coeff_succ_X_mul,tracePart]
  · simp [tracePart,coeff_zero_eq_constantCoeff_apply]
  · simp [tracePart,coeff_zero_eq_constantCoeff_apply,hv0]
  · refine ⟨N,X^2,X,X-C W.a₁ * X^2,?_,?_,?_,?_⟩
    · rw [mul_comm,sub_self]; exact dvd_zero _
    · have hd : X^2 ∣ (1 - C W.a₁ * X) - N := by
        apply X_pow_dvd_iff.mpr
        intro n hn
        interval_cases n
        · simp [coeff_zero_eq_constantCoeff_apply,h0]
        · simp [h1,coeff_one]
      rw [show X * (X - C W.a₁ * X^2) - X^2*N =
        X^2*((1 - C W.a₁ * X)-N) by ring, show 4=2+2 by decide,pow_add]
      exact mul_dvd_mul (dvd_refl _) hd
    · rw [hx,zero_mul]
    · simp [calcT,coeff_C_mul,coeff_X_pow]
