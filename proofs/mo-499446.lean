import OMAStatements.S_mo_499446
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of mo-499446

Over `R = ZMod (p ^ k)` with `p` prime and `k ≥ 2`:
1. We first show `imageResultant f X = f` for any polynomial `f : R[X]` over a nontrivial
   commutative ring `R`.
2. For the first part, take `f = X ^ 2 - C (p : R)`, `g = X`, and `T = X`. Since `2 ≤ k`,
   `p` is not a square modulo `p ^ k` (a lift `n` with `n ^ 2 ≡ p [MOD p ^ k]` satisfies
   `p ∣ n`, hence `p ^ 2 ∣ p`, impossible). Thus `f` has no roots in `R`, so `T = X`
   vacuously vanishes on `g` applied to the roots of `f`, while `imageResultant f X = f`
   is monic of degree `2` and cannot divide `X`.
3. For the second part, take `f = X` and `g = X`. Then `imageResultant X X = X`, and any
   polynomial `T` vanishing at `g(0) = 0` is divisible by `X`.
-/

namespace OMA.S_mo_499446

open Polynomial
open scoped Polynomial

private lemma imageResultant_X {R : Type*} [CommRing R] [Nontrivial R] (f : R[X]) :
    imageResultant f X = f := by
  unfold imageResultant
  let F : R[X][X] := f.map C
  have hlin : C (X : R[X]) - (X : R[X]).map C = C (-1 : R[X]) * (X - C (X : R[X])) := by
    simp only [Polynomial.map_X, map_neg, map_one]
    ring
  have hdeg : (C (X : R[X]) - (X : R[X]).map C).natDegree = 1 := by
    have hneg : C (X : R[X]) - (X : R[X]).map C = -(X - C (X : R[X])) := by
      simp only [Polynomial.map_X]
      ring
    rw [hneg, natDegree_neg, natDegree_X_sub_C]
  change F.resultant (C (X : R[X]) - (X : R[X]).map C) F.natDegree
      (C (X : R[X]) - (X : R[X]).map C).natDegree = f
  rw [hdeg, hlin, resultant_C_mul_right]
  have hpow := resultant_X_sub_C_pow_right F (X : R[X]) F.natDegree 1 le_rfl
  simp only [pow_one, mul_one] at hpow
  rw [← pow_one (X - C (X : R[X])), hpow, ← mul_assoc, ← mul_pow]
  simp only [neg_one_mul, neg_neg, one_pow, one_mul]
  rw [eval_map, eval₂_C_X]

private lemma no_root_X_sq_sub_p {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (x : ZMod (p ^ k)) : ¬ (X ^ 2 - C (p : ZMod (p ^ k))).IsRoot x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  intro hx
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  have hcast : ((x.val ^ 2 : ℕ) : ZMod (p ^ k)) = ((p : ℕ) : ZMod (p ^ k)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hx]
  have hmod : x.val ^ 2 ≡ p [MOD p ^ k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmod2 : x.val ^ 2 ≡ p [MOD p ^ 2] := hmod.of_dvd (pow_dvd_pow p hk)
  have hmod1 : x.val ^ 2 ≡ p [MOD p] := hmod2.of_dvd (dvd_pow_self p (by decide))
  have hdvd1 : p ∣ x.val ^ 2 := (Nat.ModEq.dvd_iff hmod1 dvd_rfl).mpr dvd_rfl
  have hdvd : p ∣ x.val := hp.dvd_of_dvd_pow hdvd1
  have hdvd2 : p ^ 2 ∣ x.val ^ 2 := pow_dvd_pow_of_dvd hdvd 2
  have hp2 : p ^ 2 ∣ p := (Nat.ModEq.dvd_iff hmod2 dvd_rfl).mp hdvd2
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2
  nlinarith [hp.one_lt]

end OMA.S_mo_499446

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_499446.main := by
  intro p k hp _ hk
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  constructor
  · refine ⟨X ^ 2 - C (p : ZMod (p ^ k)), X, X, ?_, ?_, monic_X, ?_, ?_⟩
    · refine ⟨monic_X_pow_sub_C _ (by decide), ?_⟩
      rw [natDegree_X_pow_sub_C]
      decide
    · exact ⟨monic_X, by simp⟩
    · intro x hx
      exact absurd hx (OMA.S_mo_499446.no_root_X_sq_sub_p hp hk x)
    · rw [OMA.S_mo_499446.imageResultant_X]
      rintro ⟨q, hq⟩
      have hmon : (X ^ 2 - C (p : ZMod (p ^ k))).Monic := monic_X_pow_sub_C _ (by decide)
      have hq0 : q ≠ 0 := by
        intro h
        rw [h, mul_zero] at hq
        exact X_ne_zero hq
      have hdeg := congr_arg Polynomial.natDegree hq
      rw [natDegree_X, hmon.natDegree_mul' hq0, natDegree_X_pow_sub_C] at hdeg
      omega
  · refine ⟨X, X, ⟨monic_X, by simp⟩, ⟨monic_X, by simp⟩, ?_⟩
    intro T hT
    rw [OMA.S_mo_499446.imageResultant_X]
    have h0 : T.IsRoot 0 := by
      simpa using hT 0 (by simp [Polynomial.IsRoot])
    exact Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.IsRoot, coeff_zero_eq_eval_zero] using h0)
