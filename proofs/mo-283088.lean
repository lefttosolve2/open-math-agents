import OMAStatements.S_mo_283088
import Mathlib

/-!
Every fibre satisfies `m(F) - 1 = e(F) + rk(F) - 2` and
`chiY_fiber F = (e(F) + rk(F) - 1) y + (1 - rk(F))`. Summing over the fibre list gives
closed forms for the Leray polynomial `n + (e - 2n) y + n y^2`, the smooth-locus term
and the naive sum, after which every claim is a polynomial identity (casts pushed
through `C`) or a comparison of the coefficient of `y^2`.
-/

open Polynomial in
open OMA.S_mo_283088 in
theorem OMA.solution : type_of% @OMA.S_mo_283088.main := by
  have hm : ∀ F : KodairaFiber, ((numComponents F - 1 : ℕ) : ℤ)
      = (eulerNum F : ℤ) + (invariantRank F : ℤ) - 2 := by
    intro F
    cases F <;> (simp only [numComponents, eulerNum, invariantRank]; omega)
  have hinv : ∀ F : KodairaFiber, ((1 - invariantRank F : ℕ) : ℤ)
      = 1 - (invariantRank F : ℤ) := by
    intro F
    cases F <;> (simp only [invariantRank]; omega)
  have pf : ∀ F : KodairaFiber, chiY_fiber F
      = C ((eulerNum F : ℤ) + (invariantRank F : ℤ) - 1) * X
        + C (1 - (invariantRank F : ℤ)) := by
    intro F
    cases F with
    | I m =>
      simp only [chiY_fiber, eulerNum, invariantRank, chiY_P1, chiY_pt, eq_intCast]
      push_cast
      ring
    | _ =>
      simp only [chiY_fiber, hm, chiY_P1, chiY_pt]
      simp only [eulerNum, numComponents, invariantRank, eq_intCast]
      push_cast
      ring
  have hd : ∀ F : KodairaFiber, eval 1 (chiY_fiber F) = (eulerNum F : ℤ) := by
    intro F
    rw [pf F, eval_add, eval_mul, eval_C, eval_C, eval_X]
    ring
  have hfold : ∀ fibers : List KodairaFiber,
      ((fibers.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ)
        = (totalFiberEuler fibers : ℤ)
          + ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ)
          - 2 * (fibers.length : ℤ) := by
    intro fibers
    induction fibers with
    | nil => simp [totalFiberEuler]
    | cons F t ih =>
      simp only [totalFiberEuler, List.foldr_cons, List.length_cons] at ih ⊢
      push_cast
      linear_combination ih + hm F
  have hadd : ∀ fibers : List KodairaFiber, ((additiveCount fibers : ℕ) : ℤ)
      = (fibers.length : ℤ)
        - ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) := by
    intro fibers
    induction fibers with
    | nil => simp [additiveCount]
    | cons F t ih =>
      simp only [additiveCount, List.foldr_cons, List.length_cons] at ih ⊢
      push_cast
      linear_combination ih + hinv F
  have hnaive : ∀ fibers : List KodairaFiber,
      fibers.foldr (fun F acc => chiY_fiber F + acc) 0
        = C ((totalFiberEuler fibers : ℤ)
            + ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ)
            - (fibers.length : ℤ)) * X
          + C ((fibers.length : ℤ)
            - ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ)) := by
    intro fibers
    induction fibers with
    | nil => simp [totalFiberEuler]
    | cons F t ih =>
      simp only [totalFiberEuler, List.foldr_cons, List.length_cons] at ih ⊢
      rw [ih, pf F]
      simp only [eq_intCast]
      push_cast
      ring
  have hN : ∀ fibers : List KodairaFiber, chiY_naive fibers
      = C ((totalFiberEuler fibers : ℤ)
            + ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ)
            - (fibers.length : ℤ)) * X
          + C ((fibers.length : ℤ)
            - ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ)) := by
    intro fibers
    simp only [chiY_naive, chiY_ellipticCurve, hnaive fibers, mul_zero, zero_add]
  have hL : ∀ (n : ℕ) (fibers : List KodairaFiber), chiY_leray n fibers
      = C (n : ℤ) + C ((totalFiberEuler fibers : ℤ) - 2 * (n : ℤ)) * X
        + C (n : ℤ) * X ^ 2 := by
    intro n fibers
    simp only [chiY_leray, chiY_IC_VHS, chiO_P1, chiY_P1, hfold fibers, eq_intCast]
    push_cast
    ring
  have hS : ∀ (n : ℕ) (fibers : List KodairaFiber), chiYc_smoothLocus n fibers
      = (1 - X) * (C (n : ℤ) * (1 - X) - C ((additiveCount fibers : ℕ) : ℤ)) := by
    intro n fibers
    simp only [chiYc_smoothLocus, chiYc_puncturedP1, chiYc_VHS, chiY_IC_VHS, chiO_P1,
      chiY_P1, chiY_pt, hadd fibers, eq_intCast]
    push_cast
    ring
  have hcoef : ∀ (a b c : ℤ) (k : ℕ), (C a + C b * X + C c * X ^ 2).coeff k
      = (if k = 0 then a else 0) + b * (if 1 = k then 1 else 0)
        + c * (if k = 2 then 1 else 0) := by
    intro a b c k
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  have hcoef1 : ∀ a b : ℤ, (C a * X + C b).coeff 2 = 0 := by
    intro a b
    rw [coeff_add, coeff_C_mul, coeff_C, coeff_X]
    norm_num
  have hcoef2 : ∀ a b c : ℤ, (C a + C b * X + C c * X ^ 2).coeff 2 = c := by
    intro a b c
    rw [hcoef]
    norm_num
  have t24 : totalFiberEuler (List.replicate 24 (KodairaFiber.I 0)) = 24 := rfl
  have t12 : totalFiberEuler (List.replicate 12 (KodairaFiber.I 0)) = 12 := rfl
  have i24 : (List.replicate 24 (KodairaFiber.I 0)).foldr
      (fun F acc => invariantRank F + acc) 0 = 24 := rfl
  have l24 : (List.replicate 24 (KodairaFiber.I 0)).length = 24 := rfl
  have a24 : additiveCount (List.replicate 24 (KodairaFiber.I 0)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, ?_, ?_, hd F⟩
    · cases F <;> (simp only [matDet, monodromyMatrix]; ring)
    · cases F with
      | I m =>
        intro v
        obtain ⟨x, y⟩ := v
        simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, -⟩
          have h3 : ((m : ℤ) + 1) * y = 0 := by linarith
          rcases mul_eq_zero.mp h3 with h4 | h4
          · omega
          · exact h4
        · intro h
          rw [h]
          exact ⟨by ring, by ring⟩
      | IStar m =>
        intro v
        obtain ⟨x, y⟩ := v
        simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hy : y = 0 := by linarith
          rw [hy] at h1
          exact ⟨by linarith, hy⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by ring, by ring⟩
      | _ =>
        intro v
        obtain ⟨x, y⟩ := v
        simp only [matMulVec, monodromyMatrix, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by ring, by ring⟩
    · cases F <;> (simp only [eulerNum, numComponents, invariantRank]; omega)
  · intro n fibers hE
    have hE' : (totalFiberEuler fibers : ℤ) = 12 * (n : ℤ) := by exact_mod_cast hE
    have h10 : (12 : ℤ) * (n : ℤ) - 2 * (n : ℤ) = 10 * (n : ℤ) := by ring
    have hleray : chiY_leray n fibers
        = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
      rw [hL, hE', h10]
    refine ⟨hleray, ?_, ?_, ?_, ?_⟩
    · rw [hleray]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
      ring
    · rw [hleray]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
      ring
    · rw [hleray]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
      ring
    · intro k hk
      rw [hleray, hcoef, hcoef]
      interval_cases k <;> norm_num
  · intro n fibers hE
    dsimp only
    refine ⟨hS n fibers, ?_, ?_, ?_⟩
    · rw [hS, eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul]
    · rw [hL, hS, hN]
      simp only [hadd fibers, eq_intCast]
      push_cast
      ring
    · intro hn h
      have h2 : (chiY_naive fibers).coeff 2 = (chiY_leray n fibers).coeff 2 := by
        rw [h]
      rw [hN, hL, hcoef1, hcoef2] at h2
      omega
  · dsimp only
    refine ⟨t24, ?_, ?_, ?_, t12, ?_, ?_⟩
    · rw [hN, t24, i24, l24]
      simp only [eq_intCast]
      push_cast
      ring
    · rw [hS, a24]
      simp only [eq_intCast]
      push_cast
      ring
    · rw [hL, t24]
      simp only [eq_intCast]
      push_cast
      ring
    · rw [hL, t12]
      simp only [chiY_blowup, chiY_P2, chiY_P1, chiY_pt, eq_intCast]
      push_cast
      ring
    · rw [hL, hL, t24, t12]
      simp only [eq_intCast]
      push_cast
      ring
  · intro n k fibers hE hn
    have hE' : (totalFiberEuler fibers : ℤ) = 12 * (n : ℤ) := by exact_mod_cast hE
    have hb : chiY_blowup (chiY_leray n fibers) k
        = C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
      simp only [chiY_blowup, chiY_P1, chiY_pt, hL, hE', eq_intCast]
      push_cast
      ring
    refine ⟨hb, ?_⟩
    intro h
    have h2 : (chiY_naive fibers).coeff 2
        = (chiY_blowup (chiY_leray n fibers) k).coeff 2 := by
      rw [h]
    rw [hN, hb, hcoef1, hcoef2] at h2
    omega
