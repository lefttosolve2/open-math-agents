import OMAStatements.S_mo_283088
import Mathlib
open OMA.S_mo_283088 Polynomial

theorem OMA.S_mo_283088.fiberE (F : KodairaFiber) :
    (eulerNum F : ℤ) = ((numComponents F - 1 : ℕ) : ℤ) + 2 - invariantRank F := by
  cases F <;> simp [eulerNum, numComponents, invariantRank] <;> push_cast <;> ring

theorem OMA.S_mo_283088.fiberChi (F : KodairaFiber) :
    chiY_fiber F = (((1 - invariantRank F : ℕ) : ℤ) : ℤ[X]) +
      ((((numComponents F - 1 : ℕ) : ℤ) + 1 : ℤ) : ℤ[X]) * X := by
  cases F <;> simp [chiY_fiber, numComponents, invariantRank, chiY_P1, chiY_pt] <;> ring

theorem OMA.S_mo_283088.sumE (fs : List KodairaFiber) :
    (totalFiberEuler fs : ℤ) =
      ((fs.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ) + 2 * fs.length -
        ((fs.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) := by
  induction fs with
  | nil => simp [totalFiberEuler]
  | cons F fs ih =>
    simp only [totalFiberEuler, List.foldr_cons, List.length_cons] at ih ⊢
    push_cast
    rw [ih, OMA.S_mo_283088.fiberE]; ring

theorem OMA.S_mo_283088.sumA (fs : List KodairaFiber) :
    (additiveCount fs : ℤ) = fs.length -
        ((fs.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) := by
  induction fs with
  | nil => simp [additiveCount]
  | cons F fs ih =>
    simp only [additiveCount, List.foldr_cons, List.length_cons] at ih ⊢
    have h1 : invariantRank F ≤ 1 := by cases F <;> simp [invariantRank]
    push_cast [Nat.cast_sub h1]
    rw [ih]; ring

theorem OMA.S_mo_283088.sumChi (fs : List KodairaFiber) :
    fs.foldr (fun F acc => chiY_fiber F + acc) 0 =
      ((additiveCount fs : ℤ) : ℤ[X]) +
        ((((fs.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ) + fs.length : ℤ) :
          ℤ[X]) * X := by
  induction fs with
  | nil => simp [additiveCount]
  | cons F fs ih =>
    simp only [additiveCount, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, OMA.S_mo_283088.fiberChi]
    push_cast; ring

theorem OMA.S_mo_283088.naive_eq (fs : List KodairaFiber) :
    chiY_naive fs = ((additiveCount fs : ℤ) : ℤ[X]) +
        ((((fs.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ) + fs.length : ℤ) :
          ℤ[X]) * X := by
  rw [chiY_naive, OMA.S_mo_283088.sumChi, chiY_ellipticCurve, mul_zero, zero_add]

theorem OMA.S_mo_283088.leray_gen (n : ℕ) (fs : List KodairaFiber) :
    chiY_leray n fs = (n : ℤ[X]) +
      (2 * (fs.length : ℤ[X]) - ((fs.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ[X])
        - 2 * (n : ℤ[X]) + ((fs.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ[X])) * X +
      (n : ℤ[X]) * X ^ 2 := by
  simp only [chiY_leray, chiY_IC_VHS, chiO_P1, chiY_P1, ← C_eq_intCast]
  simp only [map_add, map_sub, map_neg, map_mul, map_natCast, map_ofNat, map_one, C_eq_natCast]
  ring

theorem OMA.S_mo_283088.smooth_gen (n : ℕ) (fs : List KodairaFiber) :
    chiYc_smoothLocus n fs = (1 - X) * (C (n : ℤ) * (1 - X) - C (additiveCount fs : ℤ)) := by
  rw [show C (additiveCount fs : ℤ) = ((additiveCount fs : ℤ) : ℤ[X]) from C_eq_intCast _,
    OMA.S_mo_283088.sumA]
  simp only [chiYc_smoothLocus, chiYc_VHS, chiYc_puncturedP1, chiY_IC_VHS, chiO_P1, chiY_P1,
    chiY_pt, ← C_eq_intCast]
  simp only [map_add, map_sub, map_neg, map_mul, map_natCast, map_ofNat, map_one, C_eq_natCast,
    Int.cast_sub, Int.cast_natCast]
  ring

theorem OMA.S_mo_283088.leray_main (n : ℕ) (fs : List KodairaFiber)
    (h : totalFiberEuler fs = 12 * n) :
    chiY_leray n fs = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
  have key := OMA.S_mo_283088.sumE fs
  rw [h] at key
  have key' := congrArg (Int.cast : ℤ → ℤ[X]) key
  push_cast at key'
  rw [OMA.S_mo_283088.leray_gen]
  simp only [map_mul, map_ofNat, C_eq_natCast]
  linear_combination (-X) * key'

theorem OMA.S_mo_283088.coeff2_naive (fs : List KodairaFiber) : (chiY_naive fs).coeff 2 = 0 := by
  rw [OMA.S_mo_283088.naive_eq, ← C_eq_intCast, ← C_eq_intCast]
  simp [coeff_C, coeff_X]

/-- Per-fiber case checks, list inductions expressing all folds through length, invariant count
and component count, and polynomial identities in ℤ[X]; inequalities via the X² coefficient. -/
theorem OMA.solution : type_of% @OMA.S_mo_283088.main := by
  refine ⟨fun F => ?_, fun n fs h => ?_, fun n fs h => ?_, ?_, fun n k fs h hn => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · cases F <;> simp [matDet, monodromyMatrix]
    · cases F <;> simp only [monodromyMatrix, matMulVec] <;> intro v <;> obtain ⟨a, b⟩ := v <;>
        simp only [Prod.mk.injEq] <;> constructor <;> intros <;> push_cast at * <;>
        first | omega | (rename_i hh; obtain ⟨h1, h2⟩ := hh; have hb : b = 0 := (by linarith); subst hb; constructor <;> linarith) | (simp_all; try omega) | nlinarith
    · cases F <;> simp [eulerNum, numComponents, invariantRank] <;> push_cast <;> ring
    · cases F <;> simp [chiY_fiber, eulerNum, numComponents, chiY_P1, chiY_pt] <;> push_cast <;> ring
  · have hL := OMA.S_mo_283088.leray_main n fs h
    refine ⟨hL, ?_, ?_, ?_, ?_⟩
    · rw [hL]; simp
    · rw [hL]; simp; ring
    · rw [hL]; simp; ring
    · intro k hk
      rw [hL]
      interval_cases k <;> simp [coeff_C, coeff_X, coeff_X_pow]
  · have hL := OMA.S_mo_283088.leray_main n fs h
    have hS := OMA.S_mo_283088.smooth_gen n fs
    simp only
    refine ⟨hS, ?_, ?_, ?_⟩
    · rw [hS]; simp
    · rw [OMA.S_mo_283088.leray_gen, OMA.S_mo_283088.naive_eq, hS,
        show C (additiveCount fs : ℤ) = ((additiveCount fs : ℤ) : ℤ[X]) from C_eq_intCast _,
        OMA.S_mo_283088.sumA]
      simp only [C_eq_natCast]
      push_cast
      ring
    · intro hn h'
      have := congrArg (fun p => Polynomial.coeff p 2) h'
      simp only [OMA.S_mo_283088.coeff2_naive, hL] at this
      simp [coeff_C, coeff_X, coeff_X_pow] at this
      omega
  · have h24 : totalFiberEuler (List.replicate 24 (KodairaFiber.I 0)) = 12 * 2 := by decide
    have h12 : totalFiberEuler (List.replicate 12 (KodairaFiber.I 0)) = 12 * 1 := by decide
    have hA24 : additiveCount (List.replicate 24 (KodairaFiber.I 0)) = 0 := by decide
    have hL24 := OMA.S_mo_283088.leray_main 2 _ h24
    have hL12 := OMA.S_mo_283088.leray_main 1 _ h12
    simp only
    refine ⟨by decide, ?_, ?_, ?_, by decide, ?_, ?_⟩
    · rw [OMA.S_mo_283088.naive_eq, hA24]
      have : (List.replicate 24 (KodairaFiber.I 0)).foldr
          (fun F acc => (numComponents F - 1) + acc) 0 = 0 := by decide
      rw [this]; simp [← C_eq_intCast]
    · rw [OMA.S_mo_283088.smooth_gen, hA24]; simp; ring
    · rw [hL24]; norm_num
    · rw [hL12, chiY_blowup, chiY_P2, chiY_P1, chiY_pt]; simp; ring
    · rw [hL24, hL12]; simp; ring
  · have hL := OMA.S_mo_283088.leray_main n fs h
    constructor
    · rw [chiY_blowup, hL, chiY_P1, chiY_pt]; simp; ring
    · intro h'
      have := congrArg (fun p => Polynomial.coeff p 2) h'
      simp only [OMA.S_mo_283088.coeff2_naive, chiY_blowup, hL, chiY_P1, chiY_pt] at this
      simp [coeff_C, coeff_X, coeff_X_pow, coeff_one] at this
      omega
