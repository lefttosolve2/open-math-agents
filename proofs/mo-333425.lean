import OMAStatements.S_mo_333425
import Mathlib

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    dsimp [flow]
    have h1 : ((1 : ℝ) : AngleCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      use 1
      simp
    rw [h1, add_zero]
  · intro p t ht h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    dsimp [flow] at hfst hsnd
    have ht0 : (t : AngleCircle) = 0 := by
      have h' : p.1 + (t : AngleCircle) = p.1 + 0 := by simpa using hfst
      exact add_left_cancel h'
    have hs0 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by
      have h' : p.2 + ((Real.sqrt 2 * t : ℝ) : AngleCircle) = p.2 + 0 := by
        simpa using hsnd
      exact add_left_cancel h'
    rw [AddCircle.coe_eq_zero_iff] at ht0 hs0
    rcases ht0 with ⟨n, hn⟩
    rcases hs0 with ⟨m, hm⟩
    have hn' : (n : ℝ) = t := by simpa using hn
    have hm' : (m : ℝ) = Real.sqrt 2 * t := by simpa using hm
    have hnposR : (0 : ℝ) < (n : ℝ) := by
      rw [hn']
      exact ht
    have hnneR : (n : ℝ) ≠ 0 := ne_of_gt hnposR
    have hsqrt_mul : Real.sqrt 2 * (n : ℝ) = (m : ℝ) := by
      rw [hn', ← hm']
    have hsqrt : Real.sqrt 2 = (m : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hnneR]
      exact hsqrt_mul
    let q : ℚ := (m : ℚ) / (n : ℚ)
    have hq : Real.sqrt 2 = (q : ℝ) := by
      dsimp [q]
      rw [hsqrt]
      norm_cast
    exact (irrational_sqrt_two.ne_rat q) hq
