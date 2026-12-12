import OMAStatements.S_mo_446227
import Mathlib
open OMA.S_mo_446227 in
/-- Expand the 3x3 Frobenius sums; positivity follows from (x+y)^2 >= 4b^2 and sign arguments, and b=1 gives a negative value. -/
theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 ht
    simp only [gb4, frobSq3, weylPart3, trace3] at ht ⊢
    simp only [Fin.isValue, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
    linear_combination (-(Ap 0 0 + Ap 1 1 + Ap 2 2 + (Am 0 0 + Am 1 1 + Am 2 2)) / 3) * ht
  · intro F _ _ _ Ap Am h3 ht
    have hg : gb4 Ap Am (fun _ _ => 0) = frobSq3 Ap + frobSq3 Am := by
      simp only [gb4, frobSq3]; ring
    rw [hg]
    have nonneg : ∀ A : Fin 3 → Fin 3 → F, 0 ≤ frobSq3 A := by
      intro A; simp only [frobSq3]; positivity
    have zero_iff : ∀ A : Fin 3 → Fin 3 → F, frobSq3 A = 0 ↔ ∀ i j, A i j = 0 := by
      intro A
      constructor
      · intro h i j
        simp only [frobSq3] at h
        have := sq_nonneg (A 0 0); have := sq_nonneg (A 0 1); have := sq_nonneg (A 0 2)
        have := sq_nonneg (A 1 0); have := sq_nonneg (A 1 1); have := sq_nonneg (A 1 2)
        have := sq_nonneg (A 2 0); have := sq_nonneg (A 2 1); have := sq_nonneg (A 2 2)
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
          exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (by linarith)
      · intro h; simp [frobSq3, h]
    have weyl_iff : ∀ A : Fin 3 → Fin 3 → F,
        ((∀ i j, weylPart3 A i j = 0) ∧ trace3 A = 0) ↔ ∀ i j, A i j = 0 := by
      intro A
      constructor
      · rintro ⟨hw, htr⟩ i j
        have := hw i j
        simp only [weylPart3, htr, zero_div, sub_zero] at this
        split_ifs at this <;> exact this
      · intro h
        have htr : trace3 A = 0 := by simp [trace3, h]
        exact ⟨fun i j => by simp [weylPart3, htr, h], htr⟩
    have hA := nonneg Ap
    have hM := nonneg Am
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h
      have zA : frobSq3 Ap = 0 := by linarith
      have zM : frobSq3 Am = 0 := by linarith
      have eA := (weyl_iff Ap).mpr ((zero_iff Ap).mp zA)
      have eM := (weyl_iff Am).mpr ((zero_iff Am).mp zM)
      exact ⟨eA.1, eM.1, eA.2⟩
    · rintro ⟨wA, wM, tA⟩
      have tM : trace3 Am = 0 := by
        have : trace3 Ap = trace3 Am := ht
        rw [← this, tA]
      rw [(zero_iff Ap).mpr ((weyl_iff Ap).mp ⟨wA, tA⟩),
        (zero_iff Am).mpr ((weyl_iff Am).mp ⟨wM, tM⟩), add_zero]
  · intro F _ _ _ lp lm b h2
    simp only [gb4, frobSq3, diag3]
    simp only [Fin.isValue, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
    have key : ∀ x y z : F, (0 ≤ x + y + 2 * z ∧ 0 ≤ x + y - 2 * z) ∨
        (x + y + 2 * z ≤ 0 ∧ x + y - 2 * z ≤ 0) → 2 * z ^ 2 ≤ x ^ 2 + y ^ 2 := by
      rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · nlinarith [sq_nonneg (x - y), mul_nonneg h1 h2]
      · nlinarith [sq_nonneg (x - y), mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)]
    have keys : ∀ x y z : F, (0 < x + y + 2 * z ∧ 0 < x + y - 2 * z) ∨
        (x + y + 2 * z < 0 ∧ x + y - 2 * z < 0) → 2 * z ^ 2 < x ^ 2 + y ^ 2 := by
      rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · nlinarith [sq_nonneg (x - y), mul_pos h1 h2]
      · nlinarith [sq_nonneg (x - y), mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2)]
    constructor
    · rintro (h | h)
      · have := key _ _ _ (Or.inl (h 0)); have := key _ _ _ (Or.inl (h 1))
        have := key _ _ _ (Or.inl (h 2)); nlinarith
      · have := key _ _ _ (Or.inr (h 0)); have := key _ _ _ (Or.inr (h 1))
        have := key _ _ _ (Or.inr (h 2)); nlinarith
    · rintro (h | h)
      · have := keys _ _ _ (Or.inl (h 0)); have := keys _ _ _ (Or.inl (h 1))
        have := keys _ _ _ (Or.inl (h 2)); nlinarith
      · have := keys _ _ _ (Or.inr (h 0)); have := keys _ _ _ (Or.inr (h 1))
        have := keys _ _ _ (Or.inr (h 2)); nlinarith
  · intro F _ _ _ h c01 c02 c12
    simp only [gb6KahlerCritical]
    constructor
    · intro hh h1 h2 h3
      have := hh 0; have := hh 1; have := hh 2
      positivity
    · intro hh h1 h2 h3
      have a0 := hh 0; have a1 := hh 1; have a2 := hh 2
      have t1 : h 0 * h 1 * h 2 ≤ 0 := by
        have : 0 ≤ h 0 * h 1 := mul_nonneg_of_nonpos_of_nonpos a0 a1
        exact mul_nonpos_of_nonneg_of_nonpos this a2
      have t2 : h 0 * c12 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a0 (sq_nonneg _)
      have t3 : h 1 * c02 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a1 (sq_nonneg _)
      have t4 : h 2 * c01 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a2 (sq_nonneg _)
      have t5 : 2 * c01 * c02 * c12 ≤ 0 := by
        have : 0 ≤ c01 * c02 := mul_nonneg_of_nonpos_of_nonpos h1 h2
        nlinarith
      linarith
  · intro F _ _ _ m
    constructor
    · intro hm; exact (even_iff_two_dvd.mpr hm).neg_one_pow
    · intro hm; exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    simp only [gb4, frobSq3, diag3]
    simp only [Fin.isValue, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
    norm_num
