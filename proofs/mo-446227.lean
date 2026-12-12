-- Upstream: statements/mo-446227.lean (declaration OMA.S_mo_446227.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_446227
import Mathlib

open OMA.S_mo_446227

theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 ht
    have e : Am 2 2 = Ap 0 0 + Ap 1 1 + Ap 2 2 - Am 0 0 - Am 1 1 := by
      simp only [trace3] at ht; linarith
    simp only [gb4, frobSq3, weylPart3, trace3, e]
    simp
    field_simp
    ring
  · intro F _ _ _ Ap Am h3 ht
    have hg : gb4 Ap Am (fun _ _ => 0) = frobSq3 Ap + frobSq3 Am := by
      simp [gb4, frobSq3]
    rw [hg]
    refine ⟨by simp only [frobSq3]; positivity, fun h => ?_, fun h => ?_⟩
    · simp only [frobSq3] at h
      have p00 : Ap 0 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p01 : Ap 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p02 : Ap 0 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p10 : Ap 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p11 : Ap 1 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p12 : Ap 1 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p20 : Ap 2 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p21 : Ap 2 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have p22 : Ap 2 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m00 : Am 0 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m01 : Am 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m02 : Am 0 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m10 : Am 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m11 : Am 1 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m12 : Am 1 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m20 : Am 2 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m21 : Am 2 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      have m22 : Am 2 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (by linarith [sq_nonneg (Ap 0 0), sq_nonneg (Ap 0 1), sq_nonneg (Ap 0 2), sq_nonneg (Ap 1 0), sq_nonneg (Ap 1 1), sq_nonneg (Ap 1 2), sq_nonneg (Ap 2 0), sq_nonneg (Ap 2 1), sq_nonneg (Ap 2 2), sq_nonneg (Am 0 0), sq_nonneg (Am 0 1), sq_nonneg (Am 0 2), sq_nonneg (Am 1 0), sq_nonneg (Am 1 1), sq_nonneg (Am 1 2), sq_nonneg (Am 2 0), sq_nonneg (Am 2 1), sq_nonneg (Am 2 2)]) (sq_nonneg _))
      refine ⟨?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [weylPart3, trace3, *]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [weylPart3, trace3, *]
      · simp [trace3, *]
    · obtain ⟨hp, hm, h0⟩ := h
      have h0' : trace3 Am = 0 := ht ▸ h0
      have q : ∀ (A : Fin 3 → Fin 3 → F), trace3 A = 0 → (∀ i j, weylPart3 A i j = 0) →
          ∀ i j, A i j = 0 := by
        intro A hA hW i j
        have := hW i j
        by_cases hij : i = j
        · simpa [weylPart3, hij, hA] using this
        · simpa [weylPart3, hij] using this
      have qp := q Ap h0 hp
      have qm := q Am h0' hm
      simp [frobSq3, qp, qm]
  · intro F _ _ _ lp lm b h2
    have key : gb4 (diag3 lp) (diag3 lm) (diag3 b) =
        ∑ a : Fin 3, ((lp a - lm a) ^ 2 + (lp a + lm a + 2 * b a) * (lp a + lm a - 2 * b a)) / 2 := by
      simp only [gb4, frobSq3, diag3, Fin.sum_univ_three]
      simp
      ring
    rw [key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · apply Finset.sum_nonneg
      intro a _
      rcases h with h | h
      · have := h a; nlinarith [sq_nonneg (lp a - lm a)]
      · have := h a; nlinarith [sq_nonneg (lp a - lm a)]
    · apply Finset.sum_pos _ Finset.univ_nonempty
      intro a _
      rcases h with h | h
      · have := h a; nlinarith [sq_nonneg (lp a - lm a)]
      · have := h a; nlinarith [sq_nonneg (lp a - lm a)]
  · intro F _ _ _ h c01 c02 c12
    refine ⟨fun hh h1 h2 h3 => ?_, fun hh h1 h2 h3 => ?_⟩
    · have := hh 0; have := hh 1; have := hh 2
      simp only [gb6KahlerCritical]
      positivity
    · have a0 := hh 0; have a1 := hh 1; have a2 := hh 2
      simp only [gb6KahlerCritical]
      have t1 : h 0 * h 1 * h 2 ≤ 0 := by
        have : 0 ≤ h 0 * h 1 := mul_nonneg_of_nonpos_of_nonpos a0 a1
        exact mul_nonpos_of_nonneg_of_nonpos this a2
      have t2 : h 0 * c12 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a0 (sq_nonneg _)
      have t3 : h 1 * c02 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a1 (sq_nonneg _)
      have t4 : h 2 * c01 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a2 (sq_nonneg _)
      have t5 : c01 * c02 * c12 ≤ 0 := by
        have : 0 ≤ c01 * c02 := mul_nonneg_of_nonpos_of_nonpos h1 h2
        exact mul_nonpos_of_nonneg_of_nonpos this h3
      linarith
  · intro F _ _ _ m
    exact ⟨fun h => (even_iff_two_dvd.2 h).neg_one_pow,
      fun h => (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)).neg_one_pow⟩
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    simp [gb4, frobSq3, diag3]
    norm_num
