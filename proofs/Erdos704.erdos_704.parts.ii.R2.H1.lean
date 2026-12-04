import OMAReductions.R_Erdos704_erdos_704_parts_ii_R2
-- Step Erdos704.erdos_704.parts.ii.R2.H1: hypothesis H1 of reduction Erdos704.erdos_704.parts.ii.R2
-- Credit: @ehsanmok
-- Sawtooth construction: w j t = t - j - (n+1) * ((floor t - j) div (n+1)) takes values in [0, n+1)
-- and jumps only where floor t is congruent to j mod n+1; bad t is floor t mod n+1.

namespace OMA.AErdos704H1

theorem dec (c N : ℤ) (hN : 0 < N) : ∃ s q : ℤ, 0 ≤ s ∧ s < N ∧ c = s + N * q ∧ c / N = q :=
  ⟨c % N, c / N, Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, by have := Int.emod_add_mul_ediv c N; linarith, rfl⟩

theorem key (N a j : ℤ) (hN : 0 < N) (hj0 : 0 ≤ j) (hjN : j < N) (h : (a + 1) % N ≠ j) :
    (a + 1 - j) / N = (a - j) / N := by
  obtain ⟨s, q, hs0, hs1, he, hq⟩ := dec (a - j) N hN
  rw [hq]
  rcases lt_or_eq_of_le (show s + 1 ≤ N by omega) with hlt | heq
  · exact ((Int.ediv_emod_unique hN).mpr ⟨by linear_combination -he, by omega, hlt⟩).1
  · exfalso
    exact h ((Int.ediv_emod_unique (q := q + 1) hN).mpr ⟨by linear_combination -he - heq, hj0, hjN⟩).2

end OMA.AErdos704H1

open OMA.AErdos704H1

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R2.H1 := by
  intro n
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  refine ⟨fun t => ⟨(⌊t⌋ % ((n : ℤ) + 1)).toNat, by
      have := Int.emod_nonneg ⌊t⌋ hN.ne'; have := Int.emod_lt_of_pos ⌊t⌋ hN; omega⟩,
    fun j t => t - ((j : ℕ) : ℝ) - ((n : ℝ) + 1) *
      (((⌊t⌋ - ((j : ℕ) : ℤ)) / ((n : ℤ) + 1) : ℤ) : ℝ), ?_, ?_⟩
  · intro j t _
    obtain ⟨s, q, hs0, hs1, he, hq⟩ := dec (⌊t⌋ - ((j : ℕ) : ℤ)) ((n : ℤ) + 1) hN
    simp only [Set.mem_Icc]
    rw [hq]
    have heR := congrArg (Int.cast : ℤ → ℝ) he
    push_cast at heR
    have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast (show s ≤ n by omega)
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    constructor <;> linarith
  · intro j x y hx hy hxy
    have nb : ∀ t : ℝ, (⟨(⌊t⌋ % ((n : ℤ) + 1)).toNat, by
        have := Int.emod_nonneg ⌊t⌋ hN.ne'; have := Int.emod_lt_of_pos ⌊t⌋ hN; omega⟩ : Fin (n + 1)) ≠ j →
        ⌊t⌋ % ((n : ℤ) + 1) ≠ ((j : ℕ) : ℤ) := by
      intro t ht h
      apply ht
      ext
      simp [h]
    have hx' := nb x hx
    have hy' := nb y hy
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by omega
    have hjN : ((j : ℕ) : ℤ) < (n : ℤ) + 1 := by have := j.isLt; omega
    obtain ⟨hl, hr⟩ := abs_le.mp hxy
    have f1 : ⌊x⌋ ≤ ⌊y⌋ + 1 := by
      have := Int.floor_mono (show x ≤ y + 1 by linarith)
      rwa [Int.floor_add_one] at this
    have f2 : ⌊y⌋ ≤ ⌊x⌋ + 1 := by
      have := Int.floor_mono (show y ≤ x + 1 by linarith)
      rwa [Int.floor_add_one] at this
    have hq : (⌊x⌋ - ((j : ℕ) : ℤ)) / ((n : ℤ) + 1) = (⌊y⌋ - ((j : ℕ) : ℤ)) / ((n : ℤ) + 1) := by
      rcases (show ⌊y⌋ = ⌊x⌋ ∨ ⌊y⌋ = ⌊x⌋ + 1 ∨ ⌊x⌋ = ⌊y⌋ + 1 by omega) with h | h | h
      · rw [h]
      · rw [h] at hy' ⊢
        exact (key _ _ _ hN hj0 hjN hy').symm
      · rw [h] at hx' ⊢
        exact key _ _ _ hN hj0 hjN hx'
    simp only
    rw [hq]
    ring
