import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1

open Filter MeasureTheory
open scoped BigOperators Interval Classical

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨N₀, hN₀, hN⟩
  refine eventually_atTop.mpr ⟨N₀, fun N hNN₀ => ?_⟩
  have h1 : 1 ≤ N := le_trans hN₀ hNN₀
  have hset :
      (Finset.Icc ((N + 2) / 2) N).filter (fun q => Nat.Prime q ∧ Squarefree (2 * q - 1)) =
      ((Finset.Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hprime, hsq⟩
      have hq2 : 2 ≤ q := hprime.two_le
      exact ⟨⟨⟨by omega, hhi⟩, hprime⟩, by omega, hsq⟩
    · rintro ⟨⟨⟨hlo, hhi⟩, hprime⟩, hge, hsq⟩
      exact ⟨⟨by omega, hhi⟩, hprime, hsq⟩
  have hineq := hN N hNN₀
  rw [hset] at hineq
  linarith
