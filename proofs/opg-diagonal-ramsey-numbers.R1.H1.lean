import OMAReductions.R_opg_diagonal_ramsey_numbers_R1
import Mathlib

/-!
Let `S k` be the set whose infimum defines the diagonal Ramsey number. A complete graph on fewer
vertices is contained in one on more vertices, so if `S j` is empty then `S k` is empty for all
`k ≥ j`; in that case the number is eventually `0` and the roots tend to `0`. Otherwise every
`S k` is nonempty, and for `k ≥ 1` it does not contain `0`, so the number is positive and its
`k`-th root is `exp (log R / k)`. The hypothesis says `log R / k` is a Cauchy sequence, hence
convergent, and the exponential is continuous.
-/

namespace DiagRamseyBridge

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

def RSet (k : ℕ) : Set ℕ := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}

theorem ramsey_eq (k : ℕ) : diagonalRamsey k = sInf (RSet k) := rfl

theorem top_contained {j k : ℕ} (h : j ≤ k) :
    (⊤ : SimpleGraph (Fin j)).IsContained (⊤ : SimpleGraph (Fin k)) :=
  ⟨⟨⟨Fin.castLE h, fun {a b} hab => by
    simp only [SimpleGraph.top_adj] at hab ⊢
    exact fun h' => hab (Fin.castLE_injective h h')⟩, Fin.castLE_injective h⟩⟩

theorem rset_anti {j k : ℕ} (h : j ≤ k) : RSet k ⊆ RSet j := by
  intro N hN C
  rcases hN C with h1 | h1
  · exact Or.inl ((top_contained h).trans h1)
  · exact Or.inr ((top_contained h).trans h1)

theorem zero_not_mem {k : ℕ} (hk : 1 ≤ k) : (0 : ℕ) ∉ RSet k := by
  intro hm
  rcases hm ⊥ with h1 | h1
  · obtain ⟨f⟩ : Nonempty (SimpleGraph.Copy (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin 0))) := h1
    exact (f.toHom ⟨0, hk⟩).elim0
  · obtain ⟨f⟩ : Nonempty (SimpleGraph.Copy (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin 0))ᶜ) := h1
    exact (f.toHom ⟨0, hk⟩).elim0

end DiagRamseyBridge

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers in
theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hyp
  by_cases hex : ∃ j : ℕ, DiagRamseyBridge.RSet j = ∅
  · obtain ⟨j, hj⟩ := hex
    refine ⟨0, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max j 1)] with k hk
    have hjk : j ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hempty : DiagRamseyBridge.RSet k = ∅ :=
      Set.subset_empty_iff.mp (hj ▸ DiagRamseyBridge.rset_anti hjk)
    have hz : diagonalRamsey k = 0 := by
      rw [DiagRamseyBridge.ramsey_eq, hempty]
      exact Nat.sInf_empty
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hz, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hk0)]
  · have hne : ∀ k : ℕ, (DiagRamseyBridge.RSet k).Nonempty := by
      intro k
      rw [Set.nonempty_iff_ne_empty]
      exact fun h => hex ⟨k, h⟩
    have hpos : ∀ k : ℕ, 1 ≤ k → 0 < diagonalRamsey k := by
      intro k hk
      rcases Nat.eq_zero_or_pos (diagonalRamsey k) with h0 | h0
      · exfalso
        have hm := Nat.sInf_mem (hne k)
        rw [← DiagRamseyBridge.ramsey_eq, h0] at hm
        exact DiagRamseyBridge.zero_not_mem hk hm
      · exact h0
    have hc : CauchySeq (fun k : ℕ => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hyp m
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN n N hn le_rfl) hm
    obtain ⟨c, hcl⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp c, ?_⟩
    have h1 : Tendsto (fun k : ℕ => Real.exp (Real.log (diagonalRamsey k : ℝ) / (k : ℝ)))
        atTop (𝓝 (Real.exp c)) := (Real.continuous_exp.tendsto c).comp hcl
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0 : ℝ) < (diagonalRamsey k : ℝ) := by exact_mod_cast hpos k hk
    rw [Real.rpow_def_of_pos hp, div_eq_mul_one_div]
