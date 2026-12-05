import OMAStatements.S_arxiv_2408_09910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.mp huc τ hτ
  have hdense : Dense (Set.range (fun n : ℤ => n • (a : AddCircle (2 * Real.pi)))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun m : ℤ => Metric.ball (m • (a : AddCircle (2 * Real.pi))) δ) (fun m => Metric.isOpen_ball) (by
      intro c _
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hdense.exists_dist_lt c hδ
      exact Set.mem_iUnion.mpr ⟨m, Metric.mem_ball.mpr hm⟩)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ∈ t, m.natAbs ≤ M :=
    ⟨t.sup Int.natAbs, fun m hm => Finset.le_sup (f := Int.natAbs) hm⟩
  refine ⟨2 * M + 2, fun r s => ?_⟩
  have key : ∀ m0 : ℕ, ∃ n : ℕ, 0 < n ∧ n < 2 * M + 2 ∧
      dist (e (r + (m0 + n) • (a : AddCircle (2 * Real.pi)))) s < τ := by
    intro m0
    have hc := ht (Set.mem_univ
      (e.symm s - r - m0 • (a : AddCircle (2 * Real.pi)) - ((M : ℤ) + 1) • (a : AddCircle (2 * Real.pi))))
    obtain ⟨m, hmt, hm⟩ := Set.mem_iUnion₂.mp hc
    rw [Metric.mem_ball] at hm
    have hmM := hM m hmt
    refine ⟨(m + ((M : ℤ) + 1)).toNat, by omega, by omega, ?_⟩
    have hn : (((m + ((M : ℤ) + 1)).toNat : ℕ) : ℤ) = m + ((M : ℤ) + 1) :=
      Int.toNat_of_nonneg (by omega)
    have hsm : (m + ((M : ℤ) + 1)).toNat • (a : AddCircle (2 * Real.pi)) =
        m • (a : AddCircle (2 * Real.pi)) + ((M : ℤ) + 1) • (a : AddCircle (2 * Real.pi)) := by
      rw [← natCast_zsmul, hn, add_zsmul]
    have h1 : r + (m0 + (m + ((M : ℤ) + 1)).toNat) • (a : AddCircle (2 * Real.pi)) - e.symm s =
        -((e.symm s - r - m0 • (a : AddCircle (2 * Real.pi)) - ((M : ℤ) + 1) • (a : AddCircle (2 * Real.pi))) -
          m • (a : AddCircle (2 * Real.pi))) := by
      rw [add_nsmul, hsm]; abel
    have h2 : dist (r + (m0 + (m + ((M : ℤ) + 1)).toNat) • (a : AddCircle (2 * Real.pi))) (e.symm s) < δ := by
      rw [dist_eq_norm, h1, norm_neg, ← dist_eq_norm]; exact hm
    have h3 := hδe h2
    simpa using h3
  choose g hg1 hg2 hg3 using key
  refine ⟨fun j => Nat.rec (g 0) (fun _ prev => prev + g prev) j, hg1 0, hg2 0, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro j
    show _ < _ + g _
    have h4 := hg1 (Nat.rec (g 0) (fun _ prev => prev + g prev) j)
    omega
  · intro j
    show _ + g _ - _ < _
    rw [Nat.add_sub_cancel_left]
    exact hg2 _
  · intro j
    cases j with
    | zero => simpa using hg3 0
    | succ j => exact hg3 _
