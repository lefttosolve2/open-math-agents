import OMAStatements.S_mo_335706

open OMA.S_mo_335706

namespace OMA.P_mo_335706

lemma cont {k : ℕ} (c : Finset (Fin k) → ℤ) :
    Continuous (fun x : Fin k → ℝ => boundedCombination c x) := by
  unfold boundedCombination radicalProduct
  fun_prop

end OMA.P_mo_335706

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hli B
  set C : Set (Finset (Fin k) → ℤ) := {c | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)} with hC
  have hfin : C.Finite := by
    refine Set.Finite.subset (Set.Finite.pi (fun _ => Set.finite_Icc (-(B : ℤ)) B)) ?_
    intro c hc
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro s
    exact abs_le.1 (hc.2 s)
  have hne : ∀ c ∈ C, boundedCombination c root ≠ 0 := by
    intro c hc h0
    apply hc.1
    have := Fintype.linearIndependent_iff.1 hli (fun s => (c s : ℚ)) (by
      rw [← h0]
      unfold boundedCombination
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def]
      simp)
    funext s
    exact_mod_cast this s
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ C, δ < |boundedCombination c root| := by
    by_cases hemp : C.Nonempty
    · obtain ⟨c0, hc0, hmin⟩ := Set.exists_min_image C
        (fun c => |boundedCombination c root|) hfin hemp
      have hpos : 0 < |boundedCombination c0 root| := abs_pos.2 (hne c0 hc0)
      exact ⟨|boundedCombination c0 root| / 2, by positivity,
        fun c hc => lt_of_lt_of_le (by linarith) (hmin c hc)⟩
    · exact ⟨1, one_pos, fun c hc => absurd ⟨c, hc⟩ hemp⟩
  have hnhds : (⋂ c ∈ C, {x : Fin k → ℝ | δ < |boundedCombination c x|}) ∈ nhds root := by
    rw [Filter.biInter_mem hfin]
    intro c hc
    have hopen : IsOpen {x : Fin k → ℝ | δ < |boundedCombination c x|} :=
      isOpen_lt continuous_const (OMA.P_mo_335706.cont c).abs
    exact hopen.mem_nhds (hδle c hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨ε, δ, hε, hδ, ?_⟩
  intro a ha c hc0 hcB
  have hmem : (fun i => (a i : ℝ)) ∈ Metric.ball root ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact ha i
  have := hball hmem
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at this
  exact (this c ⟨hc0, hcB⟩).le
