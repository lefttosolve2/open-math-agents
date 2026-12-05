import OMAStatements.S_mo_335706
import Mathlib

namespace OMA.P_mo_335706

open OMA.S_mo_335706 Filter Topology

theorem cont {k : ℕ} (c : Finset (Fin k) → ℤ) : Continuous (boundedCombination c) := by
  unfold boundedCombination radicalProduct
  fun_prop

theorem ne_zero_at {k : ℕ} (root : Fin k → ℝ) (hli : LinearIndependent ℚ (radicalProduct root))
    (c : Finset (Fin k) → ℤ) (hc : c ≠ 0) : boundedCombination c root ≠ 0 := by
  intro h
  apply hc
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun s => (c s : ℚ)) (by
    rw [← h]
    unfold boundedCombination
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Rat.smul_def]
    push_cast
    rfl)
  funext s
  exact_mod_cast this s

end OMA.P_mo_335706

open OMA.S_mo_335706 OMA.P_mo_335706 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hli B
  classical
  have hfin : {c : Finset (Fin k) → ℤ | ∀ s, |c s| ≤ (B : ℤ)}.Finite := by
    refine (Set.Finite.pi (t := fun _ : Finset (Fin k) => Set.Icc (-(B : ℤ)) B)
      fun _ => Set.finite_Icc _ _).subset ?_
    intro c hc
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro s
    exact abs_le.1 (hc s)
  set T : Finset (Finset (Fin k) → ℤ) := hfin.toFinset.filter fun c => c ≠ 0 with hT
  have hpos : ∀ c ∈ T, 0 < |boundedCombination c root| := by
    intro c hc
    rw [hT, Finset.mem_filter] at hc
    exact abs_pos.2 (ne_zero_at root hli c hc.2)
  have hev : ∀ᶠ x in 𝓝 root, ∀ c ∈ T,
      |boundedCombination c root| / 2 < |boundedCombination c x| := by
    rw [Filter.eventually_all_finset]
    intro c hc
    have hcont : Continuous fun x => |boundedCombination c x| := (cont c).abs
    exact hcont.continuousAt.eventually (lt_mem_nhds (by linarith [hpos c hc]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  by_cases hTe : T.Nonempty
  · obtain ⟨c0, hc0, hmin⟩ := T.exists_min_image (fun c => |boundedCombination c root|) hTe
    refine ⟨ε, |boundedCombination c0 root| / 2, hε, by linarith [hpos c0 hc0], ?_⟩
    intro a ha c hc hcB
    have hcT : c ∈ T := by
      rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hcB, hc⟩
    have hd : dist (fun i => (a i : ℝ)) root < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact ha i
    have h1 := hball hd c hcT
    have h2 := hmin c hcT
    linarith
  · refine ⟨ε, 1, hε, one_pos, ?_⟩
    intro a ha c hc hcB
    exfalso
    apply hTe
    refine ⟨c, ?_⟩
    rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hcB, hc⟩
