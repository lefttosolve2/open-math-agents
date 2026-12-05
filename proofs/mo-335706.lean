import OMAStatements.S_mo_335706

namespace OMA.X_mo_335706

open OMA.S_mo_335706

theorem comb_nonzero {k : ℕ} (x : Fin k → ℝ) (hli : LinearIndependent ℚ (radicalProduct x))
    (c : Finset (Fin k) → ℤ) (hc : c ≠ 0) : boundedCombination c x ≠ 0 := by
  intro h0
  apply hc
  have key := (Fintype.linearIndependent_iff.mp hli) (fun s => (c s : ℚ)) (by
    have : ∑ s, ((c s : ℚ)) • radicalProduct x s = boundedCombination c x := by
      unfold boundedCombination
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def]; push_cast; ring
    rw [this, h0])
  funext s
  exact_mod_cast key s

end OMA.X_mo_335706

open OMA.S_mo_335706 OMA.X_mo_335706 in
theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hli B
  set C : Set (Finset (Fin k) → ℤ) := {c | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)} with hCdef
  have hCfin : C.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro c hc
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro s
    exact abs_le.mp (hc.2 s)
  obtain ⟨δ0, hδ0, hδ0C⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ c ∈ C, δ0 ≤ |boundedCombination c root| := by
    rcases (hCfin.toFinset).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun c hc => ?_⟩
      have : c ∈ hCfin.toFinset := (Set.Finite.mem_toFinset hCfin).mpr hc
      rw [he] at this; exact absurd this (Finset.notMem_empty c)
    · obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image hCfin.toFinset
        (fun c => |boundedCombination c root|) hne
      have hc0' := (Set.Finite.mem_toFinset hCfin).mp hc0
      refine ⟨|boundedCombination c0 root|, abs_pos.mpr (comb_nonzero root hli c0 hc0'.1),
        fun c hc => hmin c ((Set.Finite.mem_toFinset hCfin).mpr hc)⟩
  let g : (Fin k → ℝ) → ℝ := fun x =>
    (B : ℝ) * ∑ s : Finset (Fin k), |radicalProduct x s - radicalProduct root s|
  have hg : Continuous g := by
    unfold g radicalProduct
    fun_prop
  obtain ⟨η, hη, hηg⟩ := Metric.continuous_iff.mp hg root (δ0 / 2) (by linarith)
  refine ⟨η, δ0 / 2, hη, by linarith, ?_⟩
  intro a ha c hc hcB
  set x : Fin k → ℝ := fun i => (a i : ℝ) with hx
  have hdist : dist x root < η := (dist_pi_lt_iff hη).mpr fun i => by
    rw [Real.dist_eq]; exact ha i
  have hgx := hηg x hdist
  have hgr : g root = 0 := by simp [g]
  rw [hgr, Real.dist_eq, sub_zero] at hgx
  have hdiff : |boundedCombination c x - boundedCombination c root| ≤ g x := by
    unfold boundedCombination
    rw [← Finset.sum_sub_distrib]
    calc |∑ s, ((c s : ℝ) * radicalProduct x s - (c s : ℝ) * radicalProduct root s)|
        ≤ ∑ s, |(c s : ℝ) * radicalProduct x s - (c s : ℝ) * radicalProduct root s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, (B : ℝ) * |radicalProduct x s - radicalProduct root s| := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have := hcB s
          rw [← Int.cast_abs]; exact_mod_cast this
      _ = g x := by simp only [g, Finset.mul_sum]
  have hc0 : δ0 ≤ |boundedCombination c root| := hδ0C c ⟨hc, hcB⟩
  have hgabs : |g x| < δ0 / 2 := hgx
  have := le_abs_self (g x)
  have h3 := abs_sub_abs_le_abs_sub (boundedCombination c root) (boundedCombination c x)
  rw [abs_sub_comm] at h3
  show δ0 / 2 ≤ |boundedCombination c x|
  linarith
