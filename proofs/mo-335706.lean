import OMAStatements.S_mo_335706
import Mathlib

/-- A finite family of positive reals has a positive common lower bound. -/
theorem OMA.aux_pos_lower {ι : Type*} (F : Finset ι) (v : ι → ℝ) (h : ∀ c ∈ F, 0 < v c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ F, δ ≤ v c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hδs⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    refine ⟨min δ (v a), lt_min hδ (h a (Finset.mem_insert_self a s)), ?_⟩
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hδs c hc)

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p hinj hprime root hli B
  classical
  -- the finite set of admissible nonzero coefficient vectors
  set F : Finset (Finset (Fin k) → ℤ) :=
    (Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B).filter (fun c => c ≠ 0) with hF
  have hmem : ∀ c : Finset (Fin k) → ℤ, c ≠ 0 → (∀ s, |c s| ≤ (B : ℤ)) → c ∈ F := by
    intro c hc hb
    rw [hF, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun s => Finset.mem_Icc.2 (abs_le.1 (hb s)), hc⟩
  -- nonvanishing at the true radicals, from the linear independence hypothesis
  have hne : ∀ c ∈ F, 0 < |OMA.S_mo_335706.boundedCombination c root| / 2 := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_filter.1 hc).2
    have hval : OMA.S_mo_335706.boundedCombination c root ≠ 0 := by
      intro h0
      apply hc0
      have hli' := Fintype.linearIndependent_iff.1 hli (fun s => (c s : ℚ)) (by
        rw [← h0]
        unfold OMA.S_mo_335706.boundedCombination
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Rat.smul_def]
        push_cast
        rfl)
      funext s
      have hs := hli' s
      exact_mod_cast hs
    have : 0 < |OMA.S_mo_335706.boundedCombination c root| := abs_pos.2 hval
    linarith
  -- continuity of the combination in the point
  have hcont : ∀ c : Finset (Fin k) → ℤ,
      Continuous (fun x : Fin k → ℝ => |OMA.S_mo_335706.boundedCombination c x|) := by
    intro c
    unfold OMA.S_mo_335706.boundedCombination OMA.S_mo_335706.radicalProduct
    fun_prop
  obtain ⟨δ, hδ, hδF⟩ := OMA.aux_pos_lower F
    (fun c => |OMA.S_mo_335706.boundedCombination c root| / 2) hne
  have hev : ∀ᶠ x in nhds root, ∀ c ∈ F,
      |OMA.S_mo_335706.boundedCombination c root| / 2
        < |OMA.S_mo_335706.boundedCombination c x| := by
    rw [Filter.eventually_all_finset]
    intro c hc
    have hpos := hne c hc
    exact ((hcont c).continuousAt.tendsto).eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, δ, hε, hδ, ?_⟩
  intro a ha c hc hb
  have hd : dist (fun i => (a i : ℝ)) root < ε :=
    (dist_pi_lt_iff hε).2 fun i => by
      rw [Real.dist_eq]
      exact ha i
  exact le_of_lt (lt_of_le_of_lt (hδF c (hmem c hc hb)) (hεx hd c (hmem c hc hb)))
