import OMAStatements.S_arxiv_2103_09177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by

  intro F ι _ classes risk empirical penalty erm chosen hbdd hmem herm hsel
  intro best
  refine ⟨?_, ?_⟩
  · intro hdev
    apply le_csInf ⟨_, Set.mem_range_self chosen⟩
    rintro _ ⟨r, rfl⟩
    have key : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
      apply le_csInf ⟨_, Set.mem_image_of_mem _ (hmem r)⟩
      rintro _ ⟨f, hf, rfl⟩
      have h1 := abs_le.mp (hdev chosen (erm chosen) (hmem chosen))
      have h2 := abs_le.mp (hdev r f hf)
      have h3 := hsel r
      have h4 := herm r f hf
      linarith [h1.1, h1.2, h2.1, h2.2]
    show risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 2 * penalty r
    linarith
  · intro hmc hmp opt hopt hoptmin hdev
    apply le_csInf ⟨_, Set.mem_range_self chosen⟩
    rintro _ ⟨r, rfl⟩
    have key : risk (erm chosen) - 3 * penalty r ≤ sInf (risk '' classes r) := by
      apply le_csInf ⟨_, Set.mem_image_of_mem _ (hmem r)⟩
      rintro _ ⟨f, hf, rfl⟩
      have hpr : 0 ≤ penalty r := by
        have := (hdev r (opt r) (hopt r)).1
        linarith
      have hpc : 0 ≤ penalty chosen := by
        have := (hdev chosen (opt chosen) (hopt chosen)).1
        linarith
      have hf' := hoptmin r f hf
      have h3 := hsel r
      have h4 := herm r (opt r) (hopt r)
      rcases le_total chosen r with hcr | hrc
      · have hmemr : erm chosen ∈ classes r := hmc hcr (hmem chosen)
        have h1 := (hdev r (erm chosen) hmemr).1
        linarith
      · have hmemc : opt r ∈ classes chosen := hmc hrc (hopt r)
        have h1 := (hdev chosen (erm chosen) (hmem chosen)).1
        have h2 := (hdev chosen (opt r) hmemc).2
        have h5 := herm chosen (opt chosen) (hopt chosen)
        have h6 := hoptmin chosen (opt r) hmemc
        linarith
    show risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 3 * penalty r
    linarith
