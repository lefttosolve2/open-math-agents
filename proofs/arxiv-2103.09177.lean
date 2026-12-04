import OMAStatements.S_arxiv_2103_09177

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd herm_mem herm_min hchosen
  dsimp only
  set best := sInf (range risk)
  have hne_i : (range fun r : ι => sInf (risk '' classes r) - best + 2 * penalty r).Nonempty :=
    ⟨_, ⟨chosen, rfl⟩⟩
  have hne_i3 : (range fun r : ι => sInf (risk '' classes r) - best + 3 * penalty r).Nonempty :=
    ⟨_, ⟨chosen, rfl⟩⟩
  constructor
  · intro hdev
    refine le_csInf hne_i ?_
    rintro _ ⟨r, rfl⟩
    have hne_r : (risk '' classes r).Nonempty := ⟨risk (erm r), ⟨erm r, herm_mem r, rfl⟩⟩
    have h_rc : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
      refine le_csInf hne_r ?_
      rintro _ ⟨f, hf, rfl⟩
      have h1 := abs_le.mp (hdev chosen (erm chosen) (herm_mem chosen))
      have h2 := hchosen r
      have h3 := herm_min r f hf
      have h4 := abs_le.mp (hdev r f hf)
      linarith
    linarith
  · intro hmonoC hmonoP opt hopt_mem hopt_min hbern
    refine le_csInf hne_i3 ?_
    rintro _ ⟨r, rfl⟩
    dsimp only
    have hne_r : (risk '' classes r).Nonempty := ⟨risk (opt r), ⟨opt r, hopt_mem r, rfl⟩⟩
    have hinf_r : sInf (risk '' classes r) = risk (opt r) := by
      apply le_antisymm
      · exact csInf_le (hbdd.mono (image_subset_range _ _)) ⟨opt r, hopt_mem r, rfl⟩
      · refine le_csInf hne_r ?_
        rintro _ ⟨f, hf, rfl⟩
        exact hopt_min r f hf
    rw [hinf_r]
    have hpen_nonneg : ∀ s : ι, 0 ≤ penalty s := by
      intro s
      have h := (hbern s (opt s) (hopt_mem s)).1
      linarith
    rcases le_total chosen r with hcr | hrc
    · have hmem : erm chosen ∈ classes r := hmonoC hcr (herm_mem chosen)
      have h1 := (hbern r (erm chosen) hmem).1
      have h2 := hchosen r
      have h3 := herm_min r (opt r) (hopt_mem r)
      have h4 := hpen_nonneg chosen
      have h5 := hpen_nonneg r
      linarith
    · have hmem : opt r ∈ classes chosen := hmonoC hrc (hopt_mem r)
      have h1 := (hbern chosen (erm chosen) (herm_mem chosen)).1
      have h2 := (hbern chosen (opt r) hmem).2
      have h3 := herm_min chosen (opt chosen) (hopt_mem chosen)
      have h4 := hopt_min chosen (erm chosen) (herm_mem chosen)
      have h5 := hchosen r
      have h6 := herm_min r (opt r) (hopt_mem r)
      have h7 := hpen_nonneg r
      linarith
