import OMAStatements.S_arxiv_2103_09177

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd herm_mem herm_min hchosen
  dsimp only
  set best := sInf (range risk)
  have hne_c : ∀ r, (risk '' classes r).Nonempty := fun r => ⟨risk (erm r), erm r, herm_mem r, rfl⟩
  have hbdd_c : ∀ r, BddBelow (risk '' classes r) := fun r =>
    hbdd.mono (by rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩)
  have hbest_le : ∀ r, best ≤ sInf (risk '' classes r) := fun r =>
    csInf_le_csInf hbdd (hne_c r) (by rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩)
  constructor
  · intro hdev
    have hpen_nn : ∀ r, 0 ≤ penalty r := fun r =>
      le_trans (abs_nonneg _) (hdev r (erm r) (herm_mem r))
    refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hle_inf : risk (erm chosen) ≤ sInf (risk '' classes r) + 2 * penalty r := by
      have h1 : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
        refine le_csInf (hne_c r) ?_
        rintro _ ⟨f, hf, rfl⟩
        have hdc := abs_le.mp (hdev chosen (erm chosen) (herm_mem chosen))
        have hdf := abs_le.mp (hdev r f hf)
        have hch := hchosen r
        have her := herm_min r f hf
        linarith
      linarith
    linarith
  · intro hmono_c hmono_p opt hopt_mem hopt_min hdev
    have hpen_nn : ∀ r, 0 ≤ penalty r := fun r => by
      have h := (hdev r (opt r) (hopt_mem r)).1
      linarith
    have hinf_eq : ∀ r, sInf (risk '' classes r) = risk (opt r) := fun r =>
      le_antisymm (csInf_le (hbdd_c r) ⟨opt r, hopt_mem r, rfl⟩)
        (le_csInf (hne_c r) (by rintro _ ⟨f, hf, rfl⟩; exact hopt_min r f hf))
    refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [hinf_eq r]
    have hch := hchosen r
    have her := herm_min r (opt r) (hopt_mem r)
    rcases le_total chosen r with hcr | hrc
    · have hmem : erm chosen ∈ classes r := hmono_c hcr (herm_mem chosen)
      have h1 := (hdev r (erm chosen) hmem).1
      have hp0 := hpen_nn chosen
      have hpr := hpen_nn r
      linarith
    · have hmem : opt r ∈ classes chosen := hmono_c hrc (hopt_mem r)
      have h1 := (hdev chosen (erm chosen) (herm_mem chosen)).1
      have h2 := (hdev chosen (opt r) hmem).2
      have hec := herm_min chosen (opt chosen) (hopt_mem chosen)
      have hrc' := hopt_min chosen (opt r) hmem
      have hpr := hpen_nn r
      linarith
