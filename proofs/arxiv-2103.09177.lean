import OMAStatements.S_arxiv_2103_09177

namespace OMA.P_arxiv_2103_09177

open OMA.S_arxiv_2103_09177 Set

theorem solution : ∀ (F ι : Type) [LinearOrder ι] (classes : ι → Set F)
    (risk empirical : F → ℝ) (penalty : ι → ℝ) (erm : ι → F) (chosen : ι),
    BddBelow (range risk) →
    (∀ r, erm r ∈ classes r) →
    (∀ r f, f ∈ classes r → empirical (erm r) ≤ empirical f) →
    (∀ r, empirical (erm chosen) + penalty chosen ≤ empirical (erm r) + penalty r) →
    let best := sInf (range risk)
    ((∀ r f, f ∈ classes r → |risk f - empirical f| ≤ penalty r) →
      risk (erm chosen) - best ≤
        sInf (range fun r => sInf (risk '' classes r) - best + 2 * penalty r)) ∧
    (Monotone classes → Monotone penalty → ∀ opt : ι → F,
      (∀ r, opt r ∈ classes r) →
      (∀ r f, f ∈ classes r → risk (opt r) ≤ risk f) →
      (∀ r f, f ∈ classes r →
        risk f - risk (opt r) - 2 * (empirical f - empirical (opt r)) ≤ 2 * penalty r / 7 ∧
        empirical f - empirical (opt r) - 2 * (risk f - risk (opt r)) ≤ 2 * penalty r / 7) →
      risk (erm chosen) - best ≤
        sInf (range fun r => sInf (risk '' classes r) - best + 3 * penalty r)) := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd herm_mem herm_min hchosen
  dsimp only
  set best := sInf (range risk)
  have hnonempty_img : ∀ r, (risk '' classes r).Nonempty := fun r =>
    ⟨risk (erm r), erm r, herm_mem r, rfl⟩
  have hbdd_img : ∀ r, BddBelow (risk '' classes r) := fun r =>
    hbdd.mono (image_subset_range risk (classes r))
  constructor
  · intro hdev
    have hstep : ∀ r, risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 2 * penalty r := by
      intro r
      have h1 : risk (erm chosen) - empirical (erm chosen) ≤ penalty chosen :=
        (abs_le.mp (hdev chosen (erm chosen) (herm_mem chosen))).2
      have hle_f : ∀ f ∈ classes r, risk (erm chosen) - 2 * penalty r ≤ risk f := by
        intro f hf
        have h2 : empirical f - risk f ≤ penalty r := by
          have := (abs_le.mp (hdev r f hf)).1
          linarith
        have h3 : empirical (erm r) ≤ empirical f := herm_min r f hf
        have h4 : empirical (erm chosen) + penalty chosen ≤ empirical (erm r) + penalty r :=
          hchosen r
        linarith
      have hle_inf : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) :=
        le_csInf (hnonempty_img r) (by rintro _ ⟨f, hf, rfl⟩; exact hle_f f hf)
      linarith
    exact le_csInf ⟨_, chosen, rfl⟩ (by rintro _ ⟨r, rfl⟩; exact hstep r)
  · intro hmono_c hmono_p opt hopt_mem hopt_min hbern
    have hinf_eq : ∀ r, sInf (risk '' classes r) = risk (opt r) := by
      intro r
      apply le_antisymm
      · exact csInf_le (hbdd_img r) ⟨opt r, hopt_mem r, rfl⟩
      · exact le_csInf (hnonempty_img r) (by rintro _ ⟨f, hf, rfl⟩; exact hopt_min r f hf)
    have hpen_nn : ∀ r, 0 ≤ penalty r := by
      intro r
      have h := (hbern r (opt r) (hopt_mem r)).1
      linarith
    have hstep : ∀ r, risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 3 * penalty r := by
      intro r
      rw [hinf_eq r]
      have hchoose_opt : empirical (erm chosen) + penalty chosen ≤ empirical (opt r) + penalty r :=
        le_trans (hchosen r) (by linarith [herm_min r (opt r) (hopt_mem r)])
      rcases le_total chosen r with hcr | hrc
      · have herm_in_r : erm chosen ∈ classes r := hmono_c hcr (herm_mem chosen)
        have h1 := (hbern r (erm chosen) herm_in_r).1
        have hpc : 0 ≤ penalty chosen := hpen_nn chosen
        have hpr : 0 ≤ penalty r := hpen_nn r
        linarith
      · have hopt_in_c : opt r ∈ classes chosen := hmono_c hrc (hopt_mem r)
        have h1 := (hbern chosen (erm chosen) (herm_mem chosen)).1
        have h2 := (hbern chosen (opt r) hopt_in_c).2
        have h3 : empirical (erm chosen) ≤ empirical (opt chosen) :=
          herm_min chosen (opt chosen) (hopt_mem chosen)
        have h4 : risk (opt chosen) ≤ risk (opt r) := hopt_min chosen (opt r) hopt_in_c
        have hpr : 0 ≤ penalty r := hpen_nn r
        linarith
    exact le_csInf ⟨_, chosen, rfl⟩ (by rintro _ ⟨r, rfl⟩; exact hstep r)

end OMA.P_arxiv_2103_09177

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := OMA.P_arxiv_2103_09177.solution
