import OMAStatements.S_mo_385590

theorem OMA.solution : type_of% @OMA.S_mo_385590.main := by
  classical
  intro X Y _ _ _ _ Φ ψ hψ u
  apply le_antisymm
  · refine iSup_le fun f => ?_
    by_cases h : ψ (Φ f) = ⊤
    · simp [h]
    · let g : {y : Y // y ∈ Set.range Φ ∧ ψ y ≠ ⊤} := ⟨Φ f, ⟨⟨f, rfl⟩, h⟩⟩
      have hf : ((u f : ℝ) : EReal) ≤
          ⨆ v : {v : X // Φ v = g.val}, ((u v.val : ℝ) : EReal) :=
        le_iSup (fun v : {v : X // Φ v = g.val} => ((u v.val : ℝ) : EReal)) ⟨f, rfl⟩
      exact (EReal.sub_le_sub hf (le_refl (ψ g.val))).trans
        (le_iSup (fun y : {y : Y // y ∈ Set.range Φ ∧ ψ y ≠ ⊤} =>
          (⨆ v : {v : X // Φ v = y.val}, ((u v.val : ℝ) : EReal)) - ψ y.val) g)
  · refine iSup_le fun g => ?_
    have hbot := hψ g.val
    have htop := g.property.2
    refine (EReal.sub_le_iff_le_add (Or.inl hbot) (Or.inl htop)).2 (iSup_le fun f => ?_)
    have hf : ((u f.val : ℝ) : EReal) - ψ g.val ≤
        ⨆ x : X, ((u x : ℝ) : EReal) - ψ (Φ x) := by
      calc
        ((u f.val : ℝ) : EReal) - ψ g.val = ((u f.val : ℝ) : EReal) - ψ (Φ f.val) :=
          congrArg (fun y : Y => ((u f.val : ℝ) : EReal) - ψ y) f.property.symm
        _ ≤ _ := le_iSup (fun x : X => ((u x : ℝ) : EReal) - ψ (Φ x)) f.val
    exact (EReal.sub_le_iff_le_add (Or.inl hbot) (Or.inl htop)).1 hf
