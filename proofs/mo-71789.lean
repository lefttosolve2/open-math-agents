import OMAStatements.S_mo_71789

open CategoryTheory Limits Filter

theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT h
  let _ := T
  let _ := hT
  let A := AddCommGrpCat.of ℤ
  let F : ℕ ⥤ AddCommGrpCat.{0} :=
    { obj := fun _ => A
      map := fun {i j} _ => if i = j then 𝟙 A else 0
      map_id := by simp
      map_comp := by
        intro i j k f g
        have hf := leOfHom f
        have hg := leOfHom g
        by_cases h₁ : i = j <;> by_cases h₂ : j = k
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₂, h₂.symm ▸ h₁]
        · have h₃ : i ≠ k := by omega
          simp [h₁, h₂, h₃] }
  let Z := AddCommGrpCat.of PUnit
  let c : Cocone F :=
    { pt := Z
      ι := { app := fun _ => 0, naturality := by simp } }
  have hcol : IsColimit c := by
    refine ⟨fun s => 0, ?_, ?_⟩
    · intro s i
      have hi := s.w (homOfLE (Nat.le_succ i))
      change (if i = i + 1 then 𝟙 A else 0) ≫ s.ι.app (i + 1) = s.ι.app i at hi
      simpa [c] using hi
    · intro s m _
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
  have ha : A = Z := tendsto_const_nhds_iff.mp (h F c hcol)
  have hz : Subsingleton ℤ := by
    change Subsingleton A
    rw [ha]
    exact inferInstanceAs (Subsingleton PUnit)
  exact Int.one_ne_zero (Subsingleton.elim 1 0)
