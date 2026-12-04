import OMAStatements.S_mo_424268

open CategoryTheory HomologicalComplex
theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro interchange
  let M := ModuleCat.of ℤ ℤ
  let d (i : ℤ) : M ⟶ M := if i=0 then 𝟙 M else 0
  let A : CochainComplex (ModuleCat ℤ) ℤ := CochainComplex.of (fun _ => M) d (by
    intro i; by_cases hi : i=0 <;> simp [d,hi])
  let B : CochainComplex (ModuleCat ℤ) ℤ := CochainComplex.of (fun _ => M) (fun _ => 0) (by simp)
  let a (i j : ℤ) : A.X i ⟶ B.X j := if i=1 ∧ j=0 then 𝟙 M else 0
  let b (i j : ℤ) : B.X i ⟶ B.X j := if i=0 ∧ j=(-1) then 𝟙 M else 0
  let f := Homotopy.nullHomotopicMap a
  let g := Homotopy.nullHomotopicMap b
  let α : Homotopy f 0 := Homotopy.nullHomotopy a (by
    intro i j hn
    dsimp [a]; split_ifs with H
    · obtain ⟨rfl,rfl⟩ := H; exact False.elim (hn rfl)
    · rfl)
  let β : Homotopy g 0 := Homotopy.nullHomotopy b (by
    intro i j hn
    dsimp [b]; split_ifs with H
    · obtain ⟨rfl,rfl⟩ := H; exact False.elim (hn (by decide))
    · rfl)
  have f0 : f.f 0=𝟙 M := by
    rw [show f.f 0 = _ from Homotopy.nullHomotopicMap_f (k₂ := (-1:ℤ)) (k₀ := (1:ℤ)) (by decide) (by decide) a]
    simp [A,B,a,CochainComplex.of.d,d]
  have gm : g.f (-1)=0 := by
    rw [show g.f (-1) = _ from Homotopy.nullHomotopicMap_f (k₂ := (-2:ℤ)) (k₀ := (0:ℤ)) (by decide) (by decide) b]
    simp [B,b,CochainComplex.of.d]
  have e := congrArg (fun h => h.hom 0 (-1)) (interchange A B B f 0 g 0 α β)
  change a 0 (-1) ≫ g.f (-1) + 0 ≫ b 0 (-1) = f.f 0 ≫ b 0 (-1) + a 0 (-1) ≫ 0 at e
  rw [f0,gm] at e
  have val := congrArg (fun t : A.X 0 ⟶ B.X (-1) => t (1:ℤ)) e
  exact (by decide : (0:ℤ)≠1) val
