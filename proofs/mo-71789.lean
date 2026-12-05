import OMAStatements.S_mo_71789

namespace OMA.P_mo_71789

open OMA.S_mo_71789 CategoryTheory Limits Filter

theorem solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT1 hconv
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let P : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit
  let F : ℕ ⥤ AddCommGrpCat.{0} :=
    { obj := fun _ => Z
      map := fun {i j} _ => if i = j then 𝟙 Z else 0
      map_id := fun i => by simp
      map_comp := fun {i j k} f g => by
        have hij : i ≤ j := leOfHom f
        have hjk : j ≤ k := leOfHom g
        by_cases h1 : i = j
        · subst h1; simp
        · by_cases h2 : j = k
          · subst h2; simp [h1]
          · have h3 : i ≠ k := by omega
            simp [h1, h2, h3] }
  let c : Cocone F :=
    { pt := P
      ι :=
        { app := fun _ => 0
          naturality := fun _ _ _ => by simp } }
  have hc : IsColimit c :=
    { desc := fun _ => 0
      fac := fun s n => by
        have hle : n ≤ n + 1 := Nat.le_succ n
        have hnat := s.ι.naturality (homOfLE hle)
        have hmap : F.map (homOfLE hle) = 0 := by simp [F]
        rw [hmap, Limits.zero_comp] at hnat
        simpa using hnat
      uniq := fun s m _ => by
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx, map_zero, map_zero] }
  have htend : @Tendsto ℕ AddCommGrpCat.{0} (fun n => F.obj n) atTop (@nhds _ T P) :=
    hconv F c hc
  have hZneP : Z ≠ P := by
    intro heq
    have h01 : (0 : ℤ) ≠ 1 := zero_ne_one
    have hsub : Subsingleton Z := heq.symm ▸ (inferInstance : Subsingleton PUnit)
    exact h01 (Subsingleton.elim 0 1)
  have hclosed : @IsClosed _ T {Z} := @isClosed_singleton _ T hT1 Z
  have hopen : @IsOpen _ T ({Z}ᶜ) := hclosed.isOpen_compl
  have hmem : P ∈ ({Z}ᶜ : Set AddCommGrpCat.{0}) := by
    simp [Ne.symm hZneP]
  have hev := htend.eventually (@IsOpen.mem_nhds _ T _ _ hopen hmem)
  obtain ⟨n, hn⟩ := hev.exists
  exact hn rfl

end OMA.P_mo_71789

theorem OMA.solution : type_of% @OMA.S_mo_71789.main :=
  OMA.P_mo_71789.solution
