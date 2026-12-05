import OMAStatements.S_mo_71789

/-!
# Proof for MathOverflow 71789

Proves `OMA.S_mo_71789.main`: no `T1Space` topology on `AddCommGrpCat.{0}` makes the
object-sequence `fun n => F.obj n` of every `ℕ`-indexed direct system converge to its
colimit. The constant-object system `F` with `F.obj n = AddCommGrpCat.of ℤ` and zero
transition maps on strict steps has colimit `AddCommGrpCat.of PUnit`, forcing
`AddCommGrpCat.of ℤ = AddCommGrpCat.of PUnit` in any T₁ topology, contradicting `(0 : ℤ) ≠ 1`.
-/

open CategoryTheory Limits Filter

/-- No T₁ topology on `AddCommGrpCat.{0}` makes every sequential colimit a topological limit. -/
theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT hconv
  let : TopologicalSpace AddCommGrpCat.{0} := T
  have : T1Space AddCommGrpCat.{0} := hT
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit
  let F : ℕ ⥤ AddCommGrpCat.{0} :=
    { obj := fun _ => A
      map := fun {n m} _ => if n = m then 𝟙 A else 0
      map_id := fun n => by simp
      map_comp := fun {n m k} f g => by
        have hnm : n ≤ m := CategoryTheory.leOfHom f
        have hmk : m ≤ k := CategoryTheory.leOfHom g
        by_cases h1 : n = m <;> by_cases h2 : m = k
        · subst h1; subst h2; simp
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · have hnk : n ≠ k := by omega
          simp [h1, h2, hnk] }
  let c : Cocone F :=
    { pt := Z
      ι := { app := fun _ => 0, naturality := fun _ _ _ => by simp } }
  have hc : IsColimit c :=
    IsColimit.mk (fun _ => 0)
      (fun s n => by
        have h := s.ι.naturality (homOfLE (Nat.le_succ n))
        have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
        simpa [F, c, hne] using h)
      (fun _ m _ => by
        ext x
        cases x
        exact map_zero _)
  have hlim : Tendsto (fun _ : ℕ => A) atTop (nhds Z) := by
    simpa [F] using hconv F c hc
  have hAZ : A = Z := by
    by_contra hne
    obtain ⟨n, hn⟩ := (hlim.eventually (isOpen_compl_singleton.mem_nhds (Ne.symm hne))).exists
    exact hn rfl
  have hsub : Subsingleton A := by
    rw [hAZ]
    exact inferInstanceAs (Subsingleton PUnit)
  have heq : (0 : ℤ) = 1 := @Subsingleton.elim ℤ hsub 0 1
  norm_num at heq
