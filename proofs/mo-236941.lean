import OMAStatements.S_mo_236941

theorem OMA.solution : type_of% @OMA.S_mo_236941.main := by
  intro G _ S H K h _ _
  dsimp only
  let p := Subgroup.quotientMapOfLE h
  have hp_smul : ∀ (g : G) (a : G ⧸ H), p (g • a) = g • p a := by
    intro g a
    induction a using QuotientGroup.induction_on with
    | H x => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Surjective
    intro y
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨QuotientGroup.mk x, rfl⟩
  · -- 1-Lipschitz
    rintro r a b ⟨w, hlen, hmem, hact⟩
    refine ⟨w, hlen, hmem, ?_⟩
    rw [← hp_smul, hact]
  · -- Quasi-isometry ↔ bounded fiber diameter
    constructor
    · rintro ⟨A, B, _, hqi⟩
      refine ⟨B, fun a b hab => ?_⟩
      have h0 : OMA.S_mo_236941.Reach S K 0 (p a) (p b) :=
        ⟨[], by simp, by simp, by simpa [p] using hab⟩
      have hB := hqi 0 a b h0
      simpa using hB
    · rintro ⟨D, hD⟩
      refine ⟨1, D, le_refl 1, fun r a b hr => ?_⟩
      rcases hr with ⟨w, hwlen, hwmem, hwact⟩
      have hsame : p (w.prod • a) = p b := by
        rw [hp_smul, hwact]
      obtain ⟨u, hulen, humem, huact⟩ := hD (w.prod • a) b hsame
      refine ⟨u ++ w, ?_, ?_, ?_⟩
      · simp only [List.length_append]
        omega
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact humem s hs
        · exact hwmem s hs
      · rw [List.prod_append, mul_smul, huact]
