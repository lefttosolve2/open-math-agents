import OMAStatements.S_arxiv_2607_19172

open OMA.S_arxiv_2607_19172

private theorem leftMulApply {F S : Type} [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b))
    (a b : S) : leftMul h a b = a * b := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  dsimp only
  have hleft : (∀ b, A.comp (leftMul h b) ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
    constructor
    · intro H
      obtain ⟨a, ha⟩ := H 1
      have ha' : A = leftMul h a := by
        ext x
        simpa [leftMulApply] using (LinearMap.congr_fun ha x).symm
      refine ⟨a, ha', ?_⟩
      intro b c
      obtain ⟨d, hd⟩ := H b
      rw [ha'] at hd
      have e := LinearMap.congr_fun hd 1
      simp [leftMulApply] at e
      simpa [leftMulApply, e] using (LinearMap.congr_fun hd c).symm
    · rintro ⟨a, rfl, H⟩ b
      refine ⟨a * b, ?_⟩
      ext c
      simpa [leftMulApply] using (H b c).symm
  have hmiddle : (∀ b, (leftMul h b).comp A ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
    constructor
    · intro H
      obtain ⟨a, ha⟩ := H 1
      have ha' : A = leftMul h a := by
        ext x
        simpa [leftMulApply] using (LinearMap.congr_fun ha x).symm
      refine ⟨a, ha', ?_⟩
      intro b c
      obtain ⟨d, hd⟩ := H b
      rw [ha'] at hd
      have e := LinearMap.congr_fun hd 1
      simp [leftMulApply] at e
      simpa [leftMulApply, e] using (LinearMap.congr_fun hd c).symm
    · rintro ⟨a, rfl, H⟩ b
      refine ⟨b * a, ?_⟩
      ext c
      simpa [leftMulApply] using (H b c).symm
  have hright : (∀ b, A.comp (leftMul h b) = (leftMul h b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
    constructor
    · intro H
      have e (b : S) : A b = b * A 1 := by
        simpa [leftMulApply] using LinearMap.congr_fun (H b) 1
      refine ⟨A 1, e, ?_⟩
      intro b c
      have he := LinearMap.congr_fun (H b) c
      change A (b * c) = b * A c at he
      rw [e (b * c), e c] at he
      exact he.symm
    · rintro ⟨a, e, H⟩ b
      ext c
      simpa only [LinearMap.comp_apply, leftMulApply, e] using (H b c).symm
  refine ⟨hleft, hmiddle, hright, ?_⟩
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨a, ha, al⟩ := hleft.mp hl
    obtain ⟨d, hd, ar⟩ := hright.mp hr
    have e : d = a := by simpa [ha, leftMulApply] using (hd 1).symm
    subst d
    have ac (b : S) : a * b = b * a := by simpa [ha, leftMulApply] using hd b
    refine ⟨a, ha, ac, al, ?_, ar⟩
    intro b c
    calc
      b * (a * c) = b * (c * a) := by rw [ac c]
      _ = (b * c) * a := ar b c
      _ = a * (b * c) := (ac _).symm
      _ = (a * b) * c := al b c
      _ = (b * a) * c := by rw [ac b]
  · rintro ⟨a, ha, ac, al, _, ar⟩
    exact ⟨hleft.mpr ⟨a, ha, al⟩, hright.mpr ⟨a, by simpa [ha, leftMulApply], ar⟩⟩
