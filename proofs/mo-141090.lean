import OMAStatements.S_mo_141090

-- Problem: The condition of maximality in branching rules of SO group representations
-- Upstream: formal-conjectures statements/mo-141090.lean:0 (declaration OMA.S_mo_141090.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  constructor
  · intro n m hn hnonneg _hmono
    have hchar : ∀ s : ℤ, OMA.S_mo_141090.branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      intro s
      constructor
      · intro hs
        dsimp only [OMA.S_mo_141090.branches] at hs
        have h0 := hs.1 0 (by omega)
        simp only [↓reduceIte, zero_add] at h0
        refine ⟨by omega, by omega, ?_⟩
        intro i hi2 hin
        have hne : i - 1 ≠ 0 := by omega
        have hadd : i - 1 + 1 = i := by omega
        have hj := hs.1 (i - 1) (by omega)
        simp only [hne, ↓reduceIte, hadd] at hj
        have hni := hnonneg i hin
        omega
      · intro ⟨h1, h0, hzero⟩
        dsimp only [OMA.S_mo_141090.branches]
        constructor
        · intro i hi
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte, zero_add]
            omega
          · simp only [hi0, ↓reduceIte]
            have hmi : 0 ≤ m i := hnonneg i (by omega)
            have hmi1 : m (i + 1) = 0 := hzero (i + 1) (by omega) hi
            omega
        · have hne : n - 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, abs_zero]
          exact hnonneg (n - 1) (by omega)
    refine ⟨hchar, ?_⟩
    intro s hs
    have hs' := (hchar s).mp hs
    constructor
    · constructor
      · intro hmin
        have hm1 : OMA.S_mo_141090.branches n m (m 1) :=
          (hchar (m 1)).mpr ⟨le_rfl, by omega, hs'.2.2⟩
        have hle := hmin (m 1) hm1
        omega
      · intro heq t ht
        have ht' := (hchar t).mp ht
        omega
    · constructor
      · intro hmax
        have hm0 : OMA.S_mo_141090.branches n m (m 0) :=
          (hchar (m 0)).mpr ⟨by omega, le_rfl, hs'.2.2⟩
        have hle := hmax (m 0) hm0
        omega
      · intro heq t ht
        have ht' := (hchar t).mp ht
        omega
  · intro m s
    dsimp only [OMA.S_mo_141090.branches]
    simp only [Nat.sub_self, ↓reduceIte, ge_iff_le]
    constructor
    · intro ⟨_, h⟩
      exact abs_le.mp h
    · intro h
      exact ⟨fun i hi => by omega, abs_le.mpr h⟩
