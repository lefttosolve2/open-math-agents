import OMAStatements.S_arxiv_2409_17454

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17454.main := by
  intro G _ p i hp hG hS
  refine ⟨fun H => ⟨hG.to_subgroup H, fun a b => ?_⟩, fun a b => ?_⟩
  · have := hS a b
    constructor
    · intro h
      have h' : ((a : G) * b) ^ (p ^ i) = 1 := by
        have := congrArg Subtype.val h; simpa using this
      have := this.mp h'
      ext; simpa using this
    · intro h
      have h' : (a : G) ^ (p ^ i) * (b : G) ^ (p ^ i) = 1 := by
        have := congrArg Subtype.val h; simpa using this
      have := this.mpr h'
      ext; simpa using this
  · unfold OMA.S_arxiv_2409_17454.comm
    rw [hS a⁻¹ (b⁻¹ * a * b)]
    have hc : (b⁻¹ * a * b) ^ (p ^ i) = b⁻¹ * a ^ (p ^ i) * b := by
      have := conj_pow (a := b⁻¹) (b := a) (i := p ^ i)
      simpa using this
    rw [hc, inv_pow]
