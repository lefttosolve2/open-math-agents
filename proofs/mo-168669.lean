import OMAStatements.S_mo_168669

open OMA.S_mo_168669

namespace OMA.P_mo_168669

theorem pos_eq : pos = Set.range (fun y : ℝ => ((Real.sqrt (1 + y ^ 2), y) : ℝ × ℝ)) := by
  ext ⟨a, b⟩
  simp only [pos, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨b, ?_, rfl⟩
    have : 1 + b ^ 2 = a ^ 2 := by linarith
    rw [this, Real.sqrt_sq ha.le]
  · rintro ⟨y, h1, rfl⟩
    have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
    subst h1
    exact ⟨by rw [Real.sq_sqrt hp.le]; ring, Real.sqrt_pos.mpr hp⟩

theorem neg_eq : neg = Set.range (fun y : ℝ => ((-Real.sqrt (1 + y ^ 2), y) : ℝ × ℝ)) := by
  ext ⟨a, b⟩
  simp only [neg, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨b, ?_, rfl⟩
    have : 1 + b ^ 2 = (-a) ^ 2 := by linarith
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  · rintro ⟨y, h1, rfl⟩
    have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
    subst h1
    exact ⟨by rw [neg_sq, Real.sq_sqrt hp.le]; ring, by
      have := Real.sqrt_pos.mpr hp
      linarith⟩

end OMA.P_mo_168669

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OMA.P_mo_168669.pos_eq]
    exact isConnected_range (by fun_prop)
  · rw [OMA.P_mo_168669.neg_eq]
    exact isConnected_range (by fun_prop)
  · rw [Set.disjoint_left]
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  · ext ⟨a, b⟩
    simp only [pos, neg, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy a 0 with ha | ha | ha
      · exact Or.inr ⟨h, ha⟩
      · subst ha
        nlinarith [sq_nonneg b]
      · exact Or.inl ⟨h, ha⟩
