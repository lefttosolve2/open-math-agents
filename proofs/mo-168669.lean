import OMAStatements.S_mo_168669
open OMA.S_mo_168669
namespace OMAAux_S_mo_168669

theorem main_aux : IsConnected pos ∧ IsConnected neg ∧ Disjoint pos neg ∧
  pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1}  := by
  have hp : pos = (fun t : ℝ => (Real.sqrt (1 + t^2), t)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [pos, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      rw [show 1 + y^2 = x^2 by linarith, Real.sqrt_sq hx.le]
    · rintro ⟨t, rfl, rfl⟩
      have h0 : (0:ℝ) < 1 + t^2 := by positivity
      refine ⟨?_, Real.sqrt_pos.mpr h0⟩
      rw [Real.sq_sqrt h0.le]; ring
  have hn : neg = (fun t : ℝ => (-Real.sqrt (1 + t^2), t)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [neg, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      rw [show 1 + y^2 = (-x)^2 by rw [neg_sq]; linarith, Real.sqrt_sq (by linarith), neg_neg]
    · rintro ⟨t, rfl, rfl⟩
      have h0 : (0:ℝ) < 1 + t^2 := by positivity
      refine ⟨?_, neg_neg_of_pos (Real.sqrt_pos.mpr h0)⟩
      rw [neg_sq, Real.sq_sqrt h0.le]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp]
    exact isConnected_univ.image _ (by fun_prop)
  · rw [hn]
    exact isConnected_univ.image _ (by fun_prop)
  · rw [Set.disjoint_left]
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  · ext p
    simp only [pos, neg, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy 0 p.1 with h1 | h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · rw [← h1] at h; nlinarith [sq_nonneg p.2]
      · exact Or.inr ⟨h, h1⟩
end OMAAux_S_mo_168669

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by exact @OMAAux_S_mo_168669.main_aux
