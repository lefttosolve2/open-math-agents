import OMAStatements.S_mo_501482

open OMA.S_mo_501482

namespace OMA.P_mo_501482
end OMA.P_mo_501482

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · unfold Monotone; decide
  · refine ⟨rfl, fun b => (b, false), fun d => ((d, false), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection; decide
    · unfold GaloisConnection; decide
    · funext b; cases b <;> rfl
  · refine ⟨rfl, fun b => (false, b), fun d => ((false, d), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection; decide
    · unfold GaloisConnection; decide
    · funext b; cases b <;> rfl
  · rintro ⟨-, l, r, hl, hr, h⟩
    have h1 : ((true, true) : Bool × Bool) ≤ l (true, true) := (hl _ _).1 le_rfl
    have h2 : r (true, true) ≤ ((true, true), false) := (hr _ _).2 le_rfl
    have h3 := congrFun h (true, true)
    simp only [Function.comp, id] at h3
    generalize l (true, true) = x at h1 h3
    generalize r (true, true) = y at h2 h3
    obtain ⟨a, b⟩ := x
    obtain ⟨⟨c, d⟩, e⟩ := y
    revert h1 h2 h3
    revert a b c d e
    decide
