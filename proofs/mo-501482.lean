import OMAStatements.S_mo_501482

open OMA.S_mo_501482

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  let f (x : Bool × Bool) := (x, x.1 && x.2)
  refine ⟨f, by decide, ?_, ?_, ?_⟩
  · exact ⟨rfl, fun b => (b, false), fun b => ((b, false), false),
      by unfold GaloisConnection; decide, by unfold GaloisConnection; decide, by funext b; cases b <;> rfl⟩
  · exact ⟨rfl, fun b => (false, b), fun b => ((false, b), false),
      by unfold GaloisConnection; decide, by unfold GaloisConnection; decide, by funext b; cases b <;> rfl⟩
  · rintro ⟨_, l, r, hl, hr, he⟩
    let p := (true, true)
    have hlp : l p = p := le_antisymm ((hl p p).2 le_rfl) ((hl p (l p)).1 le_rfl)
    have hrp : r p ≤ (p, false) := (hr p (p, false)).2 le_rfl
    have h := congrFun he p
    change f (l p) = r p at h
    rw [hlp] at h
    rw [← h] at hrp
    exact (by decide : ¬ ((p, true) ≤ (p, false))) hrp
