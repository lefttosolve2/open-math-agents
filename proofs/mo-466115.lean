import OMAStatements.S_mo_466115

open OMA.S_mo_466115

namespace OMA.X_mo_466115

def twist : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (3*i))

def untwist : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (2*i))

def label : Face ≃ Face :=
  ⟨twist, untwist, by decide, by decide⟩

def opposite : Face ≃ Face :=
  ⟨fun p => (!p.1, p.2), fun p => (!p.1, p.2), by decide, by decide⟩

def center : Face ≃ Face := label.trans opposite

def moveEquiv : Position ≃* Position :=
  { label.permCongr with
    map_mul' := by
      intro x y
      apply Equiv.ext
      intro p
      change label (x (y (label.symm p))) =
        label (x (label.symm (label (y (label.symm p)))))
      rw [Equiv.symm_apply_apply] }

theorem turn_compat (c : Face) :
    moveEquiv (turn c) = (turn (center c)) ^ 2 := by
  apply Equiv.ext
  intro p
  exact (show ∀ c p : Face, moveEquiv (turn c) p = ((turn (center c)) ^ 2) p from by
    decide +kernel) c p

theorem move_compat (cw : Bool) (c : Face) :
    moveEquiv (move 1 cw c) = move 2 cw (center c) := by
  cases cw <;> simp [move, turn_compat]

theorem follows_compat (ps : List Position) (p : Position) (cw : Bool) :
    follows 1 p cw ps ↔ follows 2 (moveEquiv p) cw (ps.map moveEquiv) := by
  induction ps generalizing p cw with
  | nil => simp [follows]
  | cons q qs ih =>
    simp only [List.map_cons, follows, ← ih, and_congr_left_iff]
    intro _
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨center c, by rw [hc, map_mul, move_compat]⟩
    · rintro ⟨d, hd⟩
      obtain ⟨c, rfl⟩ := center.surjective d
      refine ⟨c, moveEquiv.injective ?_⟩
      rwa [map_mul, move_compat]

theorem history_compat (ps : List Position) :
    history 1 ps ↔ history 2 (ps.map moveEquiv) := by
  unfold history
  exact exists_congr fun cw => by simpa using follows_compat ps 1 cw

theorem reachable_compat (p : Position) :
    reachable 1 p ↔ reachable 2 (moveEquiv p) := by
  unfold reachable
  apply or_congr
  · constructor
    · rintro rfl
      exact map_one moveEquiv
    · intro hp
      apply moveEquiv.injective
      simpa only [map_one] using hp
  · constructor
    · rintro ⟨xs, hx⟩
      refine ⟨xs.map moveEquiv, ?_⟩
      simpa using (history_compat (xs ++ [p])).mp hx
    · rintro ⟨ys, hy⟩
      let xs := ys.map moveEquiv.symm
      refine ⟨xs, (history_compat (xs ++ [p])).mpr ?_⟩
      simpa [xs, List.map_map, Function.comp_def] using hy

end OMA.X_mo_466115

open OMA.X_mo_466115

theorem OMA.solution : type_of% @OMA.S_mo_466115.main := by
  let e : States 1 ≃ States 2 := moveEquiv.toEquiv.subtypeEquiv reachable_compat
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    exact map_one moveEquiv
  · intro xs
    simpa [e, List.map_map, Function.comp_def] using history_compat (xs.map Subtype.val)
