import OMAStatements.S_mo_466115
import Mathlib
namespace OMA.P466115
open S_mo_466115
private def f (k : Fin 5) : Face → Face
 | (b,none) => (b,none)
 | (b,some i) => (!b,some (k*i))
private def r : Position := { toFun := f 3, invFun := f 2, left_inv := by unfold Function.LeftInverse; decide, right_inv := by unfold Function.RightInverse Function.LeftInverse; decide }
private def E := r.permCongrHom
private def center (c : Face) : Face := (!(r c).1,(r c).2)
private theorem onto : ∀ d, ∃ c, center c = d := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem step : ∀ b c, E (move 1 b c) = move 2 b (center c) := by
  intro b c
  apply Equiv.Perm.ext
  revert c b
  decide +kernel
private theorem fol (xs : List Position) (p : Position) (b : Bool) : follows 1 p b xs ↔ follows 2 (E p) b (xs.map E) := by
  induction xs generalizing p b with
  | nil => rfl
  | cons q qs ih =>
    change ((∃ c, q = move 1 b c * p) ∧ _) ↔ ((∃ d, E q = move 2 b d * E p) ∧ _)
    apply and_congr _ (ih q (!b))
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨center c, by rw [map_mul, step]⟩
    · rintro ⟨d,h⟩
      obtain ⟨c,rfl⟩ := onto d
      exact ⟨c, E.injective (by rw [map_mul, step]; exact h)⟩
private theorem hist (xs : List Position) : history 1 xs ↔ history 2 (xs.map E) := by
  unfold history
  apply exists_congr
  intro b
  simpa using fol xs 1 b
private theorem reach (p : Position) : reachable 1 p ↔ reachable 2 (E p) := by
  constructor
  · rintro (rfl | ⟨xs,h⟩)
    · exact Or.inl (map_one E)
    · exact Or.inr ⟨xs.map E, by simpa using (hist _).mp h⟩
  · rintro (h | ⟨ys,h⟩)
    · exact Or.inl (E.injective (h.trans (map_one E).symm))
    · refine Or.inr ⟨ys.map E.symm, (hist _).mpr ?_⟩
      simpa [List.map_map, Function.comp_def] using h
end OMA.P466115
open OMA.S_mo_466115 OMA.P466115 in
theorem OMA.solution : type_of% @OMA.S_mo_466115.main := by
  let e : States 1 ≃ States 2 := E.toEquiv.subtypeEquiv reach
  refine ⟨e, Subtype.ext (map_one E), ?_⟩
  intro xs
  simpa [List.map_map, Function.comp_def, e, Equiv.subtypeEquiv] using hist (xs.map Subtype.val)