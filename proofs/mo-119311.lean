import OMAStatements.S_mo_119311
import Mathlib

/-!
Take the language with a single constant symbol c and the formula φ(x) := ¬ (x = c).
In the n-th structure on ℕ interpret c as n + 1, so φ(k) holds for every k ≤ n.
In any structure, φ fails at the interpretation of c, so the universal closure has no model.
-/

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let L : FirstOrder.Language.{0, 0} := constantsOn Unit
  let c : L.Constants := ()
  let φ : L.Formula Unit := ((Term.var ()).equal (Constants.term c)).not
  refine ⟨L, φ, fun n => constantsOn.structure (fun _ => n + 1), ?_, ?_⟩
  · intro n k hk
    show ¬ (k = n + 1)
    omega
  · rintro ⟨N, _, S, h⟩
    let _ := S
    have hx := h (c : N)
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var,
      Term.realize_constants] at hx
    exact hx trivial
