import OMAStatements.S_mo_120873
import Mathlib
open OMA.S_mo_120873
private def e : Fin 3 → V := fun i j => if i = j then 1 else 0
private def p : Equiv.Perm (Fin 3) := Equiv.swap 1 2
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120873.main) := by
  rintro ⟨F,h⟩
  have hs := F.map_perm (fun i => pairV (e i) (e i)) p
  change F (fun i => pairV ((e ∘ p) i) ((e ∘ p) i)) = _ at hs
  rw [h, h] at hs
  have hv := congrArg (fun a : Out => a 0 1 2 0 1 2) hs
  simp [p, component, c, ct, s, t, pureT, e, Equiv.swap_apply_def, Pi.sub_apply, Pi.add_apply] at hv
