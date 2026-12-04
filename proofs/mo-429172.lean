import OMAStatements.S_mo_429172
import Mathlib
open OMA.S_mo_429172
theorem OMA.solution : type_of% @OMA.S_mo_429172.main := by
  refine fun n hn => ⟨⟨fun i => i, fun i j h => Fin.ext (by simpa using h)⟩, fun p hp ho => ?_⟩
  let f : ℝ → stratum p := fun t => ⟨(p.1 + fun _ => t, p.2), map_mem_closure (f := fun q : Pos n × Screen n => (q.1 + fun _ => t, q.2)) (by fun_prop) hp (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x + fun _ => t, fun i j h => hx (by simpa using h), by simp [screen]⟩), by simp, rfl, by simp⟩
  have : f ⁻¹' {⟨p, hp, by simp, rfl, by simp⟩} = {0} := by
    ext t
    simp [f, Subtype.ext_iff, funext_iff, Prod.ext_iff]
    exact ⟨fun h => h ⟨0, hn⟩, fun h _ => h⟩
  exact not_isOpen_singleton (0 : ℝ) (this ▸ ho.preimage (by fun_prop))
