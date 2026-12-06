import OMAStatements.S_mo_326459
import Mathlib
open OMA.S_mo_326459

theorem OMA.solution : type_of% @OMA.S_mo_326459.main := by
  intro V U W _ _ _ d l J Z p hl hh hp a ha b hb c hc e he
  have key (g : DR d l a b c e) : d (p e) = d (p b) + d g.1.1 := (congrArg (d ∘ p) g.2.2).trans (hp b hb _)
  let F (g : DR d l a b c e) : Dol d l J a (b - d (p b)) c (e - d (p e)) :=
    ⟨(g.1.1 + p b - p e, g.1.2), by rw [map_sub, map_add, key g, add_comm (d _), sub_self, map_zero, add_zero]; exact g.2.1, by rw [key g]; exact (congrArg (· - _) g.2.2).trans (by abel)⟩
  have hs : Function.Surjective F := fun ⟨⟨f, u⟩, h1, h2⟩ => by
    have hz := hh f (by have := Z.sub_mem hc (Z.add_mem ha (hl u)); rwa [h1, add_sub_cancel_left] at this)
    exact ⟨⟨(f + p e - p b, u), by simpa [hz] using h1, by rw [map_sub, map_add, hz, zero_add]; exact eq_add_of_sub_eq' (sub_eq_sub_iff_sub_eq_sub.1 h2)⟩, Subtype.ext (Prod.ext (by simp [F]) rfl)⟩
  exact ⟨F, fun _ => rfl, ⟨fun x y h => Subtype.ext (Prod.ext (by simpa [F] using congrArg (·.1.1) h) (congrArg (·.1.2) h)), hs⟩, fun ⟨y⟩ => ⟨(hs y).choose⟩⟩
