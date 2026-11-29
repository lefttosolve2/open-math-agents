import OMAStatements.S_mo_131874
import Mathlib

open OMA.S_mo_131874

theorem OMA.solution : type_of% @OMA.S_mo_131874.main := by
  intro n A B P Q hA hB G _ ρ hρ hpres
  let T := changeBasis P Q
  have hT (v : V n) : form B (T v) = form A v := by
    rw [hB, hA]
    simp [T, changeBasis]
  let σ := (MulAut.conj T).toMonoidHom.comp ρ
  refine ⟨σ, (MulAut.conj T).injective.comp hρ, ?_, fun g => rfl⟩
  intro g v
  obtain ⟨x,rfl⟩ := T.surjective v
  change form B (T (ρ g (T.symm (T x)))) = form B (T x)
  rw [T.symm_apply_apply, hT, hT, hpres]
