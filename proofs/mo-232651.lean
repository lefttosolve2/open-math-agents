import OMAStatements.S_mo_232651
import Mathlib

open OMA.S_mo_232651 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232651.main) := by
  intro h
  let G : Two ℚ ℚ :=
    { d := LinearMap.id
      b := 0
      r := LinearMap.mul ℚ ℚ
      alt := fun x => rfl
      jac := fun x y z => by simp
      rep := fun x y u => by simp; ring
      der := fun x y => by simp; ring }
  let H : Two PUnit PUnit :=
    { d := 0
      b := 0
      r := 0
      alt := fun _ => Subsingleton.elim _ _
      jac := fun _ _ _ => Subsingleton.elim _ _
      rep := fun _ _ _ => Subsingleton.elim _ _
      der := fun _ _ => Subsingleton.elim _ _ }
  let F : Strict G H :=
    { f := 0
      g := 0
      chain := fun _ => Subsingleton.elim _ _
      br := fun _ _ => Subsingleton.elim _ _
      act := fun _ _ => Subsingleton.elim _ _ }
  have hQI : QI G.d H.d F.f F.g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx _; exact hx
    · intro z _; exact ⟨0, by simp [G], Subsingleton.elim _ _⟩
    · intro u _; exact ⟨u, rfl⟩
    · intro v; exact ⟨0, 0, Subsingleton.elim _ _⟩
  have h2 := (h ℚ ℚ PUnit PUnit G H F 1 hQI).1 1
    (by simp [tw, G]) (Subsingleton.elim _ _)
  exact one_ne_zero h2
