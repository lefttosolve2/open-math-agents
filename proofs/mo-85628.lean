import OMAStatements.S_mo_85628
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by

  intro h
  have gc : GaloisConnection (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 2 => (0 : Fin 1)) :=
    fun a b => ⟨fun _ => (Fin.fin_one_eq_zero a).le, fun _ => Fin.zero_le b⟩
  have gc2 : GaloisConnection (fun _ : Fin 2 => (0 : Fin 1)) (fun _ : Fin 1 => (1 : Fin 2)) :=
    fun b a => ⟨fun _ => (show ∀ b : Fin 2, b ≤ 1 by decide) b, fun _ => (Fin.fin_one_eq_zero a).ge⟩
  have key := h (Fin 1) (Fin 2) gc.monotone_l.functor gc.monotone_u.functor gc.adjunction
    ⟨fun _ => Subsingleton.elim _ _⟩ (gc2.adjunction.isLeftAdjoint) (1 : Fin 2)
    ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨e⟩⟩ := key
  have h10 : (1 : Fin 2) ≤ 0 := CategoryTheory.leOfHom e.inv
  exact absurd h10 (by decide)
