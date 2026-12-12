import OMAStatements.S_mo_125636

/-!
Proof. As formalized, `Minihedral` asks for a supremum of every finite set, including the empty
set. A supremum `u` of `∅` lies below every vector: `w - u ∈ C` for all `w`. Taking `w = u + x`
and `w = u - x` gives `x ∈ C` and `-x ∈ C`, so `x = 0` because the cone is pointed. Hence the
space is trivial, contradicting infinite dimension; so no such cone is minihedral at all.
(This uses the empty set; it says nothing about the case of nonempty finite sets.)
-/

open OMA.S_mo_125636

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hinf C hC _ hM _
  obtain ⟨u, -, hu⟩ := hM ∅
  rcases subsingleton_or_nontrivial V with hV | hV
  · haveI : Finite V := Finite.of_subsingleton
    exact hinf (Module.Finite.of_finite)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h1 : u + x - u ∈ C := hu (u + x) (by simp)
  have h2 : u - x - u ∈ C := hu (u - x) (by simp)
  simp only [add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
  exact hx (hC.2.2.2.1 x h1 h2)
