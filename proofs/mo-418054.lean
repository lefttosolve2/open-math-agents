import OMAStatements.S_mo_418054

open OMA.S_mo_418054

private def emptyCartan : Cartan PEmpty where
  gram := PEmpty.elim
  symmetric i := nomatch i
  positive i := nomatch i
  even_diag i := nomatch i
  off_diag := (fun i => nomatch i)

private def emptyDatum (n : ℕ) : Datum emptyCartan where
  rank := n
  root := ⟨PEmpty.elim, fun {i} _ _ => nomatch i⟩
  coroot := ⟨PEmpty.elim, fun {i} _ _ => nomatch i⟩
  compatible i := nomatch i

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418054.main) := by
  intro h
  obtain ⟨f, _⟩ := h PEmpty emptyCartan (emptyDatum 0) (emptyDatum 1)
  change Lattice 0 ≃ₗ[ℤ] Lattice 1 at f
  have hpre : f.symm (fun _ => 0) = f.symm (fun _ => 1) := by
    funext i
    exact Fin.elim0 i
  have heq := congrArg (fun x : Lattice 1 => x 0) (f.symm.injective hpre)
  exact zero_ne_one heq
